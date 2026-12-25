-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.EllipticRank.Down.Booking
public import OAI.NumberTheory.RankCircuits.Square.STA.Transfer
public import OAI.NumberTheory.RankCircuits.Square.WC.BudgetShrink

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

variable {A : z.branch}

/-- Branch flies compatibly with modes at all retained primes. -/
def Route (s : Slot) (M N : Swatch) (A : z.branch) : Prop :=
  ∀ p, z.Has p → z.FliesB s p (M p) (N p) A

variable {z}

theorem Route.twist (h : z.Route s M N A) (p e) :
    z.Route s (M.twist p e) (N.twist p e) A := by
  intro q hq
  rw [Swatch.twist_at,Swatch.twist_at]; split
  · exact z.twist_flies (h q hq) e
  · exact h q hq

theorem OkB.route_sep (h : z.OkB A) (s : Slot) : z.Route s .sep .sep A :=
  fun p _ => z.flies_sep (h.okLocal p) le_rfl (by simp [Mode.IsSep]) le_rfl s

theorem OkB.route_sep_from (h : z.OkB A) (s : Slot) : z.Route s .canon .sep A :=
  fun p hp => z.flies_from_sub (OkB.route_sep (z:=z) h s p hp) (z.under_sep s p hp)


variable (z)

/-- Target mode loosened by the local prime factors of the common booking multiplier. -/
def advance (M : Swatch) : Swatch where
  atP p := (M p).twist (-z.booking)
  legal := by exact fun I => @plot_fun I (fun i => HPrime) (fun i x => Mode) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn hPrimes) (fun i x => instLawElInternalSpaceDyn (fixed Gauge)) (fun i p => Mode.twist
                (M.atP p) (-↑(booking z.toParams))) fun J r x a => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × Gauge) × ℤ) (fun ρ => Gauge) (fun ρ => { shape := ρ.1.2.shape, shift := ρ.1.2.shift + ρ.2 }) (Transfer.Prog.plot_push
    ((_ : PUnit.{1}) × Gauge) (fun ρ => ℤ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Gauge) (@legal_auto (NSA.Obj.El (fixed (Option Unit))) (internalSpace Dyn) (instLawElInternalSpaceDyn (fixed (Option Unit))) (NSA.instAllLegalEl (fixed
    (Option Unit))) Transfer.Prog.empty J) (@Plot.app J (fun i => HPrime) (fun i x => Mode) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn hPrimes) (fun i x => instLawElInternalSpaceDyn (fixed Gauge)) (fun i =>
    M.atP) (@Plot.app J (fun i => Swatch) (fun i x => HPrime → Mode) (Swatch.spaceOf (HPrime → Mode)) (Space.hom (internalSpace Dyn) (internalSpace Dyn)) (fun i => Swatch.instLawSpaceOfForallHPrimeMode) (fun i x => instLawForallHom)
    (fun x => Swatch.atP) (Swatch.legal_atP J) (fun i => M) (@legal_auto Swatch (Swatch.spaceOf (HPrime → Mode)) Swatch.instLawSpaceOfForallHPrimeMode Swatch.instAllLegal M J) :) (fun i => x i) a :)) (@legal_auto (NSA.Obj.El (fixed ℤ))
    (internalSpace Dyn) (instLawElInternalSpaceDyn (fixed ℤ)) (NSA.instAllLegalEl (fixed ℤ)) (-↑(booking z.toParams)) J))

theorem worn_advance (hm : z.Worn M) : z.Worn (z.advance M) :=
  fun p hp => (hm p hp).twist (by (set_option backward.isDefEq.respectTransparency false in
                                   let q2 := z.toParams
                                   let q3 := Params.d q2
                                   let q4 : (Hy ℤ) := hnatCast (booking q2)
                                   let q5 := -q4
                                   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                   let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                   let q8 := Tropic.Step.two q7
                                   let q9 := q2.toSettings
                                   let q10 := Tropic.Step.one q7
                                   have q11 := @Iff.mp _ (¬Tropic.Cmp q7 q8 (Scale.v q9.G) q10) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                                   have q12 := Tropic.Step.cmp_link q7 (Scale.v q9.sharp) (Scale.v q9.G) q10 (@And.right _ _ (@And.right _ _ (@Settings.on_G _))) (Tropic.Step.cmp_z _ _ _ _ q11)
                                   have q14 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                   let q15 := Tropic.Op.inv q7 2
                                   let q16 : (Hy ℝ) := hnatCast q9.n
                                   have q17 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q7 2)
                                   let q18 : (Hy ℝ) := hintCast q5
                                   let q19 := floorWide q2
                                   let q20 : (Tropic.Basis q7) := { base := 15, env := Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q10) (Tropic.fork q7 1 (fun h => q18 / q16) fun h => q18)) (Tropic.fork q7 3 (fun h =>
                                                                      Tropic.Op.inv q7 q16) (Tropic.fork q7 4 (fun h => hintCast q4) fun h => hintCast q4 / q16))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => Tropic.Op.sub q7 q19
                                     (hintCast q4 / q16)) (Tropic.fork q7 7 (fun h => q19) fun h => q15)) (Tropic.fork q7 10 (Tropic.fork q7 9 (fun h => Tropic.Op.sub q7 q19 q10) fun h => -hintCast q4) (Tropic.fork q7 11 (fun h =>
                                     Tropic.Step.zero q7) fun h => Tropic.Op.sub q7 q18 (-hintCast q4)))) }
                                   have q21 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q7 q20 8 q15 15 rfl rfl) _ _ (Tropic.spot_intro q7 q20 0 q10 15 rfl rfl) _ _ q17
                                   have q22 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q21) _ (@Tropic.Lin.rzNeg q7 q20 _ (@Tropic.Lin.radd q7 q20 _ _ (@Tropic.spot_intro q7 q20 9 _ 15 rfl rfl) q10 _
                                     (Tropic.spot_intro q7 q20 0 q10 15 rfl rfl) q19 _ (@Tropic.spot_intro q7 q20 7 q19 15 rfl rfl) (@Tropic.Op.subRow q7 q19 q10)))
                                   have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 _ _ _ (@Tropic.spot_intro q7 _ 6 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 5 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 7 _ 15 rfl rfl)
                                     (@Tropic.Op.subRow q7 _ _)) _ q22
                                   have q25 := Tropic.spot_intro q7 q20 6 (Tropic.Op.sub q7 q19 (hintCast q4 / q16)) 15 rfl rfl
                                   have q26 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 q19 (hintCast q4 / q16))) (@Tropic.Op.leSub q7 q19 _) (@And.left _ _ (@booking_load q2))
                                   have q29 := fun (q27 : ¬Tropic.Good q7 true false (Tropic.Op.sub q7 q19 q10)) => @Iff.mp (1 < q19) _ (Tropic.Op.ltNot q7 q10 q19) (@And.left _ _ (@gaps_floorWide q2)) (@Iff.mpr _ _
                                     (@Tropic.Op.leSub q7 q19 q10) (@Tropic.Step.sign_cover q7 _ q27))
                                   have q30 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (@Tropic.spot_intro q7 q20 9 _ 15 rfl rfl) (Classical.byContradiction q29)
                                   have q31 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q25 q26) (Tropic.Pack.spot (Nat.pow 15 9)) q30
                                   have q33 := fun (q13 : ¬Tropic.Promo q7 true q15 (hintCast q4 / q16)) => have q24 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q15 _ q23) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))
                                     (@Tropic.Lin.ofNotPromo q7 q20 q15 _ _ _ (@Tropic.spot_intro q7 q20 5 _ 15 rfl rfl) q13) :);
                                     (Tropic.Lin.finish q7 q20 true q15 true (Tropic.Pack.spot (Nat.pow 15 8)) (@Tropic.spot_intro q7 _ 8 q15 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                        (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 8)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 0)) 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                        (Tropic.Pack.spot (Nat.pow 15 9)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.plus
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.spot (Nat.pow 15 9)))) (Tropic.Lin.plus _ _ _ _ _ q24 _ q31) 1 (@Tropic.checked q7 q20 _ 15 rfl rfl)
                                        (Tropic.Op.scalePos _ _ _ _ q17) :)
                                   have q34 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q33)
                                   have q37 := fun (q35 : Tropic.Good q7 false false q15) => Tropic.Op.scalePos _ _ _ _ q17 (Tropic.Step.of_zero _ _ true q35)
                                   have q38 := Tropic.spot_intro q7 q20 4 (hintCast q4) 15 rfl rfl
                                   have q39 := Tropic.spot_intro q7 q20 3 (Tropic.Op.inv q7 q16) 15 rfl rfl
                                   have q40 := Tropic.spot_intro q7 q20 5 (hintCast q4 / q16) 15 rfl rfl
                                   have q41 := Tropic.Mag.ofMul _ _ _ _ q38 _ _ q39 _ _ q40 (Tropic.Op.divRow q7 (hintCast q4) q16) (Tropic.Step.cmp_link _ q8 _ _ q34 q37)
                                   let q42 := Scale.v q3
                                   have q43 := Tropic.Mag.ofUnit _ _ q42 _ (Tropic.Mag.negUnit _ _ _ q41)
                                   have q46 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q20 _ _ (@Tropic.spot_intro q7 q20 10 _ 15 rfl rfl) _ _ q38 _ _ (@Tropic.spot_intro q7 q20 11 _ 15 rfl rfl) (@Tropic.Op.negRow q7 _)) _
                                     (@Tropic.Lin.rzNeg q7 q20 _ (@Tropic.Lin.radd q7 q20 _ _ (@Tropic.spot_intro q7 q20 12 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q7 q20 10 _ 15 rfl rfl) q18 _ (Tropic.spot_intro q7 q20 2 q18 15 rfl rfl)
                                     (@Tropic.Op.subRow q7 q18 _)))
                                   have q47 := Tropic.spot_intro q7 q20 11 (Tropic.Step.zero q7) 15 rfl rfl
                                   have q48 := Tropic.Lin.ofGood _ _ false q18 false _ _ q47 rfl
                                   have q49 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q18 _ q46) (Tropic.Pack.spot (Nat.pow 15 11)) q48
                                   have q50 := Tropic.spot_intro q7 q20 12 (Tropic.Op.sub q7 q18 (-hintCast q4)) 15 rfl rfl
                                   have q51 := @Iff.mp _ (Tropic.Good q7 false false (Tropic.Op.sub q7 q18 (-hintCast q4))) (@Tropic.Op.eqSub q7 q18 _) (@hintCast_neg ℝ Real.instRing q4)
                                   have q61 := Tropic.spot_intro q7 q20 1 (q18 / q16) 15 rfl rfl
                                   have q62 := Tropic.checked q7 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                     (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))))) 15 rfl rfl
                                   have q64 := fun (q1 : ¬Scale.Mod q3 (load q2 q5)) => have q44 := (Tropic.Mag.ofUnit _ _ q42 _ (@Tropic.Mag.ofMul q7 q20 q18 _ (@Tropic.spot_intro q7 q20 2 q18 15 rfl rfl) _ _ q39 _ _
                                     (@Tropic.spot_intro q7 q20 1 _ 15 rfl rfl) (@Tropic.Op.divRow q7 q18 q16) (@Tropic.Step.cmp_z q7 q42 _ q10 q1)) :); have q55 := (fun (q53 : Tropic.Good q7 false false q18) => Tropic.Step.cmp_z q7 q42
                                     (q18 / q16) q10 q1 (@Tropic.Step.prod_left q7 q18 _ _ (@Tropic.Op.divRow q7 q18 q16) q53) :); have q57 := (fun (q45 : ¬Tropic.Cmp q7 q8 q18 (hintCast q4)) => have q52 := (Tropic.Lin.plus _ _ _ _
                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q38 q45) (Tropic.Pack.spot (Nat.pow 15 12)) (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q50 q51) :);
                                     (Tropic.Lin.finish q7 q20 false q18 false (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.spot_intro q7 q20 2 q18 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 10)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                     (Tropic.Pack.spot (Nat.pow 15 12)) (Tropic.Pack.spot (Nat.pow 15 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))))) (Tropic.Pack.spot (Nat.pow 15 11))) (Tropic.Pack.plus (Tropic.Pack.swap
                                     (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.spot (Nat.pow 15 12)))) (Tropic.Lin.plus _ _ _ _ _ q49 _ q52) 0 (@Tropic.checked q7 q20 _ 15 rfl rfl) q55 :) :); have q58 := (Tropic.Mag.weak _ _ _ _ _ _
                                     (Tropic.spot_intro q7 q20 2 q18 15 rfl rfl) _ _ q38 (Classical.byContradiction q57) q55 (Tropic.Mag.twoMark q7 q42) :); have q59 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 q20 q42 q42 _ _ q40 q10 _
                                     (Tropic.spot_intro q7 q20 0 q10 15 rfl rfl) (@And.right _ _ (@booking_load q2)) (Tropic.Step.cmp_link _ q8 _ _ q34 q37) (@Tropic.Mag.rootMark q7 q42)) _ q58 :); have q60 := (Tropic.Mag.plus _ _ _ _
                                     (Tropic.Mag.plus _ _ _ _ q44 _ q43) _ q59 :); have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q20 0 q10 15 rfl rfl) _ _ q61 q1 q12 _ q60 q62 :); (Tropic.Mag.finish _ _ q63 :)
                                   exact Classical.byContradiction q64))

set_option maxHeartbeats 4000000 in
/-- Volume effect of all twists at once. -/
theorem index_advance (hs : z.Live s) (hm : z.Worn M) :
    ((z.index s (z.advance M) - z.index s M : z.G.R) : ℝˢ) =ₐ[z.G.v] s.nu * z.credit := by
  rw [Params.credit_eq,index,index,← Scale.sumOn_sub (G := z.G) z.primes]
  · unfold hsumOn
    rw [← heval_mul]
    · have u (p) (hp : z.Has p) :
          s.nu * z.fare p z.booking =ₐ[z.G.v]
            ((z.cost s p ((z.advance M) p) - z.cost s p (M p) : z.G.R) : ℝˢ) := by
        change _ =ₐ[_] ((z.cost _ _ ((M p).twist (-z.booking)) - _ : z.G.R) : ℝˢ)
        rw [z.cost_twist hs hp (hm p hp) (by (set_option backward.isDefEq.respectTransparency false in
                                              let q2 := z.toParams
                                              let q3 := Params.d q2
                                              let q4 : (Hy ℤ) := hnatCast (booking q2)
                                              let q5 := -q4
                                              have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                              let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                              let q8 := Tropic.Step.two q7
                                              let q9 := q2.toSettings
                                              let q10 := Tropic.Step.one q7
                                              have q11 := @Iff.mp _ (¬Tropic.Cmp q7 q8 (Scale.v q9.G) q10) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                                              have q12 := Tropic.Step.cmp_link q7 (Scale.v q9.sharp) (Scale.v q9.G) q10 (@And.right _ _ (@And.right _ _ (@Settings.on_G _))) (Tropic.Step.cmp_z _ _ _ _ q11)
                                              let q14 : (Hy ℝ) := hnatCast q9.n
                                              let q15 : (Hy ℝ) := hintCast q5
                                              let q16 := floorWide q2
                                              let q17 : (Tropic.Basis q7) := { base := 13, env := Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q10) (Tropic.fork q7 1 (fun h => q15 / q14) fun h => q15)) (Tropic.fork q7 3
                                                                                 (fun h => Tropic.Op.inv q7 q14) (Tropic.fork q7 4 (fun h => hintCast q4) fun h => hintCast q4 / q14))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h =>
                                                Tropic.Op.sub q7 q16 (hintCast q4 / q14)) (Tropic.fork q7 7 (fun h => q16) fun h => Tropic.Op.sub q7 q16 q10)) (Tropic.fork q7 9 (fun h => -hintCast q4) (Tropic.fork q7 10 (fun h =>
                                                Tropic.Step.zero q7) fun h => Tropic.Op.sub q7 q15 (-hintCast q4)))) }
                                              have q18 := Tropic.spot_intro q7 q17 6 (Tropic.Op.sub q7 q16 (hintCast q4 / q14)) 13 rfl rfl
                                              have q19 := Tropic.spot_intro q7 q17 5 (hintCast q4 / q14) 13 rfl rfl
                                              have q20 := Tropic.Lin.radd _ _ _ _ q18 _ _ q19 _ _ (Tropic.spot_intro q7 q17 7 q16 13 rfl rfl) (Tropic.Op.subRow q7 q16 (hintCast q4 / q14))
                                              have q21 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q7 q17 _ _ (@Tropic.spot_intro q7 q17 8 _ 13 rfl rfl) q10 _ (@Tropic.spot_intro q7 q17 0 q10 13 rfl rfl) q16 _
                                                (Tropic.spot_intro q7 q17 7 q16 13 rfl rfl) (@Tropic.Op.subRow q7 q16 q10))
                                              have q22 := Tropic.Lin.ofZero _ _ true q10 _ (Tropic.Lin.rzPlus _ _ _ q20 _ q21)
                                              have q24 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 q16 (hintCast q4 / q14))) (@Tropic.Op.leSub q7 q16 _) (@And.left _ _ (@booking_load q2))
                                              have q27 := fun (q25 : ¬Tropic.Good q7 true false (Tropic.Op.sub q7 q16 q10)) => @Iff.mp (1 < q16) _ (Tropic.Op.ltNot q7 q10 q16) (@And.left _ _ (@gaps_floorWide q2)) (@Iff.mpr _ _
                                                (@Tropic.Op.leSub q7 q16 q10) (@Tropic.Step.sign_cover q7 _ q25))
                                              have q28 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (@Tropic.spot_intro q7 q17 8 _ 13 rfl rfl) (Classical.byContradiction q27)
                                              have q29 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q18 q24) (Tropic.Pack.spot (Nat.pow 13 8)) q28
                                              have q31 := fun (q13 : ¬Tropic.Promo q7 true q10 (hintCast q4 / q14)) => have q23 := (Tropic.Lin.plus _ _ _ _ _ q22 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))
                                                (@Tropic.Lin.ofNotPromo q7 q17 q10 _ _ _ q19 q13) :); (Tropic.Lin.finish q7 q17 true q10 true (Tropic.Pack.spot (Nat.pow 13 0)) (@Tropic.spot_intro q7 _ 0 q10 13 rfl rfl) (Tropic.Pack.plus
                                                                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot
                                                                                                         (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                         (Tropic.Pack.spot (Nat.pow 13 8)) (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7))))))
                                                                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6)))
                                                                                                         (Tropic.Pack.spot (Nat.pow 13 8)))) (Tropic.Lin.plus _ _ _ _ _ q23 _ q29) 0 (@Tropic.checked q7 q17 _ 13 rfl rfl)
                                                                                                         (Tropic.Step.pos_one q7) :)
                                              have q32 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q31)
                                              have q33 := Tropic.spot_intro q7 q17 4 (hintCast q4) 13 rfl rfl
                                              have q34 := Tropic.spot_intro q7 q17 3 (Tropic.Op.inv q7 q14) 13 rfl rfl
                                              have q35 := Tropic.Mag.ofMul _ _ _ _ q33 _ _ q34 _ _ q19 (Tropic.Op.divRow q7 (hintCast q4) q14) (Tropic.Step.cmp_link _ q8 _ _ q32 q12)
                                              let q36 := Scale.v q3
                                              have q37 := Tropic.Mag.ofUnit _ _ q36 _ (Tropic.Mag.negUnit _ _ _ q35)
                                              have q40 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q17 _ _ (@Tropic.spot_intro q7 q17 9 _ 13 rfl rfl) _ _ q33 _ _ (@Tropic.spot_intro q7 q17 10 _ 13 rfl rfl) (@Tropic.Op.negRow q7 _)) _
                                                (@Tropic.Lin.rzNeg q7 q17 _ (@Tropic.Lin.radd q7 q17 _ _ (@Tropic.spot_intro q7 q17 11 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q7 q17 9 _ 13 rfl rfl) q15 _
                                                (Tropic.spot_intro q7 q17 2 q15 13 rfl rfl) (@Tropic.Op.subRow q7 q15 _)))
                                              have q41 := Tropic.spot_intro q7 q17 10 (Tropic.Step.zero q7) 13 rfl rfl
                                              have q42 := Tropic.Lin.ofGood _ _ false q15 false _ _ q41 rfl
                                              have q43 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q15 _ q40) (Tropic.Pack.spot (Nat.pow 13 10)) q42
                                              have q44 := Tropic.spot_intro q7 q17 11 (Tropic.Op.sub q7 q15 (-hintCast q4)) 13 rfl rfl
                                              have q45 := @Iff.mp _ (Tropic.Good q7 false false (Tropic.Op.sub q7 q15 (-hintCast q4))) (@Tropic.Op.eqSub q7 q15 _) (@hintCast_neg ℝ Real.instRing q4)
                                              have q55 := Tropic.spot_intro q7 q17 1 (q15 / q14) 13 rfl rfl
                                              have q56 := Tropic.checked q7 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.swap
                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))))) (Tropic.Pack.plus
                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap
                                                (Tropic.Pack.spot (Nat.pow 13 2))))))) 13 rfl rfl
                                              have q58 := fun (q1 : ¬Scale.Mod q3 (load q2 q5)) => have q38 := (Tropic.Mag.ofUnit _ _ q36 _ (@Tropic.Mag.ofMul q7 q17 q15 _ (@Tropic.spot_intro q7 q17 2 q15 13 rfl rfl) _ _ q34 _ _
                                                (@Tropic.spot_intro q7 q17 1 _ 13 rfl rfl) (@Tropic.Op.divRow q7 q15 q14) (@Tropic.Step.cmp_z q7 q36 _ q10 q1)) :); have q49 := (fun (q47 : Tropic.Good q7 false false q15) =>
                                                Tropic.Step.cmp_z q7 q36 (q15 / q14) q10 q1 (@Tropic.Step.prod_left q7 q15 _ _ (@Tropic.Op.divRow q7 q15 q14) q47) :); have q51 := (fun (q39 : ¬Tropic.Cmp q7 q8 q15 (hintCast q4)) =>
                                                have q46 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q33 q39) (Tropic.Pack.spot (Nat.pow 13 11))
                                                (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q44 q45) :); (Tropic.Lin.finish q7 q17 false q15 false (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.spot_intro q7 q17 2 q15 13 rfl rfl) (Tropic.Pack.plus
                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 9)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 13 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 11)) (Tropic.Pack.spot (Nat.pow 13 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 13 2)))))) (Tropic.Pack.spot (Nat.pow 13 10))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.spot (Nat.pow 13 11))))
                                                (Tropic.Lin.plus _ _ _ _ _ q43 _ q46) 0 (@Tropic.checked q7 q17 _ 13 rfl rfl) q49 :) :); have q52 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q17 2 q15 13 rfl rfl) _ _ q33
                                                (Classical.byContradiction q51) q49 (Tropic.Mag.twoMark q7 q36) :); have q53 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 q17 q36 q36 _ _ q19 q10 _
                                                (@Tropic.spot_intro q7 q17 0 q10 13 rfl rfl) (@And.right _ _ (@booking_load q2)) (Tropic.Step.cmp_link _ q8 _ _ q32 q12) (@Tropic.Mag.rootMark q7 q36)) _ q52 :);
                                                have q54 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q38 _ q37) _ q53 :); have q57 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                (Tropic.spot_intro q7 q17 0 q10 13 rfl rfl) _ _ q55 q1 q12 _ q54 q56 :); (Tropic.Mag.finish _ _ q57 :)
                                              exact Classical.byContradiction q58))]
        rw [show z.fare p (-z.booking) * s.nu = -(s.nu * z.fare p z.booking) from by
          (suffices q0 : ∀ (capture : ℝ) (capture_1 : ℕ) (p : Nat.Primes) {s : Stamp}, Int.cast (-Nat.cast ⌈capture * Nat.cast capture_1⌉₊) * Real.log
             (Nat.cast p.val) / Nat.cast capture_1 * (s.t * (s.a⁻¹ - s.b⁻¹)) = -(s.t * (s.a⁻¹ - s.b⁻¹) * (Int.cast (Nat.cast ⌈capture * Nat.cast capture_1⌉₊) * Real.log (Nat.cast p.val) / Nat.cast capture_1)) from (by
              set_option backward.isDefEq.respectTransparency false in
              let q4 := fixed ℝ
              let q5 := z.toParams
              let q8 := q5.n
              let q13 := booking q5
              let q14 : (Hy ℤ) := hnatCast q13
              let q15 := -q14
              let q16 := fare q5 p q15
              have q17 := @instMulHy._proof_1 ℝ Real.instMul q16 (Slot.nu s)
              let q18 : (Hy ℝ) := hintCast q15
              let q19 := q18 * HPrime.log p
              let q20 : (Hy ℝ) := hnatCast q8
              have q21 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q19 q20
              have q22 := @instMulHy._proof_1 ℝ Real.instMul q18 (HPrime.log p)
              have q31 := @hnatCast._proof_1 ℝ Real.instNatCast (HPrime.nat p)
              have q43 := @instMulHy._proof_1 ℝ Real.instMul (Slot.t s) ((Slot.a s)⁻¹ - (Slot.b s)⁻¹)
              have q47 := @instSubHy._proof_1 ℝ Real.instSub ((Slot.a s)⁻¹) ((Slot.b s)⁻¹)
              let q60 := fare q5 p q14
              let q61 := Slot.nu s * q60
              have q62 := @instMulHy._proof_1 ℝ Real.instMul (Slot.nu s) q60
              let q63 : (Hy ℝ) := hintCast q14
              let q64 := q63 * HPrime.log p
              have q65 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q64 q20
              have q66 := @instMulHy._proof_1 ℝ Real.instMul q63 (HPrime.log p)
              have q88 := fun (q1 : ShelfModel.Stage) => have q86 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 (floorWide q5) q2) => have q84 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 q8 q6) =>
                have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (booking._proof_1 q5) _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ q6 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ _ _ q2 (@Transfer.Prog.models_empty q1) q3) q7) :);
                have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _ (fun i => ⌈q2 i * Nat.cast (q6 i)⌉₊) (@Transfer.Prog.models_empty q1) q23 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _
                (@hnatCast._proof_1 ℤ instNatCastInt q13) _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q14 _ (fun i => Nat.cast ⌈q2 i * Nat.cast (q6 i)⌉₊) (@Transfer.Prog.models_empty q1) q25 :);
                have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@instNegHy._proof_1 ℤ Int.instNegInt q14) _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q15 _ (fun i => -Nat.cast ⌈q2 i * Nat.cast (q6 i)⌉₊)
                (@Transfer.Prog.models_empty q1) q27 :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast q15) _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q18 _ (fun i => Int.cast
                (-Nat.cast ⌈q2 i * Nat.cast (q6 i)⌉₊)) (@Transfer.Prog.models_empty q1) q29 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q8 _ q6 (@Transfer.Prog.models_empty q1) q7 :);
                have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q8) _ q39 :); have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast q14) _ q26 :);
                have q68 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q63 _ (fun i => Int.cast (Nat.cast ⌈q2 i * Nat.cast (q6 i)⌉₊)) (@Transfer.Prog.models_empty q1) q67 :); have q82 := (fun (q9 : ShelfModel.Sample → Nat.Primes)
                (q10 : Rep q1 p q9) => have q32 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q9 (@Transfer.Prog.models_empty q1) q10 :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (HPrime.nat._proof_1 p) _ q32 :);
                have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HPrime.nat p) _ (fun i => (q9 i).val) (@Transfer.Prog.models_empty q1) q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (HPrime.num p) _
                (fun i => Nat.cast (q9 i).val) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q31 _ q34) :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (HPrime.num p)) _ q35 :);
                have q37 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (HPrime.log p) _ (fun i => Real.log (Nat.cast (q9 i).val)) q30 q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q19 _ (fun i => Int.cast
                (-Nat.cast ⌈q2 i * Nat.cast (q6 i)⌉₊) * Real.log (Nat.cast (q9 i).val)) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q22 _ q37) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q20 _
                (fun i => Nat.cast (q6 i)) q38 q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q16 _ (fun i => Int.cast (-Nat.cast ⌈q2 i * Nat.cast (q6 i)⌉₊) * Real.log (Nat.cast (q9 i).val) / Nat.cast (q6 i))
                (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q21 _ q41) :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (HPrime.log p) _ (fun i => Real.log (Nat.cast (q9 i).val)) q68 q36 :);
                have q70 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q64 _ (fun i => Int.cast (Nat.cast ⌈q2 i * Nat.cast (q6 i)⌉₊) * Real.log (Nat.cast (q9 i).val)) (@Transfer.Prog.models_empty q1)
                (Transfer.Prog.rep_read _ _ _ _ _ q66 _ q69) :); have q71 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q20 _ (fun i => Nat.cast (q6 i)) q70 q40 :); have q80 := (fun (q11 : ShelfModel.Sample → Stamp)
                (q12 : Rep q1 s q11) => have q44 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ q11 (@Transfer.Prog.models_empty q1) q12 :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.t._proof_1 s) _ q44 :);
                have q46 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (Slot.t s) _ (fun i => (q11 i).t) (@Transfer.Prog.models_empty q1) q45 :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.I._proof_1 s) _ q44 :);
                have q49 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ (Slot.I s) _ (fun i => (q11 i).toBand) (@Transfer.Prog.models_empty q1) q48 :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.a._proof_1
                (Slot.I s)) _ q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (Slot.a s) _ (fun i => (q11 i).a) (@Transfer.Prog.models_empty q1) q50 :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _
                (@instInvHy._proof_1 ℝ Real.instInv (Slot.a s)) _ q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ ((Slot.a s)⁻¹) _ (fun i => (q11 i).a⁻¹) (@Transfer.Prog.models_empty q1) q52 :);
                have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.b._proof_1 (Slot.I s)) _ q49 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (Slot.b s) _ (fun i => (q11 i).b) (@Transfer.Prog.models_empty q1) q54 :);
                have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (@instInvHy._proof_1 ℝ Real.instInv (Slot.b s)) _ q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ ((Slot.b s)⁻¹) _ (fun i => (q11 i).b⁻¹) q53 q56 :);
                have q58 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ ((Slot.a s)⁻¹ - (Slot.b s)⁻¹) _ (fun i => (q11 i).a⁻¹ - (q11 i).b⁻¹) q46 (Transfer.Prog.rep_read _ _ _ _ _ q47 _ q57) :); have q59 := (Transfer.Prog.models_push _
                (fun ρ => ℝ) q4 _ (Slot.nu s) _ (fun i => (q11 i).t * ((q11 i).a⁻¹ - (q11 i).b⁻¹)) q42 (Transfer.Prog.rep_read _ _ _ _ _ q43 _ q58) :); have q72 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (Slot.nu s) _ (fun i =>
                (q11 i).t * ((q11 i).a⁻¹ - (q11 i).b⁻¹)) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q43 _ q58) :); have q73 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q60 _ (fun i => Int.cast
                (Nat.cast ⌈q2 i * Nat.cast (q6 i)⌉₊) * Real.log (Nat.cast (q9 i).val) / Nat.cast (q6 i)) q72 (Transfer.Prog.rep_read _ _ _ _ _ q65 _ q71) :); have q74 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q61 _ (fun i =>
                (q11 i).t * ((q11 i).a⁻¹ - (q11 i).b⁻¹) * (Int.cast (Nat.cast ⌈q2 i * Nat.cast (q6 i)⌉₊) * Real.log (Nat.cast (q9 i).val) / Nat.cast (q6 i))) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q62 _ q73) :);
                have q75 := (Transfer.Prog.rep_read _ _ _ _ _ (@instNegHy._proof_1 ℝ Real.instNeg q61) _ q74 :); have q76 := (Transfer.tr_eq _ _ _ _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q17 _ q59) q75 :); have q78 := (fun
                (q77 : ShelfModel.Sample) => @q0 (q2 q77) (q6 q77) (q9 q77) (q11 q77) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q76 q78) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stamp) q80 :) :);
                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q82 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q84 :) :);
                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q86 :)
              exact Transfer.doneClose _ _ q88); clear s index_advance hs p hp; intro capture capture p s); push_cast; ring]
        (set_option backward.isDefEq.respectTransparency false in
         let q2 := z.toParams
         let q3 := q2.toSettings
         let q4 := q3.G
         let q5 := Scale.v q4
         let q6 : (Hy ℤ) := hnatCast (booking q2)
         let q7 := Slot.nu s * fare q2 p q6
         let q8 := cost z.toPlates s p (M.atP p)
         let q9 := -q7
         let q10 := Scale.res q4 q9
         let q11 := q8 - q10
         let q12 := Scale.R.val (q11 - q8)
         have q14 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
         let q15 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q14 }
         let q16 := Tropic.Step.one q15
         let q18 := Scale.R.val q10
         let q19 := q9 - q18
         let q21 := Tropic.Step.two q15
         let q22 := q7 - q12
         let q23 := Scale.R.val q11 - Scale.R.val q8
         let q24 := Tropic.Step.zero q15
         let q25 : (Hy ℝ) := hintCast q6
         let q26 := q25 * HPrime.log p
         let q27 : (Hy ℝ) := hnatCast q3.n
         let q28 := HB.ell (Slot.I s)
         let q29 := Slot.t s * Slot.ell s
         let q30 := (Slot.a s)⁻¹
         let q31 := Slot.mu s / Slot.a s
         let q32 := q25 / q27
         let q33 := slotCap q2
         let q34 := floorWide q2
         let q35 := Tropic.Op.sub q15 q34 q16
         let q36 := q3.bar
         let q37 := Tropic.Op.sub q15 q16 q28
         have q38 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
         let q39 := Scale.v (Params.d q2)
         let q40 := Tropic.Op.sub q15 (Slot.nu s) q31
         let q41 := HB.b (Slot.I s)
         let q42 := HB.a (Slot.I s)
         let q43 : (Tropic.Basis q15) := { base := 53, env := Tropic.fork q15 22 (Tropic.fork q15 10 (Tropic.fork q15 4 (Tropic.fork q15 1 (Tropic.fork q15 0 (fun h => q16) fun h => q9) (Tropic.fork q15 2 (fun h => q23) (Tropic.fork q15 3
                                             (fun h => q18) fun h => q22))) (Tropic.fork q15 7 (Tropic.fork q15 5 (fun h => q19) (Tropic.fork q15 6 (fun h => Scale.R.val q8 - q18) fun h => Scale.R.val q8)) (Tropic.fork q15 8 (fun h => q7)
                                             (Tropic.fork q15 9 (fun h => q24) fun h => Tropic.Step.cost q15 q5)))) (Tropic.fork q15 16 (Tropic.fork q15 13 (Tropic.fork q15 11 (fun h => q5) (Tropic.fork q15 12 (fun h => q25) fun h =>
                                             HPrime.log p)) (Tropic.fork q15 14 (fun h => q26) (Tropic.fork q15 15 (fun h => Tropic.Op.inv q15 q27) fun h => q26 / q27))) (Tropic.fork q15 19 (Tropic.fork q15 17 (fun h => Slot.nu s)
                                             (Tropic.fork q15 18 (fun h => Slot.t s) fun h => q28)) (Tropic.fork q15 20 (fun h => q29) (Tropic.fork q15 21 (fun h => q30) fun h => q31))))) (Tropic.fork q15 34 (Tropic.fork q15 28
           (Tropic.fork q15 25 (Tropic.fork q15 23 (fun h => q32) (Tropic.fork q15 24 (fun h => Tropic.Step.cost q15 q33) fun h => q33)) (Tropic.fork q15 26 (fun h => q34) (Tropic.fork q15 27 (fun h => q35) fun h => q36)))
           (Tropic.fork q15 31 (Tropic.fork q15 29 (fun h => Scale.v q3.h) (Tropic.fork q15 30 (fun h => Tropic.Step.cost q15 (Scale.v q3.h)) fun h => Tropic.Op.sub q15 q34 q32)) (Tropic.fork q15 32 (fun h => q37) (Tropic.fork q15 33
           (fun h => Tropic.Op.inv q15 2) fun h => 1 / 2)))) (Tropic.fork q15 40 (Tropic.fork q15 37 (Tropic.fork q15 35 (fun h => Tropic.Op.sub q15 (1 / 2) (HPrime.log p)) (Tropic.fork q15 36 (fun h => Tropic.Op.sub q15 (Slot.t s) q33)
           fun h => Tropic.Step.cost q15 q34)) (Tropic.fork q15 38 (fun h => q39) (Tropic.fork q15 39 (fun h => Tropic.Step.cost q15 q39) fun h => Tropic.Op.sub q15 q30 q33))) (Tropic.fork q15 43 (Tropic.fork q15 41 (fun h => q40)
           (Tropic.fork q15 42 (fun h => Tropic.Op.sub q15 (Slot.mu s / Slot.b s) (Slot.nu s)) fun h => Slot.mu s / Slot.b s)) (Tropic.fork q15 44 (fun h => Tropic.Op.sub q15 q41 q42) (Tropic.fork q15 45 (fun h => q42) fun h => q41))))) }
         have q44 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q15 q43 1 q9 53 rfl rfl) _ _ (Tropic.spot_intro q15 q43 8 q7 53 rfl rfl) _ _ (Tropic.spot_intro q15 q43 9 q24 53 rfl rfl) (Tropic.Op.negRow q15 q7)
         have q45 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q15 q43 5 q19 53 rfl rfl) _ _ (Tropic.spot_intro q15 q43 3 q18 53 rfl rfl) _ _ (Tropic.spot_intro q15 q43 1 q9 53 rfl rfl) (Tropic.Op.subRow q15 q9 q18)
         have q46 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q44) _ (Tropic.Lin.rzNeg _ _ _ q45)
         have q47 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q15 _ _ (@Tropic.Lin.radd q15 _ q22 _ (@Tropic.spot_intro q15 _ 4 q22 53 rfl rfl) _ _ (@Tropic.spot_intro q15 _ 2 _ 53 rfl rfl) q7 _ (@Tropic.spot_intro q15 _ 8 q7 53 rfl rfl)
           (@Tropic.Op.subRow q15 q7 _))) _ q46
         have q48 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q15 _ _ (@Tropic.Lin.radd q15 _ _ _ (@Tropic.spot_intro q15 _ 6 _ 53 rfl rfl) q18 _ (@Tropic.spot_intro q15 _ 3 q18 53 rfl rfl) _ _ (@Tropic.spot_intro q15 _ 7 _ 53 rfl rfl)
           (@Tropic.Op.subRow q15 _ q18)) _ (@Tropic.Lin.radd q15 _ _ _ (@Tropic.spot_intro q15 _ 2 _ 53 rfl rfl) _ _ (@Tropic.spot_intro q15 _ 7 _ 53 rfl rfl) _ _ (@Tropic.spot_intro q15 _ 6 _ 53 rfl rfl)
           (@Tropic.Op.subRow q15 _ _))) _ q47
         have q49 := Tropic.Lin.ofGood _ _ false q22 true _ _ (Tropic.spot_intro q15 q43 9 q24 53 rfl rfl) rfl
         have q55 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
         let q56 := Scale.v q3.u
         have q57 := @Iff.mp _ (¬Tropic.Cmp q15 q56 q36 q16) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
         let q58 := Scale.v q3.r
         have q59 := Tropic.Step.cmp_link q15 q58 q36 q16 (And.left q55) (Tropic.Step.cmp_z _ _ _ _ q57)
         have q69 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q15 q43 _ (@Tropic.Lin.radd q15 q43 _ _ (@Tropic.spot_intro q15 q43 6 _ 53 rfl rfl) q18 _ (Tropic.spot_intro q15 q43 3 q18 53 rfl rfl) _ _
           (@Tropic.spot_intro q15 q43 7 _ 53 rfl rfl) (@Tropic.Op.subRow q15 _ q18))) _ (@Tropic.Lin.rzNeg q15 q43 _ (@Tropic.Lin.radd q15 q43 q23 _ (Tropic.spot_intro q15 q43 2 q23 53 rfl rfl) _ _
           (@Tropic.spot_intro q15 q43 7 _ 53 rfl rfl) _ _ (@Tropic.spot_intro q15 q43 6 _ 53 rfl rfl) (@Tropic.Op.subRow q15 _ _)))
         have q73 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q15 q43 q23 _ (Tropic.spot_intro q15 q43 2 q23 53 rfl rfl) _ _ (@Tropic.spot_intro q15 q43 7 _ 53 rfl rfl) _ _ (@Tropic.spot_intro q15 q43 6 _ 53 rfl rfl)
           (@Tropic.Op.subRow q15 _ _)) _ (@Tropic.Lin.rzNeg q15 q43 _ (@Tropic.Lin.radd q15 q43 q22 _ (Tropic.spot_intro q15 q43 4 q22 53 rfl rfl) q23 _ (Tropic.spot_intro q15 q43 2 q23 53 rfl rfl) q7 _
           (Tropic.spot_intro q15 q43 8 q7 53 rfl rfl) (@Tropic.Op.subRow q15 q7 q23)))
         have q74 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q15 q43 _ _ (@Tropic.spot_intro q15 q43 6 _ 53 rfl rfl) q18 _ (Tropic.spot_intro q15 q43 3 q18 53 rfl rfl) _ _ (@Tropic.spot_intro q15 q43 7 _ 53 rfl rfl)
           (@Tropic.Op.subRow q15 _ q18)) _ q73
         have q76 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q15 q43 0 q16 53 rfl rfl)
         let q77 := Tropic.Mag.join q15 (Tropic.Mag.join q15 (Tropic.Mag.join q15 (Tropic.Mag.join q15 (Tropic.Mag.join q15 q5 q39) q58) (Scale.v q3.h)) q33) q56
         have q78 := Tropic.Mag.ofUnit _ _ q77 _ (Tropic.Mag.negUnit _ _ _ q76)
         have q79 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q15 q77 _ q33 (@Tropic.Mag.leftMark q15 q77 _ q56 (@Tropic.Mag.rootMark q15 q77)))
         have q80 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q79)
         have q81 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q15 q43 10 _ 53 rfl rfl) q80
         have q82 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q78 2) _ q81
         have q83 := @Iff.mp _ (¬Tropic.Cmp q15 (Scale.v q3.h) q5 q16) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q55))
         have q84 := Tropic.Mag.weak _ _ _ q21 _ _ (Tropic.spot_intro q15 q43 11 q5 53 rfl rfl) _ _ (@Tropic.spot_intro q15 q43 10 _ 53 rfl rfl) (Tropic.Step.cost_lb q15 q5) (Tropic.Step.cmp_z _ _ _ _ q83) (Tropic.Mag.twoMark q15 q77)
         have q85 := Tropic.spot_intro q15 q43 13 (HPrime.log p) 53 rfl rfl
         have q88 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q15 q43 _ (@Tropic.Lin.radd q15 q43 q37 _ (@Tropic.spot_intro q15 q43 32 q37 53 rfl rfl) q28 _ (Tropic.spot_intro q15 q43 19 q28 53 rfl rfl) q16 _
           (Tropic.spot_intro q15 q43 0 q16 53 rfl rfl) (@Tropic.Op.subRow q15 q16 q28))) _ (@Tropic.Lin.rzNeg q15 q43 _ (@Tropic.Lin.radd q15 q43 q35 _ (@Tropic.spot_intro q15 q43 27 q35 53 rfl rfl) q16 _
           (Tropic.spot_intro q15 q43 0 q16 53 rfl rfl) q34 _ (@Tropic.spot_intro q15 q43 26 q34 53 rfl rfl) (@Tropic.Op.subRow q15 q34 q16)))
         have q89 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q15 q43 _ _ (@Tropic.spot_intro q15 q43 31 _ 53 rfl rfl) q32 _ (@Tropic.spot_intro q15 q43 23 q32 53 rfl rfl) q34 _ (@Tropic.spot_intro q15 q43 26 q34 53 rfl rfl)
           (@Tropic.Op.subRow q15 q34 q32)) _ q88
         have q92 := Tropic.spot_intro q15 q43 31 (Tropic.Op.sub q15 q34 q32) 53 rfl rfl
         have q93 := @Iff.mp _ (Tropic.Good q15 true true (Tropic.Op.sub q15 q34 q32)) (Tropic.Op.leSub q15 q34 q32) (@And.left _ _ (@booking_load q2))
         have q96 := fun (q94 : ¬Tropic.Good q15 true false q37) => @Iff.mp (q28 < 1) _ (Tropic.Op.ltNot q15 q28 q16) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q15 q16 q28) (@Tropic.Step.sign_cover q15 q37 q94))
         have q97 := Tropic.Lin.ofGood _ _ _ q28 _ _ _ (Tropic.spot_intro q15 q43 32 q37 53 rfl rfl) (Classical.byContradiction q96)
         have q100 := fun (q98 : ¬Tropic.Good q15 true false q35) => @Iff.mp (1 < q34) _ (Tropic.Op.ltNot q15 q16 q34) (@And.left _ _ (@gaps_floorWide q2)) (@Iff.mpr _ _ (@Tropic.Op.leSub q15 q34 q16) (@Tropic.Step.sign_cover q15 q35 q98))
         have q101 := Tropic.Lin.ofGood _ _ _ q28 _ _ _ (Tropic.spot_intro q15 q43 27 q35 53 rfl rfl) (Classical.byContradiction q100)
         have q102 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 53 32)) q97 (Tropic.Pack.spot (Nat.pow 53 27)) q101
         have q103 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 31))) (Tropic.Lin.ofGood _ _ _ q28 _ _ _ q92 q93) _ q102
         have q105 := fun (q87 : ¬Tropic.Promo q15 true q28 q32) => have q90 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q15 q43 23 q32 53 rfl rfl) q87 :); have q91 := (Tropic.Lin.plus _ _ _ _ _
           (Tropic.Lin.ofZero _ _ true q28 _ q89) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 23))) q90 :);
           (Tropic.Lin.finish q15 q43 true q28 true (Tropic.Pack.spot (Nat.pow 53 19)) (Tropic.spot_intro q15 q43 19 q28 53 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
              (Nat.pow 53 31)) (Tropic.Pack.spot (Nat.pow 53 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 26)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 32))
              (Tropic.Pack.spot (Nat.pow 53 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 0))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 27)) (Tropic.Pack.spot (Nat.pow 53 0)))
              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 26))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 23)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 31))) (Tropic.Pack.plus (Tropic.Pack.spot
              (Nat.pow 53 32)) (Tropic.Pack.spot (Nat.pow 53 27))))) (Tropic.Lin.plus _ _ _ _ _ q91 _ q103) 0 (@Tropic.checked q15 q43 _ 53 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q15 q24 q28) (@HB.ell_pos _)) :)
         have q106 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q105)
         have q109 := fun (q107 : Tropic.Good q15 false false q28) => @Iff.mp (0 < q28) (¬Tropic.Good q15 true true q28) (Tropic.Op.ltNot q15 q24 q28) (HB.ell_pos (Slot.I s)) (Tropic.Step.of_zero q15 q28 true q107)
         have q111 := fun (q86 : Tropic.Good q15 false false q25) => Tropic.Step.cmp_link _ q21 _ _ q106 q109 (@Tropic.Step.prod_left q15 q25 _ q32 (@Tropic.Op.divRow q15 q25 q27) q86)
         have q113 := Tropic.spot_intro q15 q43 33 (Tropic.Op.inv q15 2) 53 rfl rfl
         have q114 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q15 2)
         have q115 := Tropic.Lin.rscale _ _ _ _ q113 _ _ (Tropic.spot_intro q15 q43 0 q16 53 rfl rfl) _ _ q114
         have q116 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q15 q16 2) (Tropic.Op.oneRow q15)
         have q117 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q15 q43 34 (1 / 2) 53 rfl rfl) _ _ q113 _ _ q116
         have q118 := Tropic.Lin.rzPlus _ _ _ q115 _ (Tropic.Lin.rzTimes _ _ _ q117 2)
         have q119 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q15 q43 _ (@Tropic.Lin.radd q15 q43 _ _ (@Tropic.spot_intro q15 q43 35 _ 53 rfl rfl) _ _ q85 _ _ (Tropic.spot_intro q15 q43 34 (1 / 2) 53 rfl rfl)
           (@Tropic.Op.subRow q15 _ _)) 2) _ (@Tropic.Lin.rzNeg q15 q43 _ (@Tropic.Lin.radd q15 q43 q37 _ (Tropic.spot_intro q15 q43 32 q37 53 rfl rfl) q28 _ (Tropic.spot_intro q15 q43 19 q28 53 rfl rfl) q16 _
           (Tropic.spot_intro q15 q43 0 q16 53 rfl rfl) (@Tropic.Op.subRow q15 q16 q28)))
         have q120 := Tropic.Lin.ofZero _ _ true q28 _ (Tropic.Lin.rzPlus _ _ _ q118 _ q119)
         have q122 := Tropic.spot_intro q15 q43 35 (Tropic.Op.sub q15 (1 / 2) (HPrime.log p)) 53 rfl rfl
         have q123 := @Iff.mp _ (Tropic.Good q15 true true (Tropic.Op.sub q15 (1 / 2) (HPrime.log p))) (Tropic.Op.leSub q15 (1 / 2) (HPrime.log p)) (And.left (HPrime.log_bounds p))
         have q124 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 35))) (Tropic.Lin.ofGood _ _ _ q28 _ _ _ q122 q123) 2
         have q125 := Tropic.Lin.plus _ _ _ _ _ q124 (Tropic.Pack.spot (Nat.pow 53 32)) q97
         have q128 := fun (q112 : ¬Tropic.Promo q15 true q28 (HPrime.log p)) => have q121 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 13))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q85 q112) 2 :);
           have q126 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q120 _ q121) _ q125 :);
           (Tropic.Lin.finish q15 q43 true q28 true (Tropic.Pack.spot (Nat.pow 53 19)) (Tropic.spot_intro q15 q43 19 q28 53 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
              (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 53 33)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 53 0)) 1))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 53 34)) 1)
              (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 53 33)) 1))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 35)) (Tropic.Pack.spot (Nat.pow 53 13)))
              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 34)))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 32)) (Tropic.Pack.spot (Nat.pow 53 19))) (Tropic.Pack.swap (Tropic.Pack.spot
              (Nat.pow 53 0))))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 13))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 35))) 2) (Tropic.Pack.spot
              (Nat.pow 53 32)))) q126 0 (@Tropic.checked q15 q43 _ 53 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q15 q24 q28) (HB.ell_pos (Slot.I s))) :)
         have q129 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q128)
         have q130 := Tropic.Step.prod_nz q15 q25 (HPrime.log p) q26 rfl q111 (Tropic.Step.cmp_link _ q21 _ _ q129 q109)
         have q131 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q15 q43 12 q25 53 rfl rfl) _ _ q85 _ _ (Tropic.spot_intro q15 q43 14 q26 53 rfl rfl) rfl q130
         have q133 := @Iff.mp _ (¬Tropic.Cmp q15 (Scale.v q3.sharp) q27 (hnatCast q3.T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q3))
         have q135 := fun (q132 : Tropic.Good q15 false false (Tropic.Op.inv q15 q27)) => have q134 := (Iff.mp (@Tropic.Step.inv_good q15 q27 _ rfl _ _) q132 :); (Tropic.Step.cmp_z _ _ _ _ q133 q134 :)
         have q136 := Tropic.Step.prod_nz _ q26 _ (q26 / q27) (Tropic.Op.divRow q15 q26 q27) q130 q135
         have q137 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q15 q43 14 q26 53 rfl rfl) _ _ (@Tropic.spot_intro q15 q43 15 _ 53 rfl rfl) _ _ (@Tropic.spot_intro q15 q43 16 _ 53 rfl rfl) (Tropic.Op.divRow q15 q26 q27) q136
         have q138 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q77 _ q131) _ (Tropic.Mag.ofUnit _ _ q77 _ q137)
         have q139 := Tropic.Mag.plus _ _ _ _ q82 _ (Tropic.Mag.plus _ _ _ _ q84 _ q138)
         have q140 := Tropic.spot_intro q15 q43 18 (Slot.t s) 53 rfl rfl
         have q143 := fun (q141 : Tropic.Good q15 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q15 true true (Slot.t s)) (Tropic.Op.ltNot q15 q24 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero q15 (Slot.t s) true q141)
         have q144 := Tropic.Step.prod_nz q15 (Slot.t s) q28 q29 rfl q143 q109
         have q145 := Tropic.Mag.ofMul _ _ _ _ q140 _ _ (Tropic.spot_intro q15 q43 19 q28 53 rfl rfl) _ _ (Tropic.spot_intro q15 q43 20 q29 53 rfl rfl) rfl q144
         have q148 := fun (q146 : Tropic.Good q15 false false q30) => @Iff.mp (0 < q42) (¬Tropic.Good q15 true true q42) (Tropic.Op.ltNot q15 q24 q42) (HB.a_pos (Slot.I s)) (@Iff.mp _ _ (@Tropic.Step.inv_good q15 q42 q30 rfl _ _)
           (@Tropic.Step.of_zero q15 q30 _ q146))
         have q149 := Tropic.Step.prod_nz q15 q29 q30 q31 (Tropic.Op.divRow q15 q29 q42) q144 q148
         have q150 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q15 q43 20 q29 53 rfl rfl) _ _ (Tropic.spot_intro q15 q43 21 q30 53 rfl rfl) _ _ (Tropic.spot_intro q15 q43 22 q31 53 rfl rfl) (Tropic.Op.divRow q15 q29 q42) q149
         have q151 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q77 _ q145) _ (Tropic.Mag.ofUnit _ _ q77 _ q150)
         have q153 := Tropic.Mag.ofUnit _ _ q77 _ (@Tropic.Mag.negUnit q15 q43 _ (@Tropic.Mag.ofMul q15 q43 q25 _ (Tropic.spot_intro q15 q43 12 q25 53 rfl rfl) _ _ (@Tropic.spot_intro q15 q43 15 _ 53 rfl rfl) q32 _
           (Tropic.spot_intro q15 q43 23 q32 53 rfl rfl) (@Tropic.Op.divRow q15 q25 q27) (@Tropic.Step.cmp_link q15 q21 q28 q32 q106 q109)))
         have q154 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q79)
         have q155 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q15 q43 23 q32 53 rfl rfl) _ _ (Tropic.spot_intro q15 q43 0 q16 53 rfl rfl) (@And.right _ _ (@booking_load q2)) (Tropic.Step.cmp_link _ q21 _ _ q106 q109) q154
         have q156 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q15 q43 24 _ 53 rfl rfl) (@Tropic.Mag.rightMark q15 q77 _ q33 (@Tropic.Mag.leftMark q15 q77 _ q56 (@Tropic.Mag.rootMark q15 q77)))
         have q157 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q155 2) _ q156
         have q159 := @Iff.mp _ (¬Tropic.Cmp q15 q56 q33 q16) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap q2)))
         have q160 := Tropic.Mag.weak _ _ _ q21 _ _ (Tropic.spot_intro q15 q43 25 q33 53 rfl rfl) _ _ (@Tropic.spot_intro q15 q43 24 _ 53 rfl rfl) (Tropic.Step.cost_lb q15 q33) (Tropic.Step.cmp_z _ _ _ _ q159) (Tropic.Mag.twoMark q15 q77)
         have q161 := Tropic.Mag.weak _ _ _ _ _ _ q85 _ _ (Tropic.spot_intro q15 q43 0 q16 53 rfl rfl) (@Tropic.Op.impApp _ _ (@Settings.on_p q3 p) hp) (Tropic.Step.cmp_link _ q21 _ _ q129 q109) (@Tropic.Mag.rightMark q15 q77 _ q56
           (@Tropic.Mag.rootMark q15 q77))
         have q164 := Tropic.spot_intro q15 q43 36 (Tropic.Op.sub q15 (Slot.t s) q33) 53 rfl rfl
         have q165 := @Iff.mp _ (Tropic.Good q15 true true (Tropic.Op.sub q15 (Slot.t s) q33)) (Tropic.Op.leSub q15 (Slot.t s) q33) (@And.right _ _ (@And.right _ _ hs))
         have q166 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ q164 q165
         have q170 := fun (q162 : ¬Tropic.Promo q15 true (Slot.t s) q33) => have q163 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q15 q43 25 q33 53 rfl rfl) q162 :); have q167 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
           (Tropic.Pack.spot (Nat.pow 53 25))) q163 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 36))) q166 :); have q168 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q15 q43 _ _ _ (@Tropic.Lin.radd q15 q43 _ _
           (@Tropic.spot_intro q15 q43 36 _ 53 rfl rfl) q33 _ (Tropic.spot_intro q15 q43 25 q33 53 rfl rfl) _ _ q140 (@Tropic.Op.subRow q15 _ q33))) _ q167 :);
           (Tropic.Lin.finish q15 q43 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 53 18)) q140 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 36)) (Tropic.Pack.spot (Nat.pow 53 25)))
              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 18)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 36))))) q168 0
              (@Tropic.checked q15 q43 _ 53 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q15 q24 (Slot.t s)) (Slot.t_pos s)) :)
         have q171 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q170)
         have q172 := Tropic.Mag.weak _ _ _ q21 _ _ q140 _ _ (Tropic.spot_intro q15 q43 25 q33 53 rfl rfl) q171 q143 (Tropic.Mag.twoMark q15 q77)
         have q174 := Tropic.Mag.rootMark q15 (Tropic.Mag.join q15 (Tropic.Mag.join q15 (Tropic.Mag.join q15 (Tropic.Mag.join q15 (Scale.v q3.h) q33) q34) q39) q58)
         have q175 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q174)
         have q176 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q175)
         have q177 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q15 q43 24 _ 53 rfl rfl) q176
         have q178 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q15 q43 _ _ q76) _ q177
         have q181 := Tropic.spot_intro q15 q43 40 (Tropic.Op.sub q15 q30 q33) 53 rfl rfl
         have q182 := @Iff.mp _ (Tropic.Good q15 true true (Tropic.Op.sub q15 q30 q33)) (Tropic.Op.leSub q15 q30 q33) (@And.left _ _ (@And.right _ _ hs))
         have q187 := fun (q185 : Tropic.Good q15 true true q30) => @Iff.mp (0 < q42) (¬Tropic.Good q15 true true q42) (Tropic.Op.ltNot q15 q24 q42) (HB.a_pos (Slot.I s)) (@Iff.mp _ _ (@Tropic.Step.inv_good q15 q42 q30 rfl _ _) q185)
         have q189 := fun (q179 : ¬Tropic.Cmp q15 q21 q30 q33) => have q180 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q15 q43 25 q33 53 rfl rfl) q179 :); have q183 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
           (Tropic.Pack.spot (Nat.pow 53 25))) q180 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 40))) (Tropic.Lin.ofGood _ _ _ q30 _ _ _ q181 q182) :); have q184 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q15 q43 _ q30 _
           (@Tropic.Lin.radd q15 q43 _ _ (@Tropic.spot_intro q15 q43 40 _ 53 rfl rfl) q33 _ (Tropic.spot_intro q15 q43 25 q33 53 rfl rfl) q30 _ (Tropic.spot_intro q15 q43 21 q30 53 rfl rfl) (@Tropic.Op.subRow q15 q30 q33))) _ q183 :);
           (Tropic.Lin.finish q15 q43 true q30 true (Tropic.Pack.spot (Nat.pow 53 21)) (Tropic.spot_intro q15 q43 21 q30 53 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 40)) (Tropic.Pack.spot
              (Nat.pow 53 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 21)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 40))))) q184 0
              (@Tropic.checked q15 q43 _ 53 rfl rfl) q187 :)
         have q190 := Tropic.Mag.twoMark q15 (Tropic.Mag.join q15 (Tropic.Mag.join q15 (Tropic.Mag.join q15 (Tropic.Mag.join q15 (Scale.v q3.h) q33) q34) q39) q58)
         have q191 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q15 q43 21 q30 53 rfl rfl) _ _ (Tropic.spot_intro q15 q43 25 q33 53 rfl rfl) (Classical.byContradiction q189) q148 q190
         have q195 := @Iff.mp _ (¬Tropic.Cmp q15 q33 q34 q16) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap q2)))
         have q196 := @Iff.mp _ (¬Tropic.Cmp q15 q56 q34 q16) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide q2)))
         have q197 := Tropic.Mag.weak _ _ _ q21 _ _ (Tropic.spot_intro q15 q43 26 q34 53 rfl rfl) _ _ (@Tropic.spot_intro q15 q43 37 _ 53 rfl rfl) (Tropic.Step.cost_lb q15 q34) (Tropic.Step.cmp_z _ _ _ _ q196) q190
         have q198 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q15 q43 _ q34 _ (@Tropic.spot_intro q15 q43 37 _ 53 rfl rfl) (@Tropic.Mag.rightMark q15 _ _ q34 q175)) _ q197
         have q199 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q15 q43 _ _ q76) _ q198
         have q200 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q15 q43 0 q16 53 rfl rfl) _ _ (Tropic.spot_intro q15 q43 26 q34 53 rfl rfl) q195 q59 _ q199 (@Tropic.checked q15 q43 _ 53 rfl rfl)
         have q201 := @Iff.mp _ (¬Tropic.Cmp q15 q34 q39 q16) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide q2)))
         have q202 := @Iff.mp _ (¬Tropic.Cmp q15 q56 q39 q16) (@Iff.refl _) (@And.left _ _ (@gaps_d q2))
         have q203 := Tropic.Mag.weak _ _ _ q21 _ _ (Tropic.spot_intro q15 q43 38 q39 53 rfl rfl) _ _ (@Tropic.spot_intro q15 q43 39 _ 53 rfl rfl) (Tropic.Step.cost_lb q15 q39) (Tropic.Step.cmp_z _ _ _ _ q202) q190
         have q204 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q15 q43 _ q39 _ (@Tropic.spot_intro q15 q43 39 _ 53 rfl rfl) (@Tropic.Mag.rightMark q15 _ _ q39 (Tropic.Mag.leftMark _ _ _ _ q174))) _ q203
         have q205 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q15 q43 _ _ q76) _ q204
         have q206 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q15 q43 0 q16 53 rfl rfl) _ _ (Tropic.spot_intro q15 q43 38 q39 53 rfl rfl) q201 q59 _ q205 (@Tropic.checked q15 q43 _ 53 rfl rfl)
         have q208 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q15 q43 0 q16 53 rfl rfl) _ _ (Tropic.spot_intro q15 q43 28 q36 53 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@gaps_d q2))) q59 _
           (@Tropic.Mag.weak q15 q43 _ q58 q36 _ (Tropic.spot_intro q15 q43 28 q36 53 rfl rfl) q16 _ (Tropic.spot_intro q15 q43 0 q16 53 rfl rfl) (And.left q55) (Tropic.Step.cmp_z _ _ _ _ q57) (@Tropic.Mag.rightMark q15 _ _ q58 q174))
           (@Tropic.checked q15 q43 _ 53 rfl rfl)
         have q209 := @Iff.mp _ (¬Tropic.Cmp q15 q58 (Scale.v q3.h) q16) (@Iff.refl _) (@And.left _ _ (@And.right _ _ q55))
         have q210 := Tropic.Mag.weak _ _ _ q21 _ _ (@Tropic.spot_intro q15 q43 29 _ 53 rfl rfl) _ _ (@Tropic.spot_intro q15 q43 30 _ 53 rfl rfl) (@Tropic.Step.cost_lb q15 _) (Tropic.Step.cmp_z _ _ _ _ q209) q190
         have q211 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q15 q43 _ _ _ (@Tropic.spot_intro q15 q43 30 _ 53 rfl rfl) (@Tropic.Mag.leftMark q15 _ _ q33 (Tropic.Mag.leftMark _ _ _ _ q175))) _ q210
         have q212 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q15 q43 _ _ q76) _ q211
         have q213 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q15 q43 0 q16 53 rfl rfl) _ _ (@Tropic.spot_intro q15 q43 29 _ 53 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _ q55))) q59 _ q212
           (@Tropic.checked q15 q43 _ 53 rfl rfl)
         have q215 := fun (q173 : Tropic.Cmp q15 q21 q5 q30) => have q192 := (Tropic.Mag.plus _ _ _ _ q191 _ (@Tropic.Mag.weak q15 q43 _ q21 q5 _ (Tropic.spot_intro q15 q43 11 q5 53 rfl rfl) q30 _
           (Tropic.spot_intro q15 q43 21 q30 53 rfl rfl) q173 (Tropic.Step.cmp_z _ _ _ _ q83) q190) :); have q193 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q15 q43 _ q21 q33 _ (Tropic.spot_intro q15 q43 25 q33 53 rfl rfl) _ _
           (@Tropic.spot_intro q15 q43 24 _ 53 rfl rfl) (Tropic.Step.cost_lb q15 q33) (Tropic.Step.cmp_z _ _ _ _ q159) (@Tropic.Mag.twoMark q15 _)) _ q192 :); have q194 := (Tropic.Mag.forceOut _ _ _ _ _ _
           (Tropic.spot_intro q15 q43 0 q16 53 rfl rfl) _ _ (Tropic.spot_intro q15 q43 11 q5 53 rfl rfl) q83 q59 _ (Tropic.Mag.plus _ _ _ _ q178 _ q193) (@Tropic.checked q15 q43 _ 53 rfl rfl) :); have q207 := (Tropic.Mag.joinOut _ _ _ _
           (Tropic.Mag.joinOut _ _ _ _ q194 q200) q206 :); have q214 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q207 q208) q213 :); (Tropic.Mag.finish _ _ q214 :)
         have q216 := Tropic.Mag.strong _ _ q77 _ _ _ (Tropic.spot_intro q15 q43 21 q30 53 rfl rfl) _ _ (Tropic.spot_intro q15 q43 11 q5 53 rfl rfl) q215 q148
         have q220 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q15 q43 _ q33 _ (@Tropic.spot_intro q15 q43 24 _ 53 rfl rfl) (@Tropic.Mag.leftMark q15 _ q33 q56 (@Tropic.Mag.rootMark q15 _))) _ (@Tropic.Mag.weak q15 q43 _ q21 q33 _
           (Tropic.spot_intro q15 q43 25 q33 53 rfl rfl) _ _ (@Tropic.spot_intro q15 q43 24 _ 53 rfl rfl) (Tropic.Step.cost_lb q15 q33) (Tropic.Step.cmp_z _ _ _ _ q159) (@Tropic.Mag.twoMark q15 _))
         have q221 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q15 q43 _ _ q76) _ q220
         have q222 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q15 q43 0 q16 53 rfl rfl) _ _ (Tropic.spot_intro q15 q43 25 q33 53 rfl rfl) q159 q59 _ q221 (@Tropic.checked q15 q43 _ 53 rfl rfl)
         have q224 := fun (q217 : Tropic.Cmp q15 q21 q34 q28) => have q218 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q15 q43 _ q56 _ _ q85 q16 _ (Tropic.spot_intro q15 q43 0 q16 53 rfl rfl) (@Tropic.Op.impApp _ _
           (@Settings.on_p q3 p) hp) (Tropic.Step.cmp_link _ q21 _ _ q129 q109) (@Tropic.Mag.rightMark q15 _ q33 q56 (@Tropic.Mag.rootMark q15 _))) _ (@Tropic.Mag.plus q15 q43 _ _ (@Tropic.Mag.weak q15 q43 _ q21 q28 _
           (Tropic.spot_intro q15 q43 19 q28 53 rfl rfl) _ _ q85 q129 q109 (@Tropic.Mag.twoMark q15 _)) _ (@Tropic.Mag.weak q15 q43 _ q21 q34 _ (Tropic.spot_intro q15 q43 26 q34 53 rfl rfl) q28 _
           (Tropic.spot_intro q15 q43 19 q28 53 rfl rfl) q217 (Tropic.Step.cmp_z _ _ _ _ q196) (@Tropic.Mag.twoMark q15 _))) :); have q219 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q15 q43 0 q16 53 rfl rfl) _ _
           (Tropic.spot_intro q15 q43 26 q34 53 rfl rfl) q195 q59 _ q218 (@Tropic.checked q15 q43 _ 53 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q219 q222) :)
         have q225 := Tropic.Mag.strong _ _ q77 _ _ _ (Tropic.spot_intro q15 q43 19 q28 53 rfl rfl) _ _ (Tropic.spot_intro q15 q43 26 q34 53 rfl rfl) q224 q109
         have q226 := Tropic.Mag.plus _ _ _ _ q172 _ (Tropic.Mag.plus _ _ _ _ q216 _ q225)
         have q227 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q160 _ q161) _ q226
         have q231 := Tropic.Lin.ofZero _ _ true q37 _ (@Tropic.Lin.rzNeg q15 q43 _ (@Tropic.Lin.radd q15 q43 q37 _ (Tropic.spot_intro q15 q43 32 q37 53 rfl rfl) q28 _ (Tropic.spot_intro q15 q43 19 q28 53 rfl rfl) q16 _
           (Tropic.spot_intro q15 q43 0 q16 53 rfl rfl) (@Tropic.Op.subRow q15 q16 q28)))
         have q235 := fun (q233 : ¬Tropic.Good q15 true false q28) => @Iff.mp (0 < q28) (¬Tropic.Good q15 true true q28) (Tropic.Op.ltNot q15 q24 q28) (HB.ell_pos (Slot.I s)) (Tropic.Step.sign_cover _ _ q233)
         have q236 := Tropic.Lin.ofGood _ _ _ q37 _ _ _ (Tropic.spot_intro q15 q43 19 q28 53 rfl rfl) (Classical.byContradiction q235)
         have q240 := fun (q238 : Tropic.Good q15 true true q37) => @Iff.mp (q28 < 1) _ (Tropic.Op.ltNot q15 q28 q16) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q15 q16 q28) q238)
         have q242 := fun (q230 : ¬Tropic.Cmp q15 q21 q37 q16) => have q232 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q15 q43 0 q16 53 rfl rfl) q230 :); have q237 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
           (Tropic.Pack.spot (Nat.pow 53 0))) q232 (Tropic.Pack.spot (Nat.pow 53 19)) q236 :); (Tropic.Lin.finish q15 q43 true q37 true (Tropic.Pack.spot (Nat.pow 53 32)) (Tropic.spot_intro q15 q43 32 q37 53 rfl rfl) (Tropic.Pack.plus
                                                                                                  (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 32)) (Tropic.Pack.spot (Nat.pow 53 19))) (Tropic.Pack.swap
                                                                                                  (Tropic.Pack.spot (Nat.pow 53 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 0))) (Tropic.Pack.spot
                                                                                                  (Nat.pow 53 19)))) (Tropic.Lin.plus _ _ _ _ _ q231 _ q237) 0 (@Tropic.checked q15 q43 _ 53 rfl rfl) q240 :)
         have q246 := fun (q243 : Tropic.Good q15 false false q37) => have q244 := (@Iff.mpr _ (Tropic.Good q15 true true q37) (Tropic.Op.leSub q15 q16 q28) (Tropic.Step.of_zero _ _ true q243) :);
           (@Iff.mp (q28 < 1) _ (Tropic.Op.ltNot q15 q28 q16) (Slot.ell_lt s) q244 :)
         have q247 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q15 q43 32 q37 53 rfl rfl) _ _ (Tropic.spot_intro q15 q43 0 q16 53 rfl rfl) (Classical.byContradiction q242) q246 (Tropic.Mag.twoMark q15 q33)
         have q250 := fun (q229 : Tropic.Cmp q15 q21 q34 q37) => have q248 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q15 q43 26 q34 53 rfl rfl) _ _ (Tropic.spot_intro q15 q43 32 q37 53 rfl rfl) q229 (Tropic.Step.cmp_z _ _ _ _ q196)
           (Tropic.Mag.twoMark q15 q33) :); have q249 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q15 q43 0 q16 53 rfl rfl) _ _ (Tropic.spot_intro q15 q43 26 q34 53 rfl rfl) q195 q59 _ (Tropic.Mag.plus _ _ _ _ q247 _ q248)
           (@Tropic.checked q15 q43 _ 53 rfl rfl) :); (Tropic.Mag.finish _ _ q249 :)
         have q251 := Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q15 q43 32 q37 53 rfl rfl) q250
         have q254 := Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q15 q43 19 q28 53 rfl rfl) q224
         have q255 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q15 q43 _ q34 _ q88) (Tropic.Pack.spot (Nat.pow 53 19)) q254
         have q257 := fun (q228 : ¬Tropic.Cmp q15 q21 q34 q35) => have q252 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q15 q43 27 q35 53 rfl rfl) q228 :); have q253 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
           (Nat.pow 53 32)) q251 (Tropic.Pack.spot (Nat.pow 53 27)) q252 :); (Tropic.Lin.finish q15 q43 false q34 false (Tropic.Pack.spot (Nat.pow 53 26)) (Tropic.spot_intro q15 q43 26 q34 53 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 32)) (Tropic.Pack.spot (Nat.pow 53 19))) (Tropic.Pack.swap
                                                                                (Tropic.Pack.spot (Nat.pow 53 0))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 27)) (Tropic.Pack.spot (Nat.pow 53 0)))
                                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 26)))))) (Tropic.Pack.spot (Nat.pow 53 19))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 32))
                                                                                (Tropic.Pack.spot (Nat.pow 53 27)))) (Tropic.Lin.plus _ _ _ _ _ q255 _ q253) 0 (@Tropic.checked q15 q43 _ 53 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q196) :)
         have q258 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q15 q43 26 q34 53 rfl rfl) _ _ (Tropic.spot_intro q15 q43 27 q35 53 rfl rfl) (Classical.byContradiction q257) (Tropic.Step.cmp_z _ _ _ _ q196) (Tropic.Mag.twoMark q15 q77)
         have q260 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q15 q43 _ _ q92 q32 _ (Tropic.spot_intro q15 q43 23 q32 53 rfl rfl) q34 _ (Tropic.spot_intro q15 q43 26 q34 53 rfl rfl) (@Tropic.Op.subRow q15 q34 q32)) _
           (@Tropic.Lin.rzNeg q15 q43 _ (@Tropic.Lin.radd q15 q43 q35 _ (Tropic.spot_intro q15 q43 27 q35 53 rfl rfl) q16 _ (Tropic.spot_intro q15 q43 0 q16 53 rfl rfl) q34 _ (Tropic.spot_intro q15 q43 26 q34 53 rfl rfl)
           (@Tropic.Op.subRow q15 q34 q16)))
         have q263 := fun (q261 : ¬Tropic.Good q15 true false q16) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q261)
         have q264 := Tropic.Lin.ofGood _ _ _ q35 _ _ _ (Tropic.spot_intro q15 q43 0 q16 53 rfl rfl) (Classical.byContradiction q263)
         have q265 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q35 _ q260) (Tropic.Pack.spot (Nat.pow 53 0)) q264
         have q270 := fun (q268 : Tropic.Good q15 true true q35) => @Iff.mp (1 < q34) _ (Tropic.Op.ltNot q15 q16 q34) (@And.left _ _ (@gaps_floorWide q2)) (@Iff.mpr _ _ (@Tropic.Op.leSub q15 q34 q16) q268)
         have q272 := fun (q259 : ¬Tropic.Cmp q15 q21 q35 q32) => have q266 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q15 q43 23 q32 53 rfl rfl) q259 :); have q267 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
           (Tropic.Pack.spot (Nat.pow 53 23))) q266 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 31))) (@Tropic.Lin.ofGood q15 q43 _ q35 _ _ _ q92 q93) :);
           (Tropic.Lin.finish q15 q43 true q35 true (Tropic.Pack.spot (Nat.pow 53 27)) (Tropic.spot_intro q15 q43 27 q35 53 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
              (Nat.pow 53 31)) (Tropic.Pack.spot (Nat.pow 53 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 26)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 27)) (Tropic.Pack.spot
              (Nat.pow 53 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 26)))))) (Tropic.Pack.spot (Nat.pow 53 0))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 23))) (Tropic.Pack.swap (Tropic.Pack.spot
              (Nat.pow 53 31))))) (Tropic.Lin.plus _ _ _ _ _ q265 _ q267) 0 (@Tropic.checked q15 q43 _ 53 rfl rfl) q270 :)
         have q276 := fun (q273 : Tropic.Good q15 false false q35) => have q274 := (@Iff.mpr _ (Tropic.Good q15 true true q35) (Tropic.Op.leSub q15 q34 q16) (Tropic.Step.of_zero _ _ true q273) :);
           (@Iff.mp (1 < q34) _ (Tropic.Op.ltNot q15 q16 q34) (And.left (gaps_floorWide q2)) q274 :)
         have q277 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q15 q43 27 q35 53 rfl rfl) _ _ (Tropic.spot_intro q15 q43 23 q32 53 rfl rfl) (Classical.byContradiction q272) q276 (Tropic.Mag.twoMark q15 q77)
         have q279 := Tropic.Lin.rzPlus _ _ _ q69 _ (@Tropic.Lin.rzPlus q15 q43 _ (@Tropic.Lin.radd q15 q43 q22 _ (Tropic.spot_intro q15 q43 4 q22 53 rfl rfl) q23 _ (Tropic.spot_intro q15 q43 2 q23 53 rfl rfl) q7 _
           (Tropic.spot_intro q15 q43 8 q7 53 rfl rfl) (@Tropic.Op.subRow q15 q7 q23)) _ q44)
         have q280 := Tropic.Lin.ofGood _ _ false q9 false _ _ (Tropic.spot_intro q15 q43 9 q24 53 rfl rfl) rfl
         have q281 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q9 _ q279) (Tropic.Pack.spot (Nat.pow 53 9)) q280
         have q287 := Tropic.checked q15 q43 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 6)) (Tropic.Pack.spot (Nat.pow 53 3))) (Tropic.Pack.swap
           (Tropic.Pack.spot (Nat.pow 53 7))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 2)) (Tropic.Pack.spot (Nat.pow 53 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 6))))))
           (Tropic.Pack.spot (Nat.pow 53 2))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 3))) 1))) 53 rfl rfl
         have q303 := Tropic.spot_intro q15 q43 17 (Slot.nu s) 53 rfl rfl
         have q305 := Tropic.Lin.ofZero _ _ false (Slot.nu s) _ (@Tropic.Lin.rzNeg q15 q43 _ (@Tropic.Lin.radd q15 q43 q40 _ (Tropic.spot_intro q15 q43 41 q40 53 rfl rfl) q31 _ (Tropic.spot_intro q15 q43 22 q31 53 rfl rfl) _ _ q303
           (@Tropic.Op.subRow q15 _ q31)))
         have q318 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q15 q43 28 q36 53 rfl rfl) _ _ (Tropic.spot_intro q15 q43 0 q16 53 rfl rfl) (And.left q55) (Tropic.Step.cmp_z _ _ _ _ q57) (@Tropic.Mag.rightMark q15 q77 _ q58 q79)
         have q319 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q15 q43 0 q16 53 rfl rfl) _ _ (Tropic.spot_intro q15 q43 28 q36 53 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@gaps_d q2))) q59 _ q318
           (@Tropic.checked q15 q43 _ 53 rfl rfl)
         have q320 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q15 q77 _ q33 (@Tropic.Mag.leftMark q15 q77 _ q56 (@Tropic.Mag.rootMark q15 q77)))
         have q321 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q15 q43 30 _ 53 rfl rfl) q320
         have q322 := Tropic.Mag.plus _ _ _ _ q321 _ (@Tropic.Mag.weak q15 q43 q77 q21 _ _ (@Tropic.spot_intro q15 q43 29 _ 53 rfl rfl) _ _ (@Tropic.spot_intro q15 q43 30 _ 53 rfl rfl) (@Tropic.Step.cost_lb q15 _)
           (Tropic.Step.cmp_z _ _ _ _ q209) (Tropic.Mag.twoMark q15 q77))
         have q323 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q77 _ q76) _ q322
         have q324 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q15 q43 0 q16 53 rfl rfl) _ _ (@Tropic.spot_intro q15 q43 29 _ 53 rfl rfl) q209 q59 _ q323 (@Tropic.checked q15 q43 _ 53 rfl rfl)
         have q337 := Tropic.Lin.ofZero _ _ true q40 _ (@Tropic.Lin.rzPlus q15 q43 _ (@Tropic.Lin.radd q15 q43 _ _ (@Tropic.spot_intro q15 q43 42 _ 53 rfl rfl) _ _ q303 _ _ (@Tropic.spot_intro q15 q43 43 _ 53 rfl rfl)
           (@Tropic.Op.subRow q15 _ _)) _ (@Tropic.Lin.radd q15 q43 q40 _ (Tropic.spot_intro q15 q43 41 q40 53 rfl rfl) q31 _ (Tropic.spot_intro q15 q43 22 q31 53 rfl rfl) _ _ q303 (@Tropic.Op.subRow q15 _ q31)))
         have q338 := Tropic.spot_intro q15 q43 43 (Slot.mu s / Slot.b s) 53 rfl rfl
         have q342 := fun (q340 : ¬Tropic.Good q15 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q15 true true (Slot.t s)) (Tropic.Op.ltNot q15 q24 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.sign_cover _ _ q340)
         have q343 := Tropic.Step.prod_sign q15 (Slot.t s) q28 q29 rfl false false (Classical.byContradiction q342) (Classical.byContradiction q235)
         let q344 := Tropic.Op.inv q15 q41
         have q346 := Tropic.Lin.ofZero _ _ true q41 _ (@Tropic.Lin.rzNeg q15 q43 _ (@Tropic.Lin.radd q15 q43 _ _ (@Tropic.spot_intro q15 q43 44 _ 53 rfl rfl) q42 _ (@Tropic.spot_intro q15 q43 45 q42 53 rfl rfl) q41 _
           (Tropic.spot_intro q15 q43 46 q41 53 rfl rfl) (@Tropic.Op.subRow q15 q41 q42)))
         have q349 := fun (q347 : ¬Tropic.Good q15 true false q30) => @Iff.mp (0 < q42) (¬Tropic.Good q15 true true q42) (Tropic.Op.ltNot q15 q24 q42) (HB.a_pos (Slot.I s)) (@Iff.mp _ _ (@Tropic.Step.inv_good q15 q42 q30 rfl _ _)
           (@Tropic.Step.sign_cover q15 q30 q347))
         have q350 := Iff.mp (Tropic.Step.inv_good q15 q42 q30 rfl true false) (Classical.byContradiction q349)
         have q351 := Tropic.Lin.ofGood _ _ _ q41 _ _ _ (Tropic.spot_intro q15 q43 45 q42 53 rfl rfl) q350
         have q352 := Tropic.spot_intro q15 q43 44 (Tropic.Op.sub q15 q41 q42) 53 rfl rfl
         have q355 := fun (q353 : ¬Tropic.Good q15 true false (Tropic.Op.sub q15 q41 q42)) => Iff.mp (Tropic.Op.ltNot q15 q42 q41) (HB.lt (Slot.I s)) (@Iff.mpr _ _ (@Tropic.Op.leSub q15 q41 q42) (@Tropic.Step.sign_cover q15 _ q353))
         have q356 := Tropic.Lin.ofGood _ _ _ q41 _ _ _ q352 (Classical.byContradiction q355)
         have q357 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 53 45)) q351 (Tropic.Pack.spot (Nat.pow 53 44)) q356
         have q359 := fun (q345 : ¬Tropic.Good q15 true false q41) => Tropic.Lin.finish q15 q43 true q41 false (Tropic.Pack.spot (Nat.pow 53 46)) (Tropic.spot_intro q15 q43 46 q41 53 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 44)) (Tropic.Pack.spot (Nat.pow 53 45))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 46))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 45))
           (Tropic.Pack.spot (Nat.pow 53 44)))) (Tropic.Lin.plus _ _ _ _ _ q346 _ q357) 0 (@Tropic.checked q15 q43 _ 53 rfl rfl) q345
         have q360 := Iff.mpr (Tropic.Step.inv_good q15 q41 q344 rfl true false) (Classical.byContradiction q359)
         have q361 := Tropic.Step.prod_sign q15 q29 q344 (Slot.mu s / Slot.b s) (Tropic.Op.divRow q15 q29 q41) false false q343 q360
         have q362 := fun (q339 : Tropic.Promo q15 false q40 (Slot.mu s / Slot.b s)) => Tropic.Step.promo_sign _ _ _ _ q339 q361
         have q363 := Tropic.Lin.plus _ _ _ _ _ q337 (Tropic.Pack.spot (Nat.pow 53 43)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q338 q362)
         have q364 := Tropic.spot_intro q15 q43 42 (Tropic.Op.sub q15 (Slot.mu s / Slot.b s) (Slot.nu s)) 53 rfl rfl
         have q365 := Tropic.Op.leSub q15 (Slot.mu s / Slot.b s) (Slot.nu s)
         have q366 := @Iff.mp _ (Tropic.Good q15 true true (Tropic.Op.sub q15 (Slot.mu s / Slot.b s) (Slot.nu s))) q365 (And.left (Slot.nu_bounds s))
         have q400 := fun (q1 : ¬AlmostEq q5 q7 q12) => have q54 := (fun (q53 : ¬Tropic.Cmp q15 q5 q16 q22) => q1 (@Iff.mpr _ _ (@Iff.refl _) q53) :); have q60 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q54) q59 :);
           have q62 := (fun (q20 : ¬Tropic.Cmp q15 q21 q22 q19) => have q50 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q15 q43 5 q19 53 rfl rfl) q20 :); have q51 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
           (Tropic.Pack.spot (Nat.pow 53 9))) q49 (Tropic.Pack.spot (Nat.pow 53 5)) q50 :); have q52 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q22 _ q48) _ q51 :); (Tropic.Lin.finish q15 q43 false q22 true (Tropic.Pack.spot
           (Nat.pow 53 4)) (@Tropic.spot_intro q15 _ 4 q22 53 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 6)) (Tropic.Pack.spot (Nat.pow 53 3)))
           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 2)) (Tropic.Pack.spot (Nat.pow 53 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 6)))))
           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 4)) (Tropic.Pack.spot (Nat.pow 53 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 8))))) (Tropic.Pack.plus
           (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 1)) (Tropic.Pack.spot (Nat.pow 53 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 9))))) (Tropic.Pack.swap (Tropic.Pack.plus
           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 5)) (Tropic.Pack.spot (Nat.pow 53 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 1)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 9)))
           (Tropic.Pack.spot (Nat.pow 53 5)))) q52 0 (@Tropic.checked q15 q43 _ 53 rfl rfl) q60 :) :); have q63 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q62) q60 :); have q65 := (fun (q17 : ¬Tropic.Cmp q15 q5 q16 q19) =>
           have q64 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q15 _ 5 q19 53 rfl rfl) _ _ (@Tropic.spot_intro q15 _ 0 q16 53 rfl rfl) q17 q63 _ (@Tropic.Mag.plus q15 q43 q5 _ (@Tropic.Mag.weak q15 q43 q5 q5 q16 _
           (@Tropic.spot_intro q15 q43 0 q16 53 rfl rfl) q22 _ (@Tropic.spot_intro q15 q43 4 q22 53 rfl rfl) (Classical.byContradiction q54) q59 (@Tropic.Mag.rootMark q15 q5)) _ (@Tropic.Mag.weak q15 q43 q5 q21 q22 _
           (@Tropic.spot_intro q15 q43 4 q22 53 rfl rfl) q19 _ (Tropic.spot_intro q15 q43 5 q19 53 rfl rfl) (Classical.byContradiction q62) q60 (@Tropic.Mag.twoMark q15 q5))) (@Tropic.checked q15 q43 _ 53 rfl rfl) :);
           (Tropic.Mag.finish _ _ q64 :) :); have q67 := (fun (q13 : Tropic.Cmp q15 q5 q9 q16) => @Iff.mp _ (¬Tropic.Cmp q15 q5 q16 q19) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx q4 q9) q13) (Classical.byContradiction q65) :);
           have q294 := (fun (q282 : Tropic.Cmp q15 q21 q9 q18) => have q284 := (Tropic.Step.cmp_link _ _ _ _ q282 (Tropic.Step.cmp_z _ _ _ _ q67) :); have q289 := (fun (q283 : ¬Tropic.Cmp q15 q21 q18 q23) =>
           have q285 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q15 q43 2 q23 53 rfl rfl) q283 :); have q286 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q18 _ q69) (Tropic.Pack.spot
           (Nat.pow 53 2)) q285 :); (Tropic.Lin.finish q15 q43 false q18 true (Tropic.Pack.spot (Nat.pow 53 3)) (Tropic.spot_intro q15 q43 3 q18 53 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 6)) (Tropic.Pack.spot (Nat.pow 53 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 7))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 2))
           (Tropic.Pack.spot (Nat.pow 53 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 6)))))) (Tropic.Pack.spot (Nat.pow 53 2))) q286 0 q287 q284 :) :); have q290 := (Tropic.Step.cmp_link _ _ _ _
           (Classical.byContradiction q289) q284 :); have q291 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q15 q43 2 q23 53 rfl rfl) _ _ (Tropic.spot_intro q15 q43 0 q16 53 rfl rfl) (@Scale.R.mod q4 (q11 - q8)) q290
           (Tropic.Mag.rootMark q15 q5) :); have q292 := (Tropic.Mag.plus _ _ _ _ q291 _ (@Tropic.Mag.plus q15 q43 q5 _ (@Tropic.Mag.weak q15 q43 q5 q21 q18 _ (Tropic.spot_intro q15 q43 3 q18 53 rfl rfl) q23 _
           (Tropic.spot_intro q15 q43 2 q23 53 rfl rfl) (Classical.byContradiction q289) q284 (@Tropic.Mag.twoMark q15 q5)) _ (@Tropic.Mag.weak q15 q43 q5 q21 q9 _ (Tropic.spot_intro q15 q43 1 q9 53 rfl rfl) q18 _
           (Tropic.spot_intro q15 q43 3 q18 53 rfl rfl) q282 (Tropic.Step.cmp_z _ _ _ _ q67) (@Tropic.Mag.twoMark q15 q5))) :); have q293 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q15 q43 0 q16 53 rfl rfl) _ _
           (Tropic.spot_intro q15 q43 1 q9 53 rfl rfl) q67 q59 _ q292 (@Tropic.checked q15 q43 _ 53 rfl rfl) :); (Tropic.Mag.finish _ _ q293 :) :); have q295 := (Tropic.Lin.ofSmall _ _ false _ false _ _
           (Tropic.spot_intro q15 q43 3 q18 53 rfl rfl) q294 :); have q299 := (fun (q278 : ¬Tropic.Cmp q15 q21 q9 q22) => have q296 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q15 q43 4 q22 53 rfl rfl) q278 :);
           have q297 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 53 3)) q295 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 4))) q296 :); (Tropic.Lin.finish q15 q43 false q9 false (Tropic.Pack.spot (Nat.pow 53 1))
           (Tropic.spot_intro q15 q43 1 q9 53 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 6)) (Tropic.Pack.spot
           (Nat.pow 53 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 7))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 2)) (Tropic.Pack.spot (Nat.pow 53 7))) (Tropic.Pack.swap
           (Tropic.Pack.spot (Nat.pow 53 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 4)) (Tropic.Pack.spot (Nat.pow 53 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 8))))
           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 1)) (Tropic.Pack.spot (Nat.pow 53 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 9)))))) (Tropic.Pack.spot (Nat.pow 53 9))) (Tropic.Pack.plus
           (Tropic.Pack.spot (Nat.pow 53 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 4))))) (Tropic.Lin.plus _ _ _ _ _ q281 _ q297) 0 (@Tropic.checked q15 q43 _ 53 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q67) :) :);
           have q300 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q15 q43 1 q9 53 rfl rfl) _ _ (Tropic.spot_intro q15 q43 4 q22 53 rfl rfl) (Classical.byContradiction q299) (Tropic.Step.cmp_z _ _ _ _ q67)
           (Tropic.Mag.twoMark q15 q77) :); have q301 := (Tropic.Mag.plus _ _ _ _ q258 _ (Tropic.Mag.plus _ _ _ _ q277 _ q300) :); have q385 := (fun (q75 : Tropic.Cmp q15 q21 q22 q7) => have q152 := (Tropic.Mag.plus _ _ _ _
           (@Tropic.Mag.ofUnit q15 q43 q77 _ (@Tropic.Mag.ofMul q15 q43 _ _ (@Tropic.spot_intro q15 q43 17 _ 53 rfl rfl) _ _ (@Tropic.spot_intro q15 q43 16 _ 53 rfl rfl) q7 _ (Tropic.spot_intro q15 q43 8 q7 53 rfl rfl) rfl
           (@Tropic.Step.cmp_link q15 q21 q22 q7 q75 q60))) _ q151 :); have q158 := (Tropic.Mag.plus _ _ _ _ q152 _ (Tropic.Mag.plus _ _ _ _ q153 _ q157) :); have q302 := (Tropic.Mag.weak _ _ _ _ _ _
           (Tropic.spot_intro q15 q43 4 q22 53 rfl rfl) _ _ (Tropic.spot_intro q15 q43 8 q7 53 rfl rfl) q75 q60 (Tropic.Mag.twoMark q15 q77) :); have q307 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q15 q43 q77 _
           (@Tropic.Mag.ofMul q15 q43 _ _ q303 _ _ (@Tropic.spot_intro q15 q43 16 _ 53 rfl rfl) q7 _ (Tropic.spot_intro q15 q43 8 q7 53 rfl rfl) rfl (@Tropic.Step.cmp_link q15 q21 q22 q7 q75 q60))) _ (Tropic.Mag.ofUnit _ _ q77 _ q145) :);
           have q308 := (Tropic.Mag.plus _ _ _ _ q307 _ (@Tropic.Mag.plus q15 q43 q77 _ (Tropic.Mag.ofUnit _ _ q77 _ q150) _ (@Tropic.Mag.plus q15 q43 q77 _ q153 _ (Tropic.Mag.times _ _ _ _ q155 2))) :); have q311 := (fun
           (q309 : Tropic.Good q15 false false (Slot.nu s)) => Tropic.Step.cmp_link _ _ _ _ q75 q60 (@Tropic.Step.prod_left q15 _ _ q7 rfl q309) :); have q329 := (fun (q306 : Tropic.Cmp q15 q21 (Slot.nu s) q31) =>
           have q312 := (Tropic.Mag.weak _ _ _ _ _ _ q303 _ _ (Tropic.spot_intro q15 q43 22 q31 53 rfl rfl) q306 q311 (Tropic.Mag.twoMark q15 q77) :); have q313 := (Tropic.Mag.plus _ _ _ _ q300 _ (Tropic.Mag.plus _ _ _ _ q302 _ q312) :);
           have q314 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q15 q43 q77 _ q225 _ (@Tropic.Mag.plus q15 q43 q77 _ q258 _ q277)) _ q313 :); have q315 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q15 q43 q77 _
           (@Tropic.Mag.plus q15 q43 q77 _ q156 _ q160) _ (@Tropic.Mag.plus q15 q43 q77 _ q161 _ (@Tropic.Mag.plus q15 q43 q77 _ q172 _ q216))) _ q314 :); have q316 := (Tropic.Mag.plus _ _ _ _
           (Tropic.Mag.plus _ _ _ _ q139 _ q308) _ q315 :); have q317 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q15 q43 0 q16 53 rfl rfl) _ _ (Tropic.spot_intro q15 q43 1 q9 53 rfl rfl) q67 q59 _ q316
           (@Tropic.checked q15 q43 _ 53 rfl rfl) :); have q325 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q317 q319) q324 :); have q326 := (Tropic.Mag.joinOut _ _ _ _ q325 (@Tropic.Mag.forceOut q15 q43 q77 _ q16 _
           (Tropic.spot_intro q15 q43 0 q16 53 rfl rfl) q5 _ (Tropic.spot_intro q15 q43 11 q5 53 rfl rfl) q83 q59 _ (@Tropic.Mag.plus q15 q43 q77 _ (Tropic.Mag.ofUnit _ _ q77 _ q76) _ (@Tropic.Mag.plus q15 q43 q77 _ q81 _ q84))
           (@Tropic.checked q15 q43 _ 53 rfl rfl)) :); have q327 := (Tropic.Mag.joinOut _ _ _ _ q326 (@Tropic.Mag.forceOut q15 q43 q77 q33 q16 _ (Tropic.spot_intro q15 q43 0 q16 53 rfl rfl) q34 _
           (Tropic.spot_intro q15 q43 26 q34 53 rfl rfl) q195 q59 _ (@Tropic.Mag.plus q15 q43 q77 _ q155 _ (@Tropic.Mag.plus q15 q43 q77 _ q258 _ q277)) (@Tropic.checked q15 q43 _ 53 rfl rfl)) :);
           have q328 := (Tropic.Mag.joinOut _ _ _ _ q327 (@Tropic.Mag.forceOut q15 q43 q77 q56 q16 _ (Tropic.spot_intro q15 q43 0 q16 53 rfl rfl) q33 _ (Tropic.spot_intro q15 q43 25 q33 53 rfl rfl) q159 q59 _ (@Tropic.Mag.plus q15 q43 q77 _
           (Tropic.Mag.ofUnit _ _ q77 _ q76) _ (@Tropic.Mag.plus q15 q43 q77 _ q156 _ q160)) (@Tropic.checked q15 q43 _ 53 rfl rfl)) :); (Tropic.Mag.finish _ _ q328 :) :); have q330 := (Tropic.Lin.ofSmall _ _ false _ false _ _
           (Tropic.spot_intro q15 q43 22 q31 53 rfl rfl) q329 :); have q334 := (fun (q304 : ¬Tropic.Cmp q15 q21 (Slot.nu s) q40) => have q331 := (Tropic.Lin.ofSmall _ _ false _ false _ _
           (Tropic.spot_intro q15 q43 41 q40 53 rfl rfl) q304 :); have q332 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 53 22)) q330 (Tropic.Pack.spot (Nat.pow 53 41)) q331 :); (Tropic.Lin.finish q15 q43 false (Slot.nu s) false
           (Tropic.Pack.spot (Nat.pow 53 17)) q303 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 41)) (Tropic.Pack.spot (Nat.pow 53 22))) (Tropic.Pack.swap (Tropic.Pack.spot
           (Nat.pow 53 17))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 22)) (Tropic.Pack.spot (Nat.pow 53 41)))) (Tropic.Lin.plus _ _ _ _ _ q305 _ q332) 0 (@Tropic.checked q15 q43 _ 53 rfl rfl) q311 :) :);
           have q335 := (Tropic.Mag.weak _ _ _ _ _ _ q303 _ _ (Tropic.spot_intro q15 q43 41 q40 53 rfl rfl) (Classical.byContradiction q334) q311 (Tropic.Mag.twoMark q15 q77) :); have q372 := (fun (q369 : Tropic.Good q15 true false q40) =>
           have q370 := (Tropic.Step.sign_zero _ _ q369 (@Iff.mp _ _ (@Tropic.Op.leSub q15 _ q31) (@And.right _ _ (Slot.nu_bounds s))) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q334) q311 q370 :) :); have q374 := (fun
           (q336 : ¬Tropic.Cmp q15 q21 q40 q31) => have q367 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q15 q43 22 q31 53 rfl rfl) q336 :); have q368 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
           (Nat.pow 53 42))) (Tropic.Lin.ofGood _ _ _ q40 _ _ _ q364 q366) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 22))) q367 :); (Tropic.Lin.finish q15 q43 true q40 false (Tropic.Pack.spot (Nat.pow 53 41))
           (Tropic.spot_intro q15 q43 41 q40 53 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 42)) (Tropic.Pack.spot (Nat.pow 53 17))) (Tropic.Pack.swap
           (Tropic.Pack.spot (Nat.pow 53 43)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 41)) (Tropic.Pack.spot (Nat.pow 53 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 17))))) (Tropic.Pack.spot
           (Nat.pow 53 43))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 42))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 22))))) (Tropic.Lin.plus _ _ _ _ _ q363 _ q368) 0
           (@Tropic.checked q15 q43 _ 53 rfl rfl) q372 :) :); have q375 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q334) q311 :); have q376 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q15 q43 41 q40 53 rfl rfl) _ _
           (Tropic.spot_intro q15 q43 22 q31 53 rfl rfl) (Classical.byContradiction q374) q375 (Tropic.Mag.twoMark q15 q77) :); have q377 := (Tropic.Mag.plus _ _ _ _ q302 _ (Tropic.Mag.plus _ _ _ _ q335 _ q376) :);
           have q378 := (Tropic.Mag.plus _ _ _ _ q227 _ (Tropic.Mag.plus _ _ _ _ q301 _ q377) :); have q379 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q139 _ q158) _ q378 :); have q380 := (Tropic.Mag.forceOut _ _ _ _ _ _
           (Tropic.spot_intro q15 q43 0 q16 53 rfl rfl) _ _ (Tropic.spot_intro q15 q43 1 q9 53 rfl rfl) q67 q59 _ q379 (@Tropic.checked q15 q43 _ 53 rfl rfl) :); have q381 := (Tropic.Mag.joinOut _ _ _ _
           (Tropic.Mag.joinOut _ _ _ _ q380 q319) q324 :); have q382 := (Tropic.Mag.joinOut _ _ _ _ q381 (@Tropic.Mag.forceOut q15 q43 q77 _ q16 _ (Tropic.spot_intro q15 q43 0 q16 53 rfl rfl) q5 _
           (Tropic.spot_intro q15 q43 11 q5 53 rfl rfl) q83 q59 _ (@Tropic.Mag.plus q15 q43 q77 _ (Tropic.Mag.ofUnit _ _ q77 _ q76) _ (@Tropic.Mag.plus q15 q43 q77 _ q81 _ q84)) (@Tropic.checked q15 q43 _ 53 rfl rfl)) :);
           have q383 := (Tropic.Mag.joinOut _ _ _ _ q382 (@Tropic.Mag.forceOut q15 q43 q77 q33 q16 _ (Tropic.spot_intro q15 q43 0 q16 53 rfl rfl) q34 _ (Tropic.spot_intro q15 q43 26 q34 53 rfl rfl) q195 q59 _
           (@Tropic.Mag.plus q15 q43 q77 _ q155 _ (@Tropic.Mag.plus q15 q43 q77 _ q258 _ q277)) (@Tropic.checked q15 q43 _ 53 rfl rfl)) :); have q384 := (Tropic.Mag.joinOut _ _ _ _ q383 (@Tropic.Mag.forceOut q15 q43 q77 q56 q16 _
           (Tropic.spot_intro q15 q43 0 q16 53 rfl rfl) q33 _ (Tropic.spot_intro q15 q43 25 q33 53 rfl rfl) q159 q59 _ (@Tropic.Mag.plus q15 q43 q77 _ (Tropic.Mag.ofUnit _ _ q77 _ q76) _ (@Tropic.Mag.plus q15 q43 q77 _ q156 _ q160))
           (@Tropic.checked q15 q43 _ 53 rfl rfl)) :); (Tropic.Mag.finish _ _ q384 :) :); have q386 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q15 q43 8 q7 53 rfl rfl) q385 :); have q391 := (fun
           (q72 : ¬Tropic.Cmp q15 q21 q22 q18) => have q387 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q15 q43 3 q18 53 rfl rfl) q72 :); have q388 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
           (Nat.pow 53 8))) q386 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 3))) q387 :); have q389 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q22 _ q74) _ q388 :); (Tropic.Lin.finish q15 q43 false q22 true
           (Tropic.Pack.spot (Nat.pow 53 4)) (Tropic.spot_intro q15 q43 4 q22 53 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 6)) (Tropic.Pack.spot (Nat.pow 53 3)))
           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 2)) (Tropic.Pack.spot (Nat.pow 53 7))) (Tropic.Pack.swap (Tropic.Pack.spot
           (Nat.pow 53 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 4)) (Tropic.Pack.spot (Nat.pow 53 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 8))))))) (Tropic.Pack.plus
           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 3))))) q389 0 (@Tropic.checked q15 q43 _ 53 rfl rfl) q60 :) :); have q392 := (Tropic.Step.cmp_link _ _ _ _
           (Classical.byContradiction q391) q60 :); have q394 := (fun (q68 : ¬Tropic.Cmp q15 q21 q18 q23) => have q70 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q15 q43 2 q23 53 rfl rfl) q68 :);
           have q71 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q18 _ q69) (Tropic.Pack.spot (Nat.pow 53 2)) q70 :); (Tropic.Lin.finish q15 q43 false q18 true (Tropic.Pack.spot (Nat.pow 53 3))
           (Tropic.spot_intro q15 q43 3 q18 53 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 6)) (Tropic.Pack.spot (Nat.pow 53 3))) (Tropic.Pack.swap
           (Tropic.Pack.spot (Nat.pow 53 7))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 2)) (Tropic.Pack.spot (Nat.pow 53 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 6))))))
           (Tropic.Pack.spot (Nat.pow 53 2))) q71 0 (@Tropic.checked q15 q43 _ 53 rfl rfl) q392 :) :); have q395 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q394) q392 :); have q396 := (Tropic.Mag.weak _ _ _ _ _ _
           (Tropic.spot_intro q15 q43 2 q23 53 rfl rfl) _ _ (Tropic.spot_intro q15 q43 0 q16 53 rfl rfl) (@Scale.R.mod q4 (q11 - q8)) q395 (Tropic.Mag.rootMark q15 q5) :); have q397 := (Tropic.Mag.weak _ _ _ _ _ _
           (Tropic.spot_intro q15 q43 3 q18 53 rfl rfl) _ _ (Tropic.spot_intro q15 q43 2 q23 53 rfl rfl) (Classical.byContradiction q394) q392 (Tropic.Mag.twoMark q15 q5) :); have q398 := (Tropic.Mag.plus _ _ _ _
           (Tropic.Mag.plus _ _ _ _ q396 _ q397) _ (@Tropic.Mag.plus q15 q43 q5 _ (@Tropic.Mag.weak q15 q43 q5 q21 q22 _ (Tropic.spot_intro q15 q43 4 q22 53 rfl rfl) q18 _ (Tropic.spot_intro q15 q43 3 q18 53 rfl rfl)
           (Classical.byContradiction q391) q60 (Tropic.Mag.twoMark q15 q5)) _ (@Tropic.Mag.weak q15 q43 q5 q21 q9 _ (Tropic.spot_intro q15 q43 1 q9 53 rfl rfl) q22 _ (Tropic.spot_intro q15 q43 4 q22 53 rfl rfl)
           (Classical.byContradiction q299) (Tropic.Step.cmp_z _ _ _ _ q67) (Tropic.Mag.twoMark q15 q5))) :); have q399 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 53 rfl rfl) _ _
           (@Tropic.spot_intro _ _ 1 q9 53 rfl rfl) q67 q59 _ q398 (@Tropic.checked q15 q43 _ 53 rfl rfl) :); (Tropic.Mag.finish _ _ q399 :)
         exact Classical.byContradiction q400)
      exact (Scale.sumOn_approx z.primes (by (set_option backward.isDefEq.respectTransparency false in
                                              let q7 := z.toParams
                                              let q8 : (Hy ℤ) := hnatCast (booking q7)
                                              have q11 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℝ)))
                                              let q14 : (Hy ℝ) := hintCast q8
                                              let q15 : (Hy ℝ) := hnatCast q7.n
                                              exact fun (q1 : Probe) => have q38 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El hPrimes) (q5 : Plot q4) => have q10 := (fun
                                                (q6 : NSA.Obj.El q2.obj) => @instMulHy._proof_1 ℝ Real.instMul (Slot.nu s) (fare q7 (q4 q6) q8) :); have q12 := (@legal_auto _ _ _ q11 (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ)
                                                (fixed ℝ) Transfer.Prog.empty (Slot.nu s)) q2 :); have q17 := (fun (q13 : NSA.Obj.El q2.obj) => @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (q14 * HPrime.log (q4 q13)) q15 :);
                                                have q18 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q2 :); have q21 := (fun (q19 : NSA.Obj.El q2.obj) => @instMulHy._proof_1 ℝ Real.instMul q14
                                                (HPrime.log (q4 q19)) :); have q22 := (@legal_auto _ _ _ q11 (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty q14) q2 :); have q24 := (fun (q23 : NSA.Obj.El q2.obj) =>
                                                hlog._proof_1 (HPrime.num (q4 q23)) :); have q27 := (fun (q25 : NSA.Obj.El q2.obj) => @hnatCast._proof_1 ℝ Real.instNatCast (HPrime.nat (q4 q25)) :); have q29 := (fun
                                                (q28 : NSA.Obj.El q2.obj) => HPrime.nat._proof_1 (q4 q28) :); have q30 := (Transfer.Prog.plot_push _ (fun ρ => Nat.Primes) q18 q5 :); have q31 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℕ) _ _
                                                (fun i => HPrime.nat (q4 i)) q18 (@Transfer.Prog.plot_read _ _ _ _ _ _ q29 q30) :); have q32 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => HPrime.num (q4 i)) q18
                                                (@Transfer.Prog.plot_read _ _ _ _ _ _ q27 q31) :); have q33 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => HPrime.log (q4 i)) q22
                                                (@Transfer.Prog.plot_read _ _ _ _ _ _ q24 q32) :); have q34 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q18 (@Transfer.Prog.plot_read _ _ _ _ _ _ q21 q33) :); have q35 := (@legal_auto _ _ _
                                                (NSA.instAllLegalEl (fixed ℝ)) q15 q2 :); have q36 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q17 (Transfer.Prog.plot_push _ (fun ρ => ℝ) q34 q35) :); have q37 := (@Transfer.Prog.plot_push _ _
                                                (fun ρ => ℝ) _ _ (fun i => fare q7 (q4 i) q8) q12 q36 :); (@Transfer.Prog.plot_read _ _ _ _ _ _ q10 q37 :) :);
                                                (@plot_fun q1 (fun i => NSA.Obj.El hPrimes) (fun i x => NSA.Obj.El (fixed ℝ)) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn hPrimes) (fun i x =>
                                                   instLawElInternalSpaceDyn (fixed ℝ)) (fun i i_1 => Slot.nu s * fare q7 i_1 q8) q38 :))) u).symm
    · exact fun I => @plot_fun.{1, 0, 1, 1} I (fun i => NSA.Obj.El.{0} hPrimes) (fun i x => NSA.Obj.El.{0} (fixed.{0} Real)) (internalSpace.{1} Dyn.{0}) (internalSpace.{1} Dyn.{0}) (fun i => instLawElInternalSpaceDyn.{0} hPrimes)
        (fun i x => instLawElInternalSpaceDyn.{0} (fixed.{0} Real)) (fun i p => fare (@toChassis true (@toSheets true (@toPlates true z.toTrial))).toParams p (@hnatCast.{0} Int instNatCastInt (booking (@toChassis true (@toSheets true
        (@toPlates true z.toTrial))).toParams))) fun J r x a => @Transfer.Prog.plot_read.{0, 0} J (@Sigma.{0, 0} (@Sigma.{0, 0} PUnit.{1} fun ρ => Real) fun ρ => Real) (fun ρ => Real) (fun ρ => @HDiv.hDiv.{0, 0, 0} Real Real Real
        (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) ρ.1.2 ρ.2) (fun i => Transfer.Prog.push.{0, 0} (@Sigma.{0, 0} PUnit.{1} fun ρ => Real) (fun ρ => Real) (fixed.{0} Real)
        (Transfer.Prog.push.{0, 0} PUnit.{1} (fun ρ => Real) (fixed.{0} Real) Transfer.Prog.empty (@HMul.hMul.{0, 0, 0} (Hy.{0} Real) (NSA.Obj.El.{0} (fixed.{0} Real)) (Hy.{0} Real) (@instHMul.{0} (Hy.{0} Real)
        (@instMulHy.{0} Real Real.instMul)) (@hintCast.{0} Real Real.instIntCast (@hnatCast.{0} Int instNatCastInt (booking (@toChassis true (@toSheets true (@toPlates true z.toTrial))).toParams))) (HPrime.log (x i))))
        (@hnatCast.{0} Real Real.instNatCast (@toChassis true (@toSheets true (@toPlates true z.toTrial))).n)) (fun i => fixed.{0} Real) (fun i => @instDivHy._proof_1.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)
        (@HMul.hMul.{0, 0, 0} (Hy.{0} Real) (NSA.Obj.El.{0} (fixed.{0} Real)) (Hy.{0} Real) (@instHMul.{0} (Hy.{0} Real) (@instMulHy.{0} Real Real.instMul)) (@hintCast.{0} Real Real.instIntCast (@hnatCast.{0} Int instNatCastInt (booking
        (@toChassis true (@toSheets true (@toPlates true z.toTrial))).toParams))) (HPrime.log (x i))) (@hnatCast.{0} Real Real.instNatCast (@toChassis true (@toSheets true (@toPlates true z.toTrial))).n)) (@Transfer.Prog.plot_push.{0, 0} J
      (@Sigma.{0, 0} PUnit.{1} fun ρ => Real) (fun ρ => Real) (fun i => fixed.{0} Real) (fun i => Transfer.Prog.push.{0, 0} PUnit.{1} (fun ρ => Real) (fixed.{0} Real) Transfer.Prog.empty (@HMul.hMul.{0, 0, 0} (Hy.{0} Real)
      (NSA.Obj.El.{0} (fixed.{0} Real)) (Hy.{0} Real) (@instHMul.{0} (Hy.{0} Real) (@instMulHy.{0} Real Real.instMul)) (@hintCast.{0} Real Real.instIntCast (@hnatCast.{0} Int instNatCastInt (booking (@toChassis true (@toSheets true
      (@toPlates true z.toTrial))).toParams))) (HPrime.log (x i)))) (fun i => @hnatCast.{0} Real Real.instNatCast (@toChassis true (@toSheets true (@toPlates true z.toTrial))).n) (@Transfer.Prog.plot_push.{0, 0} J PUnit.{1} (fun ρ => Real)
      (fun i => fixed.{0} Real) (fun i => Transfer.Prog.empty) (fun i => @HMul.hMul.{0, 0, 0} (Hy.{0} Real) (NSA.Obj.El.{0} (fixed.{0} Real)) (Hy.{0} Real) (@instHMul.{0} (Hy.{0} Real) (@instMulHy.{0} Real Real.instMul))
      (@hintCast.{0} Real Real.instIntCast (@hnatCast.{0} Int instNatCastInt (booking (@toChassis true (@toSheets true
      (@toPlates true z.toTrial))).toParams))) (HPrime.log (x i))) (@legal_auto.{1, 1} (NSA.Obj.El.{0} (fixed.{0} (Option.{0} Unit))) (internalSpace.{1} Dyn.{0}) (instLawElInternalSpaceDyn.{0} (fixed.{0} (Option.{0} Unit))) (NSA.instAllLegalEl.{0} (fixed.{0} (Option.{0} Unit))) Transfer.Prog.empty J) (@Transfer.Prog.plot_read.{0, 0} J (@Sigma.{0, 0} (@Sigma.{0, 0} PUnit.{1} fun ρ => Real) fun ρ => Real) (fun ρ => Real) (fun ρ => @HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) ρ.1.2 ρ.2) (fun i => Transfer.Prog.push.{0, 0} (@Sigma.{0, 0} PUnit.{1} fun ρ => Real) (fun ρ => Real) (fixed.{0} Real) (Transfer.Prog.push.{0, 0} PUnit.{1} (fun ρ => Real) (fixed.{0} Real) Transfer.Prog.empty (@hintCast.{0} Real Real.instIntCast (@hnatCast.{0} Int instNatCastInt (booking (@toChassis true (@toSheets true (@toPlates true z.toTrial))).toParams)))) (HPrime.log (x i))) (fun i => fixed.{0} Real) (fun i => @instMulHy._proof_1.{0} Real Real.instMul (@hintCast.{0} Real Real.instIntCast (@hnatCast.{0} Int instNatCastInt (booking (@toChassis true (@toSheets true (@toPlates true z.toTrial))).toParams))) (HPrime.log (x i))) (@Transfer.Prog.plot_push.{0, 0} J (@Sigma.{0, 0} PUnit.{1} fun ρ => Real) (fun ρ => Real) (fun i => fixed.{0} Real) (fun i => Transfer.Prog.push.{0, 0} PUnit.{1} (fun ρ => Real) (fixed.{0} Real) Transfer.Prog.empty (@hintCast.{0} Real Real.instIntCast (@hnatCast.{0} Int instNatCastInt (booking (@toChassis true (@toSheets true (@toPlates true z.toTrial))).toParams)))) (fun i => HPrime.log (x i)) (@legal_auto.{1, 1} (NSA.Obj.El.{0} (fixed.{0} (Option.{0} (@Sigma.{0, 0} PUnit.{1} fun ρ => Real)))) (internalSpace.{1} Dyn.{0}) (instLawElInternalSpaceDyn.{0} (fixed.{0} (Option.{0} (@Sigma.{0, 0} PUnit.{1} fun ρ => Real)))) (NSA.instAllLegalEl.{0} (fixed.{0} (Option.{0} (@Sigma.{0, 0} PUnit.{1} fun ρ => Real)))) (Transfer.Prog.push.{0, 0} PUnit.{1} (fun ρ => Real) (fixed.{0} Real) Transfer.Prog.empty (@hintCast.{0} Real Real.instIntCast (@hnatCast.{0} Int instNatCastInt (booking (@toChassis true (@toSheets true (@toPlates true z.toTrial))).toParams)))) J) (@Transfer.Prog.plot_read.{0, 0} J (@Sigma.{0, 0} PUnit.{1} fun ρ => Real) (fun ρ => Real) (fun ρ => Real.log ρ.2) (fun i => Transfer.Prog.push.{0, 0} PUnit.{1} (fun ρ => Real) (fixed.{0} Real) Transfer.Prog.empty (HPrime.num (x i))) (fun i => fixed.{0} Real) (fun i => hlog._proof_1 (HPrime.num (x i))) (@Transfer.Prog.plot_push.{0, 0} J PUnit.{1} (fun ρ => Real) (fun i => fixed.{0} Real) (fun i => Transfer.Prog.empty) (fun i => HPrime.num (x i)) (@legal_auto.{1, 1} (NSA.Obj.El.{0} (fixed.{0} (Option.{0} Unit))) (internalSpace.{1} Dyn.{0}) (instLawElInternalSpaceDyn.{0} (fixed.{0} (Option.{0} Unit))) (NSA.instAllLegalEl.{0} (fixed.{0} (Option.{0} Unit))) Transfer.Prog.empty J) (@Transfer.Prog.plot_read.{0, 0} J (@Sigma.{0, 0} PUnit.{1} fun ρ => Nat) (fun ρ => Real) (fun ρ => @Nat.cast.{0} Real Real.instNatCast ρ.2) (fun i => Transfer.Prog.push.{0, 0} PUnit.{1} (fun ρ => Nat)
      (fixed.{0} Nat) Transfer.Prog.empty (HPrime.nat
        (x i))) (fun i => fixed.{0} Real) (fun i => @hnatCast._proof_1.{0} Real Real.instNatCast (HPrime.nat (x i))) (@Transfer.Prog.plot_push.{0, 0} J PUnit.{1} (fun ρ => Nat) (fun i => fixed.{0} Nat) (fun i => Transfer.Prog.empty) (fun i => HPrime.nat (x i)) (@legal_auto.{1, 1} (NSA.Obj.El.{0} (fixed.{0} (Option.{0} Unit))) (internalSpace.{1} Dyn.{0}) (instLawElInternalSpaceDyn.{0} (fixed.{0} (Option.{0} Unit))) (NSA.instAllLegalEl.{0} (fixed.{0} (Option.{0} Unit))) Transfer.Prog.empty J) (@Transfer.Prog.plot_read.{0, 0} J (@Sigma.{0, 0} PUnit.{1} fun ρ => Nat.Primes) (fun ρ => Nat) (fun ρ => @Subtype.val.{1} Nat (fun p => Nat.Prime p) ρ.2) (fun i => Transfer.Prog.push.{0, 0} PUnit.{1} (fun ρ => Nat.Primes) hPrimes Transfer.Prog.empty (x i)) (fun i => fixed.{0} Nat) (fun i => HPrime.nat._proof_1 (x i)) (@Transfer.Prog.plot_push.{0, 0} J PUnit.{1} (fun ρ => Nat.Primes) (fun i => hPrimes) (fun i => Transfer.Prog.empty) x (@legal_auto.{1, 1} (NSA.Obj.El.{0} (fixed.{0} (Option.{0} Unit))) (internalSpace.{1} Dyn.{0}) (instLawElInternalSpaceDyn.{0} (fixed.{0} (Option.{0} Unit))) (NSA.instAllLegalEl.{0} (fixed.{0} (Option.{0} Unit))) Transfer.Prog.empty J) ‹@Plot.{1, 1} J (fun i => NSA.Obj.El.{0} hPrimes) (internalSpace.{1} Dyn.{0}) (fun i => instLawElInternalSpaceDyn.{0} hPrimes) x›))))))))) (@legal_auto.{1, 1} (NSA.Obj.El.{0} (fixed.{0} Real)) (internalSpace.{1} Dyn.{0}) (instLawElInternalSpaceDyn.{0} (fixed.{0} Real)) (NSA.instAllLegalEl.{0} (fixed.{0} Real)) (@hnatCast.{0} Real Real.instNatCast (@toChassis true (@toSheets true (@toPlates true z.toTrial))).n) J))
  exacts [fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (legal_cost z.toPlates J) (legal_auto s J)) ‹Plot x›) (Plot.app (Plot.app (Swatch.legal_atP J) (legal_auto (advance z M) J)) ‹Plot x›), fun I => plot_fun fun J r x a =>
    Plot.app (Plot.app (Plot.app (legal_cost z.toPlates J) (legal_auto s J)) ‹Plot x›) (Plot.app (Plot.app (Swatch.legal_atP J) (legal_auto M J)) ‹Plot x›)]

variable {z}

namespace Ticket

variable {i : ℕˢ} (a : z.Ticket s x i) (b : z.Ticket s y i)

set_option maxHeartbeats 4000000 in
/-- Volume at the common loosened target. -/
private theorem advance_vol :
    (b.deck (z.advance (z.untwist i .canon))).vol =ₐ[z.r.v]
      b.rent + y*s.nu + z.credit*s.nu := by
  have hm := z.worn_canon.untwist b.seat
  have e := b.shift (z.worn_advance hm) hm
  rw [← base,← b.rent_add] at e
  rw [mul_comm z.credit]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := z.toParams
   let q3 := q2.toSettings
   let q4 := Scale.v q3.r
   let q5 := q3.G
   let q6 := untwist z i Swatch.canon
   let q7 := Scale.R.val (Bundle.vol (deck b (advance z q6)))
   let q8 := y * Slot.nu s
   let q9 := credit q2
   let q10 := Scale.R.val (rent b) + q8 + Slot.nu s * q9
   have q12 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q13 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q12 }
   let q14 := Scale.v q5
   let q15 := Tropic.Step.one q13
   let q17 := Scale.res q5 q8
   let q18 := q8 - Scale.R.val q17
   let q20 := Tropic.Step.two q13
   let q21 := q7 - q10
   let q22 := Scale.v q3.u
   let q23 := HB.ell (Slot.I s)
   let q24 := Slot.t s * Slot.ell s
   let q25 := (Slot.a s)⁻¹
   let q26 := Slot.mu s / Slot.a s
   let q27 := slotCap q2
   let q28 := Tropic.Op.sub q13 (Slot.nu s) q26
   let q29 := Scale.v q3.h
   let q30 := floorWide q2
   let q31 := Scale.v (Params.d q2)
   let q32 := index z s (advance z q6)
   have q33 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q34 := HB.b (Slot.I s)
   let q35 := HB.a (Slot.I s)
   let q36 : (Tropic.Basis q13) := { base := 35, env := Tropic.fork q13 26 (Tropic.fork q13 12 (Tropic.fork q13 5 (Tropic.fork q13 2 (Tropic.fork q13 0 (fun h => q15) (Tropic.fork q13 1 (fun h => q8) fun h => y)) (Tropic.fork q13 3
                                       (fun h => Slot.nu s) (Tropic.fork q13 4 (fun h => Tropic.Step.cost q13 q22) fun h => q22))) (Tropic.fork q13 8 (Tropic.fork q13 6 (fun h => Slot.t s) (Tropic.fork q13 7 (fun h => q23) fun h => q24))
                                       (Tropic.fork q13 10 (Tropic.fork q13 9 (fun h => q25) fun h => q26) (Tropic.fork q13 11 (fun h => Tropic.Step.cost q13 q27) fun h => q27)))) (Tropic.fork q13 19 (Tropic.fork q13 15 (Tropic.fork q13 13
                                       (fun h => q28) (Tropic.fork q13 14 (fun h => q3.bar) fun h => q29)) (Tropic.fork q13 17 (Tropic.fork q13 16 (fun h => Tropic.Step.cost q13 q29) fun h => q14) (Tropic.fork q13 18 (fun h =>
                                       Tropic.Step.cost q13 q14) fun h => q30))) (Tropic.fork q13 22 (Tropic.fork q13 20 (fun h => Tropic.Step.cost q13 q30) (Tropic.fork q13 21 (fun h => q31) fun h => Tropic.Step.cost q13 q31))
                                       (Tropic.fork q13 24 (Tropic.fork q13 23 (fun h => q18) fun h => q21) (Tropic.fork q13 25 (fun h => Scale.R.val (rent b)) fun h => Scale.R.val (rent b) + q8))))) (Tropic.fork q13 39 (Tropic.fork q13 32
     (Tropic.fork q13 29 (Tropic.fork q13 27 (fun h => Slot.nu s * q9) (Tropic.fork q13 28 (fun h => q10) fun h => q7)) (Tropic.fork q13 30 (fun h => Scale.R.val q32 - Scale.R.val (index z s q6)) (Tropic.fork q13 31 (fun h => Scale.R.val
     (index z s q6)) fun h => Scale.R.val q32))) (Tropic.fork q13 35 (Tropic.fork q13 33 (fun h => Scale.R.val (q32 - index z s q6) - Slot.nu s * q9) (Tropic.fork q13 34 (fun h => q7 - Scale.R.val q32) fun h => Scale.R.val q17))
     (Tropic.fork q13 37 (Tropic.fork q13 36 (fun h => Scale.R.val (rent b) + Scale.R.val q17) fun h => Scale.R.val (rent b + q17) - Scale.R.val (index z s q6)) (Tropic.fork q13 38 (fun h => q7 - Scale.R.val q32 - (Scale.R.val
     (rent b + q17) - Scale.R.val (index z s q6))) fun h => Tropic.Op.sub q13 q30 y)))) (Tropic.fork q13 46 (Tropic.fork q13 42 (Tropic.fork q13 40 (fun h => Tropic.Op.sub q13 q30 q15) (Tropic.fork q13 41 (fun h =>
     Tropic.Op.sub q13 q15 q23) fun h => Scale.v (Scale.of 2 Scale.instBot._proof_1))) (Tropic.fork q13 44 (Tropic.fork q13 43 (fun h => 2) fun h => Tropic.Op.sub q13 (Scale.v ⊥) 2) (Tropic.fork q13 45 (fun h => Scale.v ⊥) fun h =>
     Tropic.Op.sub q13 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))))) (Tropic.fork q13 49 (Tropic.fork q13 47 (fun h => Tropic.Op.sub q13 (Slot.t s) q27) (Tropic.fork q13 48 (fun h => Tropic.Op.sub q13 q25 q27) fun h =>
     Tropic.Op.sub q13 (Slot.mu s / Slot.b s) (Slot.nu s))) (Tropic.fork q13 51 (Tropic.fork q13 50 (fun h => Slot.mu s / Slot.b s) fun h => Tropic.Op.sub q13 q34 q35) (Tropic.fork q13 52 (fun h => q35) fun h => q34))))) }
   have q37 := Tropic.spot_intro q13 q36 25 (Scale.R.val (rent b)) 35 rfl rfl
   have q38 := Tropic.spot_intro q13 q36 26 (Scale.R.val (rent b) + q8) 35 rfl rfl
   have q39 := Tropic.Lin.radd _ _ _ _ q37 _ _ (Tropic.spot_intro q13 q36 1 q8 35 rfl rfl) _ _ q38 (@Eq.refl (Hy ℝ) (Scale.R.val (rent b) + q8))
   have q40 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q13 q36 _ _ q38 _ _ (@Tropic.spot_intro q13 q36 27 _ 35 rfl rfl) q10 _ (@Tropic.spot_intro q13 q36 28 q10 35 rfl rfl) rfl)
   have q41 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q39) _ q40
   have q42 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q13 q36 _ (@Tropic.Lin.radd q13 q36 q21 _ (@Tropic.spot_intro q13 q36 24 q21 35 rfl rfl) q10 _ (@Tropic.spot_intro q13 q36 28 q10 35 rfl rfl) q7 _
     (@Tropic.spot_intro q13 q36 29 q7 35 rfl rfl) (@Tropic.Op.subRow q13 q7 q10))) _ (@Tropic.Lin.rzPlus q13 q36 _ (@Tropic.Lin.radd q13 q36 _ _ (@Tropic.spot_intro q13 q36 30 _ 35 rfl rfl) _ _
     (@Tropic.spot_intro q13 q36 31 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q13 q36 32 _ 35 rfl rfl) (@Tropic.Op.subRow q13 _ _)) _ (@Tropic.Lin.radd q13 q36 _ _ (@Tropic.spot_intro q13 q36 33 _ 35 rfl rfl) _ _
     (@Tropic.spot_intro q13 q36 27 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q13 q36 30 _ 35 rfl rfl) (@Tropic.Op.subRow q13 _ _)))
   have q43 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q13 q36 _ _ (@Tropic.spot_intro q13 q36 38 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q13 q36 37 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q13 q36 34 _ 35 rfl rfl)
     (@Tropic.Op.subRow q13 _ _)) _ (@Tropic.Lin.rzNeg q13 q36 _ (@Tropic.Lin.radd q13 q36 q18 _ (@Tropic.spot_intro q13 q36 23 q18 35 rfl rfl) _ _ (@Tropic.spot_intro q13 q36 35 _ 35 rfl rfl) q8 _
     (Tropic.spot_intro q13 q36 1 q8 35 rfl rfl) (@Tropic.Op.subRow q13 q8 _)))
   have q44 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q13 q36 _ (@Tropic.Lin.radd q13 q36 _ _ (@Tropic.spot_intro q13 q36 37 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q13 q36 31 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q13 q36 36 _ 35 rfl rfl)
     (@Tropic.Op.subRow q13 _ _))) _ q43
   have q45 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q13 q36 _ (@Tropic.Lin.radd q13 q36 _ _ (@Tropic.spot_intro q13 q36 34 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q13 q36 32 _ 35 rfl rfl) q7 _
     (@Tropic.spot_intro q13 q36 29 q7 35 rfl rfl) (@Tropic.Op.subRow q13 q7 _)) _ (@Tropic.Lin.radd q13 q36 _ _ q37 _ _ (@Tropic.spot_intro q13 q36 35 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q13 q36 36 _ 35 rfl rfl) rfl)) _ q44
   have q46 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q41 _ q42) _ q45
   have q50 := @Iff.mp _ (¬Tropic.Cmp q13 q20 q14 q15) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q3))
   have q51 := Tropic.Step.cmp_link q13 (Scale.v q3.sharp) q14 q15 (@And.right _ _ (@Settings.on_sharp q3)) (Tropic.Step.cmp_z _ _ _ _ q50)
   have q56 := @Iff.mp _ (¬Tropic.Cmp q13 q4 q29 q15) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q3))
   have q57 := Tropic.spot_intro q13 q36 16 (Tropic.Step.cost q13 q29) 35 rfl rfl
   have q58 := Tropic.Mag.twoMark q13 (Tropic.Mag.join q13 (Tropic.Mag.join q13 q14 q4) q29)
   have q59 := Tropic.Mag.weak _ _ _ q20 _ _ (Tropic.spot_intro q13 q36 15 q29 35 rfl rfl) _ _ q57 (Tropic.Step.cost_lb q13 q29) (Tropic.Step.cmp_z _ _ _ _ q56) q58
   have q60 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q13 q36 _ q29 _ (@Tropic.spot_intro q13 q36 16 _ 35 rfl rfl) (@Tropic.Mag.rightMark q13 _ _ q29 (@Tropic.Mag.rootMark q13 _))) _ q59
   have q61 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 q36 _ _ (@Tropic.Mag.ofOne q13 q36 _ (Tropic.spot_intro q13 q36 0 q15 35 rfl rfl))) _ q60
   have q62 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q36 0 q15 35 rfl rfl) _ _ (Tropic.spot_intro q13 q36 15 q29 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h q3))) q51 _ q61
     (@Tropic.checked q13 q36 _ 35 rfl rfl)
   have q63 := @Iff.mp _ (¬Tropic.Cmp q13 q29 q14 q15) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.on_G q3)))
   have q64 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q13 q36 18 _ 35 rfl rfl) (@Tropic.Mag.leftMark q13 _ q14 q4 (@Tropic.Mag.leftMark q13 _ _ q29 (@Tropic.Mag.rootMark q13 _)))
   have q65 := Tropic.Mag.plus _ _ _ _ q64 _ (@Tropic.Mag.weak q13 q36 _ q20 q14 _ (Tropic.spot_intro q13 q36 17 q14 35 rfl rfl) _ _ (@Tropic.spot_intro q13 q36 18 _ 35 rfl rfl) (@Tropic.Step.cost_lb q13 q14)
     (Tropic.Step.cmp_z _ _ _ _ q50) q58)
   have q66 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 q36 _ _ (@Tropic.Mag.ofOne q13 q36 _ (Tropic.spot_intro q13 q36 0 q15 35 rfl rfl))) _ q65
   have q67 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q36 0 q15 35 rfl rfl) _ _ (Tropic.spot_intro q13 q36 17 q14 35 rfl rfl) q63 q51 _ q66 (@Tropic.checked q13 q36 _ 35 rfl rfl)
   let q86 := Tropic.Mag.join q13 (Tropic.Mag.join q13 (Tropic.Mag.join q13 (Tropic.Mag.join q13 (Tropic.Mag.join q13 (Tropic.Mag.join q13 q14 q22) q4) q29) q31) q27) q30
   have q87 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q13 q86)
   have q88 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q87)
   have q89 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q88)
   have q90 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q13 q36 4 _ 35 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q89)
   have q91 := @Iff.mp _ (¬Tropic.Cmp q13 (Scale.v ⊥) q22 q15) (@Iff.refl _) (@And.left _ _ (@Settings.gaps q3))
   have q92 := Tropic.Mag.weak _ _ _ q20 _ _ (Tropic.spot_intro q13 q36 5 q22 35 rfl rfl) _ _ (@Tropic.spot_intro q13 q36 4 _ 35 rfl rfl) (Tropic.Step.cost_lb q13 q22) (Tropic.Step.cmp_z _ _ _ _ q91) (Tropic.Mag.twoMark q13 q86)
   have q94 := And.right (@And.left _ _ (@Tropic.Op.impApp _ _ (@wide z s y i) b))
   have q96 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q13 q36 _ (@Tropic.Lin.radd q13 q36 _ _ (@Tropic.spot_intro q13 q36 40 _ 35 rfl rfl) q15 _ (Tropic.spot_intro q13 q36 0 q15 35 rfl rfl) q30 _
     (@Tropic.spot_intro q13 q36 19 q30 35 rfl rfl) (@Tropic.Op.subRow q13 q30 q15))) _ (@Tropic.Lin.rzNeg q13 q36 _ (@Tropic.Lin.radd q13 q36 _ _ (@Tropic.spot_intro q13 q36 41 _ 35 rfl rfl) q23 _
     (Tropic.spot_intro q13 q36 7 q23 35 rfl rfl) q15 _ (Tropic.spot_intro q13 q36 0 q15 35 rfl rfl) (@Tropic.Op.subRow q13 q15 q23)))
   have q97 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q13 q36 _ _ (@Tropic.spot_intro q13 q36 39 _ 35 rfl rfl) y _ (Tropic.spot_intro q13 q36 2 y 35 rfl rfl) q30 _ (@Tropic.spot_intro q13 q36 19 q30 35 rfl rfl)
     (@Tropic.Op.subRow q13 q30 y)) _ q96
   have q100 := @Iff.mp _ (Tropic.Good q13 true true (Tropic.Op.sub q13 q30 y)) (Tropic.Op.leSub q13 q30 y) (@And.right _ _ (@Tropic.Op.impApp _ _ (@wide z s y i) b))
   have q101 := Tropic.Lin.ofGood _ _ _ q23 _ _ _ (@Tropic.spot_intro q13 q36 39 _ 35 rfl rfl) q100
   have q104 := fun (q102 : ¬Tropic.Good q13 true false (Tropic.Op.sub q13 q30 q15)) => @Iff.mp (1 < q30) _ (Tropic.Op.ltNot q13 q15 q30) (@And.left _ _ (@gaps_floorWide q2)) (@Iff.mpr _ _ (@Tropic.Op.leSub q13 q30 q15)
     (@Tropic.Step.sign_cover q13 _ q102))
   have q105 := Tropic.Lin.ofGood _ _ _ q23 _ _ _ (@Tropic.spot_intro q13 q36 40 _ 35 rfl rfl) (Classical.byContradiction q104)
   have q108 := fun (q106 : ¬Tropic.Good q13 true false (Tropic.Op.sub q13 q15 q23)) => @Iff.mp (q23 < 1) _ (Tropic.Op.ltNot q13 q23 q15) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q13 q15 q23) (@Tropic.Step.sign_cover q13 _ q106))
   have q109 := Tropic.Lin.ofGood _ _ _ q23 _ _ _ (@Tropic.spot_intro q13 q36 41 _ 35 rfl rfl) (Classical.byContradiction q108)
   have q110 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 40)) q105 (Tropic.Pack.spot (Nat.pow 35 41)) q109
   have q111 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 39))) q101 _ q110
   have q113 := fun (q95 : ¬Tropic.Cmp q13 q20 q23 y) => have q98 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q13 q36 2 y 35 rfl rfl) q95 :); have q99 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q23 _ q97)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))) q98 :); (Tropic.Lin.finish q13 q36 true q23 true (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.spot_intro q13 q36 7 q23 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 39)) (Tropic.Pack.spot (Nat.pow 35 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 19))))
                                                                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 40)) (Tropic.Pack.spot (Nat.pow 35 0))) (Tropic.Pack.swap
                                                                     (Tropic.Pack.spot (Nat.pow 35 19))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 41)) (Tropic.Pack.spot (Nat.pow 35 7)))
                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                     (Nat.pow 35 39))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 40)) (Tropic.Pack.spot (Nat.pow 35 41))))) (Tropic.Lin.plus _ _ _ _ _ q99 _ q111) 0
                                                                     (@Tropic.checked q13 q36 _ 35 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q13 _ q23) (@HB.ell_pos _)) :)
   let q115 := Tropic.Step.zero q13
   have q117 := fun (q114 : Tropic.Good q13 false false q23) => @Iff.mp (0 < q23) (¬Tropic.Good q13 true true q23) (Tropic.Op.ltNot q13 q115 q23) (HB.ell_pos (Slot.I s)) (Tropic.Step.of_zero q13 q23 true q114)
   have q118 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q113) q117
   have q119 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q36 2 y 35 rfl rfl) _ _ (Tropic.spot_intro q13 q36 0 q15 35 rfl rfl) q94 q118 (@Tropic.Mag.rightMark q13 q86 _ q31 (Tropic.Mag.leftMark _ _ _ _ q87))
   have q120 := Tropic.spot_intro q13 q36 6 (Slot.t s) 35 rfl rfl
   have q123 := fun (q121 : Tropic.Good q13 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q13 true true (Slot.t s)) (Tropic.Op.ltNot q13 q115 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero q13 (Slot.t s) true q121)
   have q124 := Tropic.Step.prod_nz q13 (Slot.t s) q23 q24 rfl q123 q117
   have q125 := Tropic.Mag.ofMul _ _ _ _ q120 _ _ (Tropic.spot_intro q13 q36 7 q23 35 rfl rfl) _ _ (Tropic.spot_intro q13 q36 8 q24 35 rfl rfl) rfl q124
   have q128 := fun (q126 : Tropic.Good q13 false false q25) => @Iff.mp (0 < q35) (¬Tropic.Good q13 true true q35) (Tropic.Op.ltNot q13 q115 q35) (HB.a_pos (Slot.I s)) (@Iff.mp _ _ (@Tropic.Step.inv_good q13 q35 q25 rfl _ _)
     (@Tropic.Step.of_zero q13 q25 _ q126))
   have q129 := Tropic.Step.prod_nz q13 q24 q25 q26 (Tropic.Op.divRow q13 q24 q35) q124 q128
   have q130 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q13 q36 8 q24 35 rfl rfl) _ _ (Tropic.spot_intro q13 q36 9 q25 35 rfl rfl) _ _ (Tropic.spot_intro q13 q36 10 q26 35 rfl rfl) (Tropic.Op.divRow q13 q24 q35) q129
   have q131 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q86 _ q125) _ (Tropic.Mag.ofUnit _ _ q86 _ q130)
   have q133 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q13 q36 11 _ 35 rfl rfl) (@Tropic.Mag.rightMark q13 q86 _ q27 q87)
   have q134 := @Iff.mp _ (¬Tropic.Cmp q13 q22 q27 q15) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap q2)))
   have q135 := Tropic.Mag.weak _ _ _ q20 _ _ (Tropic.spot_intro q13 q36 12 q27 35 rfl rfl) _ _ (@Tropic.spot_intro q13 q36 11 _ 35 rfl rfl) (Tropic.Step.cost_lb q13 q27) (Tropic.Step.cmp_z _ _ _ _ q134) (Tropic.Mag.twoMark q13 q86)
   have q137 := Tropic.spot_intro q13 q36 42 (Scale.v (Scale.of 2 Scale.instBot._proof_1)) 35 rfl rfl
   have q139 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q13 q36 43 2 35 rfl rfl) _ _ (Tropic.spot_intro q13 q36 0 q15 35 rfl rfl) _ _ (Tropic.Op.castRow q13 2)
   have q140 := Tropic.Lin.rzPlus _ _ _ q139 _ (@Tropic.Lin.rzNeg q13 q36 _ (@Tropic.Lin.radd q13 q36 _ _ (@Tropic.spot_intro q13 q36 44 _ 35 rfl rfl) _ _ (Tropic.spot_intro q13 q36 43 2 35 rfl rfl) _ _
     (@Tropic.spot_intro q13 q36 45 _ 35 rfl rfl) (@Tropic.Op.subRow q13 _ _)))
   have q141 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q13 q36 _ (@Tropic.Lin.radd q13 q36 _ _ (@Tropic.spot_intro q13 q36 41 _ 35 rfl rfl) q23 _ (Tropic.spot_intro q13 q36 7 q23 35 rfl rfl) q15 _
     (Tropic.spot_intro q13 q36 0 q15 35 rfl rfl) (@Tropic.Op.subRow q13 q15 q23))) 2
   have q142 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q13 q36 _ _ (@Tropic.spot_intro q13 q36 46 _ 35 rfl rfl) _ _ q137 _ _ (@Tropic.spot_intro q13 q36 45 _ 35 rfl rfl) (@Tropic.Op.subRow q13 _ _)) _ q141
   have q143 := Tropic.Lin.ofZero _ _ true q23 _ (Tropic.Lin.rzPlus _ _ _ q140 _ q142)
   have q144 := Tropic.spot_intro q13 q36 44 (Tropic.Op.sub q13 (Scale.v ⊥) 2) 35 rfl rfl
   have q145 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q13 _ _) Scale.v_bot)
   have q146 := Tropic.Lin.plus _ _ _ _ _ q143 (Tropic.Pack.spot (Nat.pow 35 44)) (Tropic.Lin.ofGood _ _ _ q23 _ _ _ q144 q145)
   have q147 := Tropic.spot_intro q13 q36 46 (Tropic.Op.sub q13 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))) 35 rfl rfl
   have q148 := Tropic.Op.eqSub q13 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))
   have q149 := @Iff.mp _ (Tropic.Good q13 false false (Tropic.Op.sub q13 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1)))) q148 rfl
   have q150 := Tropic.Lin.ofGood _ _ _ q23 _ _ _ q147 (Tropic.Step.of_zero _ _ true q149)
   have q151 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 41)) q109 2
   have q152 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 46))) q150 _ q151
   have q155 := fun (q138 : ¬Tropic.Promo q13 true q23 (Scale.v (Scale.of 2 Scale.instBot._proof_1))) => have q153 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 42)))
     (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q137 q138) _ q152 :); (Tropic.Lin.finish q13 q36 true q23 true (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.spot_intro q13 q36 7 q23 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 43)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 0)) 2)))
                                                                 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 44)) (Tropic.Pack.spot (Nat.pow 35 43))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                 (Nat.pow 35 45)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 46)) (Tropic.Pack.spot (Nat.pow 35 42))) (Tropic.Pack.swap
                                                                 (Tropic.Pack.spot (Nat.pow 35 45)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 41)) (Tropic.Pack.spot
                                                                 (Nat.pow 35 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0))))) 2))) (Tropic.Pack.spot (Nat.pow 35 44))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                 (Nat.pow 35 42))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 46))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 41)) 2))))
                                                                 (Tropic.Lin.plus _ _ _ _ _ q146 _ q153) 1 (@Tropic.checked q13 q36 _ 35 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q13 q115 q23) (HB.ell_pos (Slot.I s))) :)
   have q156 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q155)
   have q157 := Tropic.Mag.weak _ _ _ q20 _ _ q137 _ _ (Tropic.spot_intro q13 q36 0 q15 35 rfl rfl) (@And.left _ _ (@Scale.v_of _ Scale.instBot._proof_1)) (Tropic.Step.cmp_link _ q20 _ _ q156 q117) (Tropic.Mag.rootMark q13 q20)
   have q159 := @Iff.mp _ (¬Tropic.Cmp q13 q20 q22 q15) (@Iff.refl _) (@And.left _ _ (@Settings.on_u q3))
   have q160 := Tropic.checked q13 q36 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 42)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 42)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5))))))) 35 rfl rfl
   have q162 := fun (q136 : Tropic.Cmp q13 q20 q22 q23) => have q158 := (Tropic.Mag.plus _ _ _ _ q157 _ (@Tropic.Mag.plus q13 q36 q20 _ (@Tropic.Mag.weak q13 q36 q20 q20 q23 _ (Tropic.spot_intro q13 q36 7 q23 35 rfl rfl) _ _ q137 q156 q117
     (Tropic.Mag.rootMark q13 q20)) _ (@Tropic.Mag.weak q13 q36 q20 q20 q22 _ (Tropic.spot_intro q13 q36 5 q22 35 rfl rfl) q23 _ (Tropic.spot_intro q13 q36 7 q23 35 rfl rfl) q136 (Tropic.Step.cmp_z _ _ _ _ q91)
     (Tropic.Mag.rootMark q13 q20))) :); have q161 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q36 0 q15 35 rfl rfl) _ _ (Tropic.spot_intro q13 q36 5 q22 35 rfl rfl) q159 q51 _ q158 q160 :); (Tropic.Mag.finish _ _ q161 :)
   have q163 := Tropic.Mag.strong _ _ q86 _ _ _ (Tropic.spot_intro q13 q36 7 q23 35 rfl rfl) _ _ (Tropic.spot_intro q13 q36 5 q22 35 rfl rfl) q162 q117
   have q164 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q135 2) _ q163
   have q165 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q133 2) _ q164
   have q168 := And.right (@And.right _ _ (@Tropic.Op.impApp _ _ (@live z s y i) b))
   have q169 := @Iff.mp _ (Tropic.Good q13 true true (Tropic.Op.sub q13 (Slot.t s) q27)) (Tropic.Op.leSub q13 (Slot.t s) q27) q168
   have q170 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ (@Tropic.spot_intro q13 q36 47 _ 35 rfl rfl) q169
   have q174 := fun (q166 : ¬Tropic.Cmp q13 q20 (Slot.t s) q27) => have q167 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q13 q36 12 q27 35 rfl rfl) q166 :); have q171 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 35 12))) q167 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 47))) q170 :); have q172 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q13 q36 _ _ _ (@Tropic.Lin.radd q13 q36 _ _
     (@Tropic.spot_intro q13 q36 47 _ 35 rfl rfl) q27 _ (Tropic.spot_intro q13 q36 12 q27 35 rfl rfl) _ _ q120 (@Tropic.Op.subRow q13 _ q27))) _ q171 :);
     (Tropic.Lin.finish q13 q36 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 35 6)) q120 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 47)) (Tropic.Pack.spot (Nat.pow 35 12))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 35 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 47))))) q172 0 (@Tropic.checked q13 q36 _ 35 rfl rfl) (@Iff.mp _ _
     (Tropic.Op.ltNot q13 q115 (Slot.t s)) (Slot.t_pos s)) :)
   have q175 := Tropic.Mag.weak _ _ _ _ _ _ q120 _ _ (Tropic.spot_intro q13 q36 12 q27 35 rfl rfl) (Classical.byContradiction q174) q123 (Tropic.Mag.twoMark q13 q86)
   have q176 := Tropic.spot_intro q13 q36 3 (Slot.nu s) 35 rfl rfl
   have q178 := Tropic.Lin.ofZero _ _ false (Slot.nu s) _ (@Tropic.Lin.rzNeg q13 q36 _ (@Tropic.Lin.radd q13 q36 q28 _ (Tropic.spot_intro q13 q36 13 q28 35 rfl rfl) q26 _ (Tropic.spot_intro q13 q36 10 q26 35 rfl rfl) _ _ q176
     (@Tropic.Op.subRow q13 _ q26)))
   have q186 := And.left (@And.right _ _ (@Tropic.Op.impApp _ _ (@live z s y i) b))
   have q187 := @Iff.mp _ (Tropic.Good q13 true true (Tropic.Op.sub q13 q25 q27)) (Tropic.Op.leSub q13 q25 q27) q186
   have q188 := Tropic.Lin.ofGood _ _ _ q25 _ _ _ (@Tropic.spot_intro q13 q36 48 _ 35 rfl rfl) q187
   have q193 := fun (q191 : Tropic.Good q13 true true q25) => @Iff.mp (0 < q35) (¬Tropic.Good q13 true true q35) (Tropic.Op.ltNot q13 q115 q35) (HB.a_pos (Slot.I s)) (@Iff.mp _ _ (@Tropic.Step.inv_good q13 q35 q25 rfl _ _) q191)
   have q195 := fun (q184 : ¬Tropic.Promo q13 true q25 q27) => have q185 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q13 q36 12 q27 35 rfl rfl) q184 :); have q189 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 12))) q185 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 48))) q188 :); have q190 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q13 q36 _ q25 _ (@Tropic.Lin.radd q13 q36 _ _
     (@Tropic.spot_intro q13 q36 48 _ 35 rfl rfl) q27 _ (Tropic.spot_intro q13 q36 12 q27 35 rfl rfl) q25 _ (Tropic.spot_intro q13 q36 9 q25 35 rfl rfl) (@Tropic.Op.subRow q13 q25 q27))) _ q189 :);
     (Tropic.Lin.finish q13 q36 true q25 true (Tropic.Pack.spot (Nat.pow 35 9)) (Tropic.spot_intro q13 q36 9 q25 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 48)) (Tropic.Pack.spot
        (Nat.pow 35 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 48))))) q190 0
        (@Tropic.checked q13 q36 _ 35 rfl rfl) q193 :)
   have q196 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q195)
   have q197 := Tropic.Mag.weak _ _ _ q20 _ _ (Tropic.spot_intro q13 q36 9 q25 35 rfl rfl) _ _ (Tropic.spot_intro q13 q36 12 q27 35 rfl rfl) q196 q128 (Tropic.Mag.twoMark q13 q86)
   have q201 := @Iff.mp _ (¬Tropic.Cmp q13 q22 q3.bar q15) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
   have q202 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
   have q203 := @Iff.mp _ (¬Tropic.Cmp q13 q31 q3.bar q15) (@Iff.refl _) (@And.right _ _ (@gaps_d q2))
   have q204 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q13 q36 14 _ 35 rfl rfl) _ _ (Tropic.spot_intro q13 q36 0 q15 35 rfl rfl) (And.left q202) (Tropic.Step.cmp_z _ _ _ _ q203) (@Tropic.Mag.rightMark q13 q86 _ q4
     (Tropic.Mag.leftMark _ _ _ _ q88))
   have q205 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q36 0 q15 35 rfl rfl) _ _ (@Tropic.spot_intro q13 q36 14 _ 35 rfl rfl) q201 q51 _ q204 (@Tropic.checked q13 q36 _ 35 rfl rfl)
   have q206 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q13 q36 0 q15 35 rfl rfl)
   have q207 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q86 _ q206) _ (@Tropic.Mag.plus q13 q36 q86 _ (@Tropic.Mag.marked q13 q36 q86 q29 _ q57 (@Tropic.Mag.rightMark q13 q86 _ q29 q88)) _ (@Tropic.Mag.weak q13 q36 q86 q20 q29 _
     (Tropic.spot_intro q13 q36 15 q29 35 rfl rfl) _ _ q57 (Tropic.Step.cost_lb q13 q29) (Tropic.Step.cmp_z _ _ _ _ q56) (Tropic.Mag.twoMark q13 q86)))
   have q208 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q36 0 q15 35 rfl rfl) _ _ (Tropic.spot_intro q13 q36 15 q29 35 rfl rfl) q56 q51 _ q207 (@Tropic.checked q13 q36 _ 35 rfl rfl)
   have q210 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q86 _ q206) _ (@Tropic.Mag.plus q13 q36 q86 _ (@Tropic.Mag.marked q13 q36 q86 q14 _ (@Tropic.spot_intro q13 q36 18 _ 35 rfl rfl) (@Tropic.Mag.leftMark q13 q86 q14 q22 q89)) _
     (@Tropic.Mag.weak q13 q36 q86 q20 q14 _ (Tropic.spot_intro q13 q36 17 q14 35 rfl rfl) _ _ (@Tropic.spot_intro q13 q36 18 _ 35 rfl rfl) (@Tropic.Step.cost_lb q13 q14) (Tropic.Step.cmp_z _ _ _ _ q50) (Tropic.Mag.twoMark q13 q86)))
   have q211 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q36 0 q15 35 rfl rfl) _ _ (Tropic.spot_intro q13 q36 17 q14 35 rfl rfl) q63 q51 _ q210 (@Tropic.checked q13 q36 _ 35 rfl rfl)
   have q213 := @Iff.mp _ (¬Tropic.Cmp q13 q27 q30 q15) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap q2)))
   have q214 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q86 _ q206) _ (@Tropic.Mag.plus q13 q36 q86 _ (@Tropic.Mag.marked q13 q36 q86 q30 _ (@Tropic.spot_intro q13 q36 20 _ 35 rfl rfl) (@Tropic.Mag.rightMark q13 q86 _ q30
     (Tropic.Mag.rootMark q13 q86))) _ (@Tropic.Mag.weak q13 q36 q86 q20 q30 _ (Tropic.spot_intro q13 q36 19 q30 35 rfl rfl) _ _ (@Tropic.spot_intro q13 q36 20 _ 35 rfl rfl) (@Tropic.Step.cost_lb q13 q30)
     (@Tropic.Step.cmp_z q13 q27 q30 q15 q213) (Tropic.Mag.twoMark q13 q86)))
   have q215 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q36 0 q15 35 rfl rfl) _ _ (Tropic.spot_intro q13 q36 19 q30 35 rfl rfl) q213 q51 _ q214 (@Tropic.checked q13 q36 _ 35 rfl rfl)
   have q216 := @Iff.mp _ (¬Tropic.Cmp q13 q30 q31 q15) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide q2)))
   have q217 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q86 _ q206) _ (@Tropic.Mag.plus q13 q36 q86 _ (@Tropic.Mag.marked q13 q36 q86 q31 _ (@Tropic.spot_intro q13 q36 22 _ 35 rfl rfl) (@Tropic.Mag.rightMark q13 q86 _ q31
     (Tropic.Mag.leftMark _ _ _ _ q87))) _ (@Tropic.Mag.weak q13 q36 q86 q20 q31 _ (Tropic.spot_intro q13 q36 21 q31 35 rfl rfl) _ _ (@Tropic.spot_intro q13 q36 22 _ 35 rfl rfl) (@Tropic.Step.cost_lb q13 q31)
     (@Tropic.Step.cmp_z q13 q30 q31 q15 q216) (Tropic.Mag.twoMark q13 q86)))
   have q218 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q36 0 q15 35 rfl rfl) _ _ (Tropic.spot_intro q13 q36 21 q31 35 rfl rfl) q216 q51 _ q217 (@Tropic.checked q13 q36 _ 35 rfl rfl)
   have q228 := Tropic.Lin.ofZero _ _ true q28 _ (@Tropic.Lin.rzPlus q13 q36 _ (@Tropic.Lin.radd q13 q36 _ _ (@Tropic.spot_intro q13 q36 49 _ 35 rfl rfl) _ _ q176 _ _ (@Tropic.spot_intro q13 q36 50 _ 35 rfl rfl)
     (@Tropic.Op.subRow q13 _ _)) _ (@Tropic.Lin.radd q13 q36 q28 _ (Tropic.spot_intro q13 q36 13 q28 35 rfl rfl) q26 _ (Tropic.spot_intro q13 q36 10 q26 35 rfl rfl) _ _ q176 (@Tropic.Op.subRow q13 _ q26)))
   have q229 := Tropic.spot_intro q13 q36 50 (Slot.mu s / Slot.b s) 35 rfl rfl
   have q232 := fun (q230 : ¬Tropic.Good q13 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q13 true true (Slot.t s)) (Tropic.Op.ltNot q13 q115 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.sign_cover _ _ q230)
   have q235 := fun (q233 : ¬Tropic.Good q13 true false q23) => @Iff.mp (0 < q23) (¬Tropic.Good q13 true true q23) (Tropic.Op.ltNot q13 q115 q23) (HB.ell_pos (Slot.I s)) (Tropic.Step.sign_cover _ _ q233)
   have q236 := Tropic.Step.prod_sign q13 (Slot.t s) q23 q24 rfl false false (Classical.byContradiction q232) (Classical.byContradiction q235)
   let q237 := Tropic.Op.inv q13 q34
   have q239 := Tropic.Lin.ofZero _ _ true q34 _ (@Tropic.Lin.rzNeg q13 q36 _ (@Tropic.Lin.radd q13 q36 _ _ (@Tropic.spot_intro q13 q36 51 _ 35 rfl rfl) q35 _ (@Tropic.spot_intro q13 q36 52 q35 35 rfl rfl) q34 _
     (Tropic.spot_intro q13 q36 53 q34 35 rfl rfl) (@Tropic.Op.subRow q13 q34 q35)))
   have q242 := fun (q240 : ¬Tropic.Good q13 true false q25) => @Iff.mp (0 < q35) (¬Tropic.Good q13 true true q35) (Tropic.Op.ltNot q13 q115 q35) (HB.a_pos (Slot.I s)) (@Iff.mp _ _ (@Tropic.Step.inv_good q13 q35 q25 rfl _ _)
     (@Tropic.Step.sign_cover q13 q25 q240))
   have q243 := Iff.mp (Tropic.Step.inv_good q13 q35 q25 rfl true false) (Classical.byContradiction q242)
   have q244 := Tropic.Lin.ofGood _ _ _ q34 _ _ _ (Tropic.spot_intro q13 q36 52 q35 35 rfl rfl) q243
   have q245 := Tropic.spot_intro q13 q36 51 (Tropic.Op.sub q13 q34 q35) 35 rfl rfl
   have q248 := fun (q246 : ¬Tropic.Good q13 true false (Tropic.Op.sub q13 q34 q35)) => Iff.mp (Tropic.Op.ltNot q13 q35 q34) (HB.lt (Slot.I s)) (@Iff.mpr _ _ (@Tropic.Op.leSub q13 q34 q35) (@Tropic.Step.sign_cover q13 _ q246))
   have q249 := Tropic.Lin.ofGood _ _ _ q34 _ _ _ q245 (Classical.byContradiction q248)
   have q250 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 52)) q244 (Tropic.Pack.spot (Nat.pow 35 51)) q249
   have q252 := fun (q238 : ¬Tropic.Good q13 true false q34) => Tropic.Lin.finish q13 q36 true q34 false (Tropic.Pack.spot (Nat.pow 35 53)) (Tropic.spot_intro q13 q36 53 q34 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 51)) (Tropic.Pack.spot (Nat.pow 35 52))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 53))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 52)) (Tropic.Pack.spot (Nat.pow 35 51))))
     (Tropic.Lin.plus _ _ _ _ _ q239 _ q250) 0 (@Tropic.checked q13 q36 _ 35 rfl rfl) q238
   have q253 := Iff.mpr (Tropic.Step.inv_good q13 q34 q237 rfl true false) (Classical.byContradiction q252)
   have q254 := Tropic.Step.prod_sign q13 q24 q237 (Slot.mu s / Slot.b s) (Tropic.Op.divRow q13 q24 q34) false false q236 q253
   have q255 := Tropic.Lin.plus _ _ _ _ _ q228 (Tropic.Pack.spot (Nat.pow 35 50)) (Tropic.Lin.ofGood _ _ _ q28 false _ _ q229 q254)
   have q256 := Tropic.spot_intro q13 q36 49 (Tropic.Op.sub q13 (Slot.mu s / Slot.b s) (Slot.nu s)) 35 rfl rfl
   have q257 := Tropic.Op.leSub q13 (Slot.mu s / Slot.b s) (Slot.nu s)
   have q258 := @Iff.mp _ (Tropic.Good q13 true true (Tropic.Op.sub q13 (Slot.mu s / Slot.b s) (Slot.nu s))) q257 (And.left (Slot.nu_bounds s))
   have q275 := fun (q1 : ¬AlmostEq q4 q7 q10) => have q49 := (fun (q48 : ¬Tropic.Cmp q13 q4 q15 q21) => q1 (@Iff.mpr _ _ (@Iff.refl _) q48) :); have q52 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q49) q51 :);
     have q53 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q36 0 q15 35 rfl rfl) _ _ (Tropic.spot_intro q13 q36 24 q21 35 rfl rfl) (Classical.byContradiction q49) q51 (@Tropic.Mag.rightMark q13 _ q14 q4
     (@Tropic.Mag.leftMark q13 _ _ q29 (@Tropic.Mag.rootMark q13 _))) :); have q69 := (fun (q47 : Tropic.Cmp q13 q20 q21 (Scale.R.val (q32 - index z s q6) - Slot.nu s * q9)) => have q54 := (Tropic.Mag.plus _ _ _ _ q53 _
     (@Tropic.Mag.weak q13 q36 _ q20 q21 _ (Tropic.spot_intro q13 q36 24 q21 35 rfl rfl) _ _ (@Tropic.spot_intro q13 q36 33 _ 35 rfl rfl) q47 q52 (@Tropic.Mag.twoMark q13 _)) :); have q55 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q13 q36 33 _ 35 rfl rfl) _ _ (Tropic.spot_intro q13 q36 0 q15 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@index_advance z s q6 (@live z s y i b) hm)) (Tropic.Step.cmp_link _ _ _ _ q47 q52) _ q54
     (@Tropic.checked q13 q36 _ 35 rfl rfl) :); have q68 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q55 q62) q67 :); (Tropic.Mag.finish _ _ q68 :) :); have q70 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (@Tropic.spot_intro q13 q36 33 _ 35 rfl rfl) q69 :); have q71 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q21 _ q46) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 33))) q70 :); have q74 := (fun
     (q72 : Tropic.Cmp q13 q20 q21 (q7 - Scale.R.val q32 - (Scale.R.val (rent b + q17) - Scale.R.val (index z s q6)))) => have q73 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q13 q36 38 _ 35 rfl rfl) _ _
     (Tropic.spot_intro q13 q36 0 q15 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) e) (@Tropic.Step.cmp_link q13 q20 q21 _ q72 q52) _ (@Tropic.Mag.plus q13 q36 q4 _ (@Tropic.Mag.weak q13 q36 q4 q4 q15 _
     (Tropic.spot_intro q13 q36 0 q15 35 rfl rfl) q21 _ (Tropic.spot_intro q13 q36 24 q21 35 rfl rfl) (Classical.byContradiction q49) q51 (@Tropic.Mag.rootMark q13 q4)) _ (@Tropic.Mag.weak q13 q36 q4 q20 q21 _
     (Tropic.spot_intro q13 q36 24 q21 35 rfl rfl) _ _ (@Tropic.spot_intro q13 q36 38 _ 35 rfl rfl) q72 q52 (@Tropic.Mag.twoMark q13 q4))) (@Tropic.checked q13 q36 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q73 :) :);
     have q75 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (@Tropic.spot_intro q13 q36 38 _ 35 rfl rfl) q74 :); have q79 := (fun (q19 : ¬Tropic.Cmp q13 q20 q21 q18) => have q76 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q13 q36 23 q18 35 rfl rfl) q19 :); have q77 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 38))) q75 (Tropic.Pack.spot (Nat.pow 35 23)) q76 :); (Tropic.Lin.finish q13 q36 false q21 true
     (Tropic.Pack.spot (Nat.pow 35 24)) (@Tropic.spot_intro q13 _ 24 q21 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 35 25)) (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 26))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 26)) (Tropic.Pack.spot
     (Nat.pow 35 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 28)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 24)) (Tropic.Pack.spot (Nat.pow 35 28))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 35 29))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 30)) (Tropic.Pack.spot (Nat.pow 35 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 32)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 33)) (Tropic.Pack.spot (Nat.pow 35 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 30))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 35 34)) (Tropic.Pack.spot (Nat.pow 35 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 29)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 25)) (Tropic.Pack.spot (Nat.pow 35 35)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 36))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 37)) (Tropic.Pack.spot (Nat.pow 35 31))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 36))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 38)) (Tropic.Pack.spot (Nat.pow 35 37))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 34)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 23)) (Tropic.Pack.spot (Nat.pow 35 35))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1))))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 33)))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 38))) (Tropic.Pack.spot (Nat.pow 35 23)))) (Tropic.Lin.plus _ _ _ _ _ q71 _ q77) 0 (@Tropic.checked q13 q36 _ 35 rfl rfl) q52 :) :); have q80 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q79) q52 :); have q83 := (fun (q16 : ¬Tropic.Cmp q13 q14 q15 q18) => have q81 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q13 _ 23 q18 35 rfl rfl) _ _
     (@Tropic.spot_intro q13 _ 0 q15 35 rfl rfl) q16 q80 _ (@Tropic.Mag.plus q13 q36 _ _ q53 _ (@Tropic.Mag.weak q13 q36 _ q20 q21 _ (Tropic.spot_intro q13 q36 24 q21 35 rfl rfl) q18 _ (Tropic.spot_intro q13 q36 23 q18 35 rfl rfl)
     (Classical.byContradiction q79) q52 q58)) (@Tropic.checked q13 q36 _ 35 rfl rfl) :); have q82 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q81 q62) q67 :); (Tropic.Mag.finish _ _ q82 :) :); have q85 := (fun
     (q11 : Tropic.Cmp q13 q14 q8 q15) => @Iff.mp _ (¬Tropic.Cmp q13 q14 q15 q18) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx q5 q8) q11) (Classical.byContradiction q83) :); have q93 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q13 q36 _ _ (@Tropic.Mag.ofMul q13 q36 y _ (@Tropic.spot_intro q13 q36 2 y 35 rfl rfl) _ _ (@Tropic.spot_intro q13 q36 3 _ 35 rfl rfl) q8 _ (Tropic.spot_intro q13 q36 1 q8 35 rfl rfl) rfl
     (@Tropic.Step.cmp_z q13 q14 q8 q15 q85))) _ (Tropic.Mag.plus _ _ _ _ q90 _ q92) :); have q132 := (Tropic.Mag.plus _ _ _ _ q93 _ (Tropic.Mag.plus _ _ _ _ q119 _ q131) :); have q182 := (fun (q180 : Tropic.Good q13 false false
     (Slot.nu s)) => have q181 := (Tropic.Step.prod_right q13 y (Slot.nu s) q8 rfl q180 :); (Tropic.Step.cmp_z _ _ _ _ q85 q181 :) :); have q220 := (fun (q179 : Tropic.Cmp q13 q20 (Slot.nu s) q26) =>
     have q183 := (Tropic.Mag.weak _ _ _ _ _ _ q176 _ _ (Tropic.spot_intro q13 q36 10 q26 35 rfl rfl) q179 q182 (Tropic.Mag.twoMark q13 q86) :); have q198 := (Tropic.Mag.plus _ _ _ _ q175 _ (Tropic.Mag.plus _ _ _ _ q183 _ q197) :);
     have q199 := (Tropic.Mag.plus _ _ _ _ q132 _ (Tropic.Mag.plus _ _ _ _ q165 _ q198) :); have q200 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q36 0 q15 35 rfl rfl) _ _
     (Tropic.spot_intro q13 q36 1 q8 35 rfl rfl) q85 q51 _ q199 (@Tropic.checked q13 q36 _ 35 rfl rfl) :); have q209 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q200 q205) q208 :); have q212 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q209 q211) (@Tropic.Mag.forceOut q13 q36 q86 q31 q15 _ (Tropic.spot_intro q13 q36 0 q15 35 rfl rfl) _ _ (@Tropic.spot_intro q13 q36 14 _ 35 rfl rfl) q203 q51 _ q204
     (@Tropic.checked q13 q36 _ 35 rfl rfl)) :); have q219 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q212 q215) q218 :); (Tropic.Mag.finish _ _ q219 :) :); have q221 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q13 q36 10 q26 35 rfl rfl) q220 :); have q225 := (fun (q177 : ¬Tropic.Cmp q13 q20 (Slot.nu s) q28) => have q222 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q13 q36 13 q28 35 rfl rfl) q177 :);
     have q223 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 10)) q221 (Tropic.Pack.spot (Nat.pow 35 13)) q222 :); (Tropic.Lin.finish q13 q36 false (Slot.nu s) false (Tropic.Pack.spot (Nat.pow 35 3)) q176 (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 13)) (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 10))
     (Tropic.Pack.spot (Nat.pow 35 13)))) (Tropic.Lin.plus _ _ _ _ _ q178 _ q223) 0 (@Tropic.checked q13 q36 _ 35 rfl rfl) q182 :) :); have q226 := (Tropic.Mag.weak _ _ _ _ _ _ q176 _ _ (Tropic.spot_intro q13 q36 13 q28 35 rfl rfl)
     (Classical.byContradiction q225) q182 (Tropic.Mag.twoMark q13 q86) :); have q264 := (fun (q261 : Tropic.Good q13 true false q28) => have q262 := (Tropic.Step.sign_zero _ _ q261 (@Iff.mp _ _ (@Tropic.Op.leSub q13 _ q26) (@And.right _ _
     (Slot.nu_bounds s))) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q225) q182 q262 :) :); have q266 := (fun (q227 : ¬Tropic.Cmp q13 q20 q28 q26) => have q259 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q13 q36 10 q26 35 rfl rfl) q227 :); have q260 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 49))) (Tropic.Lin.ofGood _ _ _ q28 _ _ _ q256 q258) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 10))) q259 :); (Tropic.Lin.finish q13 q36 true q28 false (Tropic.Pack.spot (Nat.pow 35 13)) (Tropic.spot_intro q13 q36 13 q28 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 49)) (Tropic.Pack.spot (Nat.pow 35 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 50)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 13)) (Tropic.Pack.spot
     (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))))) (Tropic.Pack.spot (Nat.pow 35 50))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 49))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 10))))) (Tropic.Lin.plus _ _ _ _ _ q255 _ q260) 0 (@Tropic.checked q13 q36 _ 35 rfl rfl) q264 :) :); have q267 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q225) q182 :);
     have q268 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q36 13 q28 35 rfl rfl) _ _ (Tropic.spot_intro q13 q36 10 q26 35 rfl rfl) (Classical.byContradiction q266) q267 (Tropic.Mag.twoMark q13 q86) :);
     have q269 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q175 _ q226) _ (Tropic.Mag.plus _ _ _ _ q268 _ q197) :); have q270 := (Tropic.Mag.plus _ _ _ _ q132 _ (Tropic.Mag.plus _ _ _ _ q165 _ q269) :);
     have q271 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 35 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 q8 35 rfl rfl) q85 q51 _ q270 (@Tropic.checked q13 q36 _ 35 rfl rfl) :); have q272 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q271 q205) q208 :); have q273 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q272 q211) (@Tropic.Mag.forceOut q13 q36 q86 q31 q15 _ (Tropic.spot_intro q13 q36 0 q15 35 rfl rfl) _ _
     (@Tropic.spot_intro q13 q36 14 _ 35 rfl rfl) q203 q51 _ q204 (@Tropic.checked q13 q36 _ 35 rfl rfl)) :); have q274 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q273 q215) q218 :); (Tropic.Mag.finish _ _ q274 :)
   exact Classical.byContradiction q275)

set_option maxHeartbeats 4000000 in
/-- Straight bound on the booked branch. Cost includes target width correction. -/
private theorem booked_pole (hd : z.Dyad s) (ha : z.OkB A) (hc : z.CheapB A)
    (hw : x + z.htB A + z.credit ≤ₐ[z.sharp.v] y) :
    (a.deck (z.untwist i .canon)).Budget z.r (b.deck (z.untwist i .canon))
      ((z.ver s z.bank).comp (z.br s A)) (y*s.nu + z.K0*s.self - b.base) := by
  have cv : z.CheapB (z.vert z.bank) := by simpa using z.bank_cheap
  have cb : z.CheapB (z.booked A) := by
    change z.CheapB (z.vert z.bank * A)
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := z.toParams
     let q3 := q2.toSettings
     have q4 := Settings.finite q3
     let q5 := vert q2 (bank q2)
     let q6 := q5 * A
     have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
     let q9 := Tropic.Step.one q8
     have q10 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q3.h) (Scale.v q3.G) q9) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q3))
     have q11 := Tropic.Step.cmp_link q8 (Scale.v q3.sharp) (Scale.v q3.G) q9 (@And.right _ _ (@And.right _ _ (@Settings.on_G q3))) (Tropic.Step.cmp_z _ _ _ _ q10)
     let q13 := Tropic.Step.two q8
     let q14 := priceB q2 q6
     have q15 := Tropic.spot_intro q8 ({ base := 11, env := Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q9) (Tropic.fork q8 1 (fun h => q14) fun h => priceB q2 q5)) (Tropic.fork q8 3 (fun h => priceB q2 A) (Tropic.fork q8 4 (fun h =>
       priceB q2 q5 + priceB q2 A) fun h => Tropic.Op.sub q8 q14 (priceB q2 q5 + priceB q2 A))) }) 2 (priceB q2 q5) 11 rfl rfl
     have q16 := Tropic.spot_intro q8 ({ base := 11, env := Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q9) (Tropic.fork q8 1 (fun h => q14) fun h => priceB q2 q5)) (Tropic.fork q8 3 (fun h => priceB q2 A) (Tropic.fork q8 4 (fun h =>
       priceB q2 q5 + priceB q2 A) fun h => Tropic.Op.sub q8 q14 (priceB q2 q5 + priceB q2 A))) }) 3 (priceB q2 A) 11 rfl rfl
     have q17 := Tropic.spot_intro q8 ({ base := 11, env := Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q9) (Tropic.fork q8 1 (fun h => q14) fun h => priceB q2 q5)) (Tropic.fork q8 3 (fun h => priceB q2 A) (Tropic.fork q8 4 (fun h =>
       priceB q2 q5 + priceB q2 A) fun h => Tropic.Op.sub q8 q14 (priceB q2 q5 + priceB q2 A))) }) 4 (priceB q2 q5 + priceB q2 A) 11 rfl rfl
     have q18 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (priceB q2 q5 + priceB q2 A)
     have q19 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q8 _ 5 _ 11 rfl rfl) _ _ q17 _ _ (@Tropic.spot_intro q8 _ 1 q14 11 rfl rfl) (@Tropic.Op.subRow q8 q14 _)
     have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q15 _ _ q16 _ _ q17 q18) _ q19
     have q26 := Tropic.spot_intro q8 ({ base := 11, env := Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q9) (Tropic.fork q8 1 (fun h => q14) fun h => priceB q2 q5)) (Tropic.fork q8 3 (fun h => priceB q2 A) (Tropic.fork q8 4 (fun h =>
       priceB q2 q5 + priceB q2 A) fun h => Tropic.Op.sub q8 q14 (priceB q2 q5 + priceB q2 A))) }) 5 (Tropic.Op.sub q8 q14 (priceB q2 q5 + priceB q2 A)) 11 rfl rfl
     have q27 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 q14 (priceB q2 q5 + priceB q2 A))) (@Tropic.Op.leSub q8 q14 _) (priceB_mul q2 q5 A)
     have q36 := Tropic.spot_intro q8 ({ base := 11, env := Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q9) (Tropic.fork q8 1 (fun h => q14) fun h => priceB q2 q5)) (Tropic.fork q8 3 (fun h => priceB q2 A) (Tropic.fork q8 4 (fun h =>
       priceB q2 q5 + priceB q2 A) fun h => Tropic.Op.sub q8 q14 (priceB q2 q5 + priceB q2 A))) }) 0 q9 11 rfl rfl
     have q39 := Tropic.spot_intro q8 ({ base := 11, env := Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q9) (Tropic.fork q8 1 (fun h => q14) fun h => priceB q2 q5)) (Tropic.fork q8 3 (fun h => priceB q2 A) (Tropic.fork q8 4 (fun h =>
       priceB q2 q5 + priceB q2 A) fun h => Tropic.Op.sub q8 q14 (priceB q2 q5 + priceB q2 A))) }) 1 q14 11 rfl rfl
     have q40 := Tropic.checked q8 ({ base := 11, env := Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q9) (Tropic.fork q8 1 (fun h => q14) fun h => priceB q2 q5)) (Tropic.fork q8 3 (fun h => priceB q2 A) (Tropic.fork q8 4 (fun h =>
       priceB q2 q5 + priceB q2 A) fun h => Tropic.Op.sub q8 q14 (priceB q2 q5 + priceB q2 A))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))) 11 rfl rfl
     have q42 := fun (q1 : ¬CheapB q2 q6) => have q24 := (fun (q21 : Tropic.Cmp q8 q13 q14 (priceB q2 A)) => have q22 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q8 _ _ _ _ _ q16 q9 _ (@Tropic.spot_intro q8 _ 0 q9 11 rfl rfl) hc
       (@Tropic.Step.cmp_link q8 q13 q14 _ q21 (@Tropic.Step.cmp_z q8 _ q14 q9 q1)) (@Tropic.Mag.rootMark q8 _)) _ (@Tropic.Mag.weak q8 _ _ q13 q14 _ (@Tropic.spot_intro q8 _ 1 q14 11 rfl rfl) _ _ q16 q21 (@Tropic.Step.cmp_z q8 _ q14 q9 q1)
       (@Tropic.Mag.twoMark q8 _)) :); have q23 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q8 _ 0 q9 11 rfl rfl) _ _ (@Tropic.spot_intro q8 _ 1 q14 11 rfl rfl) q1 q11 _ q22 (@Tropic.checked q8 _ _ 11 rfl rfl) :);
       (Tropic.Mag.finish _ _ q23 :) :); have q25 := (Tropic.Lin.plus q8 ({ base := 11, env := Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q9) (Tropic.fork q8 1 (fun h => q14) fun h => priceB q2 q5)) (Tropic.fork q8 3 (fun h =>
       priceB q2 A) (Tropic.fork q8 4 (fun h => priceB q2 q5 + priceB q2 A) fun h => Tropic.Op.sub q8 q14 (priceB q2 q5 + priceB q2 A))) }) true q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2))
       (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 11 1))))) (Tropic.Lin.ofZero _ _ true q14 _ q20) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q16 q24) :); have q32 := (fun (q29 : Tropic.Good q8 true true q14) =>
       have q30 := (Tropic.Step.sign_zero q8 q14 (priceB_nonneg q2 q6) q29 :); (Tropic.Step.cmp_z q8 (Scale.v (Params.d q2)) q14 q9 q1 q30 :) :); have q34 := (fun (q12 : ¬Tropic.Cmp q8 q13 q14 (priceB q2 q5)) =>
       have q28 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q15 q12) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))
       (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q26 q27) :); (Tropic.Lin.finish q8 ({ base := 11, env := Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q9) (Tropic.fork q8 1 (fun h => q14) fun h => priceB q2 q5)) (Tropic.fork q8 3 (fun h =>
       priceB q2 A) (Tropic.fork q8 4 (fun h => priceB q2 q5 + priceB q2 A) fun h => Tropic.Op.sub q8 q14 (priceB q2 q5 + priceB q2 A))) }) true q14 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q8 _ 1 q14 11 rfl rfl)
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Lin.plus _ _ _ _ _ q25 _ q28) 0 (@Tropic.checked q8 _ _ 11 rfl rfl) q32 :) :); have q35 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q34) (@Tropic.Step.cmp_z q8 _ q14 q9 q1) :); have q37 := (Tropic.Mag.weak _ _ _ _ _ _ q15 _ _ q36 cv q35 (Tropic.Mag.rootMark q8 (Scale.v (Params.d q2))) :); have q38 := (Tropic.Mag.plus _ _ _ _ q37 _
       (@Tropic.Mag.weak q8 _ _ q13 q14 _ (@Tropic.spot_intro q8 _ 1 q14 11 rfl rfl) _ _ q15 (Classical.byContradiction q34) (@Tropic.Step.cmp_z q8 _ q14 q9 q1) (@Tropic.Mag.twoMark q8 _)) :);
       have q41 := (Tropic.Mag.forceOut _ _ _ _ _ _ q36 _ _ q39 q1 q11 _ q38 q40 :); (Tropic.Mag.finish _ _ q41 :)
     exact Classical.byContradiction q42)
  rw [ver, ← z.br_mul a.live cv hc]
  change (a.deck _).Budget _ _ (z.br s (z.booked A)) _
  have h : ((a.deck (z.untwist i .canon)).pole (b.deck (z.untwist i .canon))
      (z.br s (z.booked A)) + b.base : z.G.R) ≤ₐ[z.h.v] z.height (z.MM s x y (z.booked A)) := by
    rw [← a.pull_MM b cb]
    exact a.straight.pole_le b.straight _ _
  constructor
  · exact le_rfl
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := z.toPlates
   let q3 := q2.toChassis
   let q4 := q3.toParams
   let q5 := q4.toSettings
   let q6 := Scale.v q5.r
   let q7 := q5.G
   let q8 := booked q4 A
   let q9 := pole (deck a (untwist z i Swatch.canon)) (deck b (untwist z i Swatch.canon)) (br q2 s q8)
   let q10 := Scale.R.val q9
   let q11 := y * Slot.nu s
   let q12 := q4.K0
   let q13 := q12 * Slot.self s
   let q14 := q11 + q13
   let q15 := q14 - Scale.R.val (base b)
   have q17 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q18 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q17 }
   let q19 := Tropic.Step.one q18
   let q20 := floorWide q4
   let q21 := Tropic.Op.sub q18 q20 q19
   let q22 := HB.ell (Slot.I s)
   let q23 := Tropic.Op.sub q18 q19 q22
   let q24 := Slot.mu s / Slot.b s
   let q25 := Tropic.Op.sub q18 (HB.b (Slot.I s)) (HB.a (Slot.I s))
   have q26 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q27 := q10 - q15
   let q28 := max q27 0
   let q29 := Scale.v q7
   let q30 := Scale.R.val (Scale.res q7 q14)
   let q31 := q14 - q30
   let q32 := Scale.R.val (height q3 (MM q2 s x y q8))
   let q33 := Tropic.Step.zero q18
   let q34 : (Tropic.Basis q18) := { base := 31, env := Tropic.fork q18 25 (Tropic.fork q18 12 (Tropic.fork q18 5 (Tropic.fork q18 2 (Tropic.fork q18 0 (fun h => max (x + htB q4 A + credit q4 - y) 0) (Tropic.fork q18 1 (fun h => q19)
                                       fun h => q20)) (Tropic.fork q18 3 (fun h => x) (Tropic.fork q18 4 (fun h => q21) fun h => htB q4 A))) (Tropic.fork q18 8 (Tropic.fork q18 6 (fun h => x + htB q4 A) (Tropic.fork q18 7 (fun h =>
                                       credit q4) fun h => x + htB q4 A + credit q4)) (Tropic.fork q18 10 (Tropic.fork q18 9 (fun h => x + htB q4 A + credit q4 - y) fun h => y) (Tropic.fork q18 11 (fun h => Tropic.Op.sub q18 (max
                                       (x + htB q4 A + credit q4 - y) 0) (x + htB q4 A + credit q4 - y)) fun h => Tropic.Op.sub q18 q20 x)))) (Tropic.fork q18 18 (Tropic.fork q18 15 (Tropic.fork q18 13 (fun h => q23) (Tropic.fork q18 14
                                       (fun h => q22) fun h => Tropic.Op.sub q18 q24 (Slot.nu s))) (Tropic.fork q18 16 (fun h => Slot.nu s) (Tropic.fork q18 17 (fun h => q24) fun h => q25))) (Tropic.fork q18 21 (Tropic.fork q18 19 (fun h =>
                                       HB.a (Slot.I s)) (Tropic.fork q18 20 (fun h => HB.b (Slot.I s)) fun h => 2 * Slot.a s)) (Tropic.fork q18 23 (Tropic.fork q18 22 (fun h => Tropic.Op.sub q18 (HB.b (Slot.I s)) (2 * Slot.a s)) fun h =>
                                       q11) (Tropic.fork q18 24 (fun h => q13) fun h => q14))))) (Tropic.fork q18 38 (Tropic.fork q18 31 (Tropic.fork q18 28 (Tropic.fork q18 26 (fun h => Tropic.Op.sub q18 q19 q12) (Tropic.fork q18 27
     (fun h => q12) fun h => Slot.t s * Slot.nu s / 2)) (Tropic.fork q18 29 (fun h => Slot.t s * Slot.nu s) (Tropic.fork q18 30 (fun h => Tropic.Op.sub q18 (Slot.t s * Slot.nu s / 2) (Slot.self s)) fun h => Slot.self s)))
     (Tropic.fork q18 34 (Tropic.fork q18 32 (fun h => q15) (Tropic.fork q18 33 (fun h => Scale.R.val (base b)) fun h => q27)) (Tropic.fork q18 36 (Tropic.fork q18 35 (fun h => q10) fun h => Tropic.Op.sub q18 q28 q27) (Tropic.fork q18 37
     (fun h => q28) fun h => Scale.v q5.h)))) (Tropic.fork q18 44 (Tropic.fork q18 41 (Tropic.fork q18 39 (fun h => Tropic.Step.cost q18 (Scale.v q5.h)) (Tropic.fork q18 40 (fun h => q29) fun h => Tropic.Step.cost q18 q29))
     (Tropic.fork q18 42 (fun h => q31) (Tropic.fork q18 43 (fun h => Tropic.Op.sub q18 q32 q30) fun h => q30))) (Tropic.fork q18 47 (Tropic.fork q18 45 (fun h => q32) (Tropic.fork q18 46 (fun h => q10 + Scale.R.val (base b)) fun h =>
     Scale.R.val (q9 + base b) - q32)) (Tropic.fork q18 49 (Tropic.fork q18 48 (fun h => Tropic.Op.sub q18 (max (Scale.R.val (q9 + base b) - q32) 0) (Scale.R.val (q9 + base b) - q32)) fun h => max (Scale.R.val (q9 + base b) - q32) 0)
     (Tropic.fork q18 50 (fun h => Tropic.Op.sub q18 q28 q33) fun h => q33))))) }
   have q35 := Tropic.spot_intro q18 q34 5 (htB q4 A) 31 rfl rfl
   have q36 := Tropic.spot_intro q18 q34 6 (x + htB q4 A) 31 rfl rfl
   have q37 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q18 q34 3 x 31 rfl rfl) _ _ q35 _ _ q36 (@Eq.refl (Hy ℝ) (x + htB q4 A))
   have q38 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q18 q34 _ _ q36 _ _ (@Tropic.spot_intro q18 q34 7 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q18 q34 8 _ 31 rfl rfl) rfl)
   have q39 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q37) _ q38
   have q40 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q18 q34 _ _ (@Tropic.spot_intro q18 q34 9 _ 31 rfl rfl) y _ (@Tropic.spot_intro q18 q34 10 y 31 rfl rfl) _ _ (@Tropic.spot_intro q18 q34 8 _ 31 rfl rfl) (@Tropic.Op.subRow q18 _ y)) _
     (@Tropic.Lin.rzNeg q18 q34 _ (@Tropic.Lin.radd q18 q34 _ _ (@Tropic.spot_intro q18 q34 11 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q18 q34 9 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q18 q34 0 _ 31 rfl rfl) (@Tropic.Op.subRow q18 _ _)))
   have q41 := Tropic.Lin.ofZero _ _ true x _ (Tropic.Lin.rzPlus _ _ _ q39 _ q40)
   let q43 := Tropic.Step.two q18
   have q45 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q18 q34 _ (@Tropic.Lin.radd q18 q34 q23 _ (@Tropic.spot_intro q18 q34 13 q23 31 rfl rfl) q22 _ (Tropic.spot_intro q18 q34 14 q22 31 rfl rfl) q19 _
     (@Tropic.spot_intro q18 q34 1 q19 31 rfl rfl) (@Tropic.Op.subRow q18 q19 q22))) _ (@Tropic.Lin.rzNeg q18 q34 _ (@Tropic.Lin.radd q18 q34 q21 _ (@Tropic.spot_intro q18 q34 4 q21 31 rfl rfl) q19 _
     (@Tropic.spot_intro q18 q34 1 q19 31 rfl rfl) q20 _ (@Tropic.spot_intro q18 q34 2 q20 31 rfl rfl) (@Tropic.Op.subRow q18 q20 q19)))
   have q46 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q18 q34 _ _ (@Tropic.spot_intro q18 q34 12 _ 31 rfl rfl) x _ (Tropic.spot_intro q18 q34 3 x 31 rfl rfl) q20 _ (@Tropic.spot_intro q18 q34 2 q20 31 rfl rfl)
     (@Tropic.Op.subRow q18 q20 x)) _ q45
   have q49 := @Iff.mp _ (Tropic.Good q18 true true (Tropic.Op.sub q18 q20 x)) (Tropic.Op.leSub q18 q20 x) (@And.right _ _ (@Tropic.Op.impApp _ _ (@wide z s x i) a))
   have q50 := Tropic.Lin.ofGood _ _ _ q22 _ _ _ (@Tropic.spot_intro q18 q34 12 _ 31 rfl rfl) q49
   have q53 := fun (q51 : ¬Tropic.Good q18 true false q23) => @Iff.mp (q22 < 1) _ (Tropic.Op.ltNot q18 q22 q19) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q18 q19 q22) (@Tropic.Step.sign_cover q18 q23 q51))
   have q54 := Tropic.Lin.ofGood _ _ _ q22 _ _ _ (Tropic.spot_intro q18 q34 13 q23 31 rfl rfl) (Classical.byContradiction q53)
   have q57 := fun (q55 : ¬Tropic.Good q18 true false q21) => @Iff.mp (1 < q20) _ (Tropic.Op.ltNot q18 q19 q20) (@And.left _ _ (@gaps_floorWide q4)) (@Iff.mpr _ _ (@Tropic.Op.leSub q18 q20 q19) (@Tropic.Step.sign_cover q18 q21 q55))
   have q58 := Tropic.Lin.ofGood _ _ _ q22 _ _ _ (Tropic.spot_intro q18 q34 4 q21 31 rfl rfl) (Classical.byContradiction q57)
   have q59 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 13)) q54 (Tropic.Pack.spot (Nat.pow 31 4)) q58
   have q60 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12))) q50 _ q59
   have q62 := fun (q44 : ¬Tropic.Cmp q18 q43 q22 x) => have q47 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q18 q34 3 x 31 rfl rfl) q44 :); have q48 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q22 _ q46)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3))) q47 :); (Tropic.Lin.finish q18 q34 true q22 true (Tropic.Pack.spot (Nat.pow 31 14)) (Tropic.spot_intro q18 q34 14 q22 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.Pack.spot (Nat.pow 31 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                     (Nat.pow 31 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.Pack.spot (Nat.pow 31 14)))
                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.Pack.spot
                                                                     (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                     (Tropic.Pack.spot (Nat.pow 31 12))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.Pack.spot (Nat.pow 31 4))))) (Tropic.Lin.plus _ _ _ _ _ q48 _ q60) 0
                                                                     (@Tropic.checked q18 q34 _ 31 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q18 q33 q22) (@HB.ell_pos _)) :)
   have q65 := fun (q63 : Tropic.Good q18 false false q22) => @Iff.mp (0 < q22) (¬Tropic.Good q18 true true q22) (Tropic.Op.ltNot q18 q33 q22) (HB.ell_pos (Slot.I s)) (Tropic.Step.of_zero q18 q22 true q63)
   have q66 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q62) q65
   have q69 := Tropic.spot_intro q18 q34 16 (Slot.nu s) 31 rfl rfl
   have q71 := Tropic.spot_intro q18 q34 15 (Tropic.Op.sub q18 q24 (Slot.nu s)) 31 rfl rfl
   have q72 := @Iff.mp _ (Tropic.Good q18 true true (Tropic.Op.sub q18 q24 (Slot.nu s))) (Tropic.Op.leSub q18 q24 (Slot.nu s)) (And.left (Slot.nu_bounds s))
   let q76 := Slot.t s * Slot.ell s
   have q79 := fun (q77 : Tropic.Good q18 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q18 true true (Slot.t s)) (Tropic.Op.ltNot q18 q33 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero q18 (Slot.t s) true q77)
   have q80 := Tropic.Step.prod_nz q18 (Slot.t s) q22 q76 rfl q79 q65
   let q82 := Tropic.Op.inv q18 (HB.b (Slot.I s))
   have q84 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q18 q34 _ (@Tropic.Lin.radd q18 q34 q25 _ (Tropic.spot_intro q18 q34 18 q25 31 rfl rfl) _ _ (@Tropic.spot_intro q18 q34 19 _ 31 rfl rfl) _ _
     (@Tropic.spot_intro q18 q34 20 _ 31 rfl rfl) (@Tropic.Op.subRow q18 _ _))) 2
   have q85 := Tropic.spot_intro q18 q34 21 (2 * Slot.a s) 31 rfl rfl
   have q86 := Tropic.spot_intro q18 q34 19 (HB.a (Slot.I s)) 31 rfl rfl
   have q87 := Tropic.Op.scaleMul q18 2 (HB.a (Slot.I s)) (2 * Slot.a s) 1 2 rfl (Tropic.Op.castRow q18 2)
   have q88 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q85 _ _ q86 _ _ q87)
   have q89 := Tropic.Lin.rzPlus _ _ _ q88 _ (@Tropic.Lin.radd q18 q34 _ _ (@Tropic.spot_intro q18 q34 22 _ 31 rfl rfl) _ _ q85 _ _ (@Tropic.spot_intro q18 q34 20 _ 31 rfl rfl) (@Tropic.Op.subRow q18 _ _))
   have q90 := Tropic.Lin.ofZero _ _ true q25 _ (Tropic.Lin.rzPlus _ _ _ q84 _ q89)
   have q91 := Tropic.spot_intro q18 q34 20 (HB.b (Slot.I s)) 31 rfl rfl
   have q92 := Tropic.spot_intro q18 q34 22 (Tropic.Op.sub q18 (HB.b (Slot.I s)) (2 * Slot.a s)) 31 rfl rfl
   have q93 := Tropic.Op.leSub q18 (HB.b (Slot.I s)) (2 * Slot.a s)
   have q94 := @Iff.mp _ (Tropic.Good q18 true true (Tropic.Op.sub q18 (HB.b (Slot.I s)) (2 * Slot.a s))) q93 (b_le s)
   have q97 := Tropic.Op.ltNot q18 (HB.a (Slot.I s)) (HB.b (Slot.I s))
   have q99 := fun (q96 : Tropic.Good q18 true true q25) => Iff.mp q97 (HB.lt (Slot.I s)) (@Iff.mpr _ _ (@Tropic.Op.leSub q18 _ _) q96)
   have q101 := fun (q83 : ¬Tropic.Promo q18 true q25 (HB.b (Slot.I s))) => have q95 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 20))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q91 q83) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 31 22))) (Tropic.Lin.ofGood _ _ _ q25 _ _ _ q92 q94) :); (Tropic.Lin.finish q18 q34 true q25 true (Tropic.Pack.spot (Nat.pow 31 18)) (Tropic.spot_intro q18 q34 18 q25 31 rfl rfl) (Tropic.Pack.plus
                                                                                            (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 18)) (Tropic.Pack.spot
                                                                                            (Nat.pow 31 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 20))))) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                            (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 21)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 19)) 2))))
                                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 22)) (Tropic.Pack.spot (Nat.pow 31 21))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                            (Nat.pow 31 20)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 22)))))
                                                                                            (Tropic.Lin.plus _ _ _ _ _ q90 _ q95) 1 (@Tropic.checked q18 q34 _ 31 rfl rfl) q99 :)
   have q102 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q101)
   have q104 := Tropic.Op.leSub q18 (HB.b (Slot.I s)) (HB.a (Slot.I s))
   have q106 := fun (q103 : Tropic.Good q18 false false q25) => have q105 := (@Iff.mpr _ (Tropic.Good q18 true true q25) q104 (Tropic.Step.of_zero _ _ true q103) :); (Iff.mp q97 (HB.lt (Slot.I s)) q105 :)
   have q108 := fun (q81 : Tropic.Good q18 false false q82) => Tropic.Step.cmp_link _ q43 _ _ q102 q106 (@Iff.mp _ _ (@Tropic.Step.inv_good q18 _ q82 rfl _ _) q81)
   have q111 := fun (q109 : ¬Tropic.Good q18 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q18 true true (Slot.t s)) (Tropic.Op.ltNot q18 q33 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.sign_cover _ _ q109)
   have q114 := fun (q112 : ¬Tropic.Good q18 true false q22) => @Iff.mp (0 < q22) (¬Tropic.Good q18 true true q22) (Tropic.Op.ltNot q18 q33 q22) (HB.ell_pos (Slot.I s)) (Tropic.Step.sign_cover _ _ q112)
   have q115 := Tropic.Step.prod_sign q18 (Slot.t s) q22 q76 rfl false false (Classical.byContradiction q111) (Classical.byContradiction q114)
   have q118 := fun (q116 : ¬Tropic.Good q18 true false q82) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q101) (@Iff.mp _ _ (@Tropic.Step.inv_good q18 _ q82 rfl _ _) (@Tropic.Step.sign_cover q18 q82 q116))
   have q119 := Tropic.Step.prod_sign q18 q76 q82 q24 (Tropic.Op.divRow q18 q76 (HB.b (Slot.I s))) false false q115 (Classical.byContradiction q118)
   have q121 := fun (q75 : Tropic.Good q18 true true q24) => Tropic.Step.prod_nz _ q76 _ q24 (Tropic.Op.divRow q18 q76 (HB.b (Slot.I s))) q80 q108 (Tropic.Step.sign_zero _ _ q119 q75)
   have q123 := fun (q68 : Tropic.Good q18 false false (Slot.nu s)) => have q70 := (Tropic.Lin.ofGood _ _ _ q24 _ _ _ q69 (Tropic.Step.of_zero q18 (Slot.nu s) true q68) :); have q73 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 31 16))) q70 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15))) (Tropic.Lin.ofGood _ _ _ q24 _ _ _ q71 q72) :); have q74 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q18 q34 _ q24 _
     (@Tropic.Lin.radd q18 q34 _ _ (@Tropic.spot_intro q18 q34 15 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q18 q34 16 _ 31 rfl rfl) q24 _ (Tropic.spot_intro q18 q34 17 q24 31 rfl rfl) (@Tropic.Op.subRow q18 q24 _))) _ q73 :);
     (Tropic.Lin.finish q18 q34 true q24 true (Tropic.Pack.spot (Nat.pow 31 17)) (Tropic.spot_intro q18 q34 17 q24 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 15)) (Tropic.Pack.spot
        (Nat.pow 31 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 17)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15))))) q74 0
        (@Tropic.checked q18 q34 _ 31 rfl rfl) q121 :)
   have q124 := And.left (@And.left _ _ (@Tropic.Op.impApp _ _ (@wide z s y i) b))
   have q130 := fun (q125 : ¬Tropic.Good q18 true false (Slot.nu s)) => have q126 := (Tropic.Lin.ofGood _ _ true q24 true _ _ q69 (Tropic.Step.sign_cover _ _ q125) :); have q127 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 31 16))) q126 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15))) (Tropic.Lin.ofGood _ _ _ q24 _ _ _ q71 q72) :); have q128 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q18 q34 _ q24 _
     (@Tropic.Lin.radd q18 q34 _ _ q71 _ _ q69 q24 _ (Tropic.spot_intro q18 q34 17 q24 31 rfl rfl) (@Tropic.Op.subRow q18 q24 _))) _ q127 :);
     (Tropic.Lin.finish q18 q34 true q24 true (Tropic.Pack.spot (Nat.pow 31 17)) (Tropic.spot_intro q18 q34 17 q24 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 15)) (Tropic.Pack.spot
        (Nat.pow 31 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 17)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15))))) q128 0
        (@Tropic.checked q18 q34 _ 31 rfl rfl) q121 :)
   have q131 := Tropic.Step.prod_sign q18 y (Slot.nu s) q11 rfl false false q124 (Classical.byContradiction q130)
   have q133 := Tropic.Lin.ofZero _ _ true q11 _ (@Tropic.Lin.rzNeg q18 q34 _ (@Tropic.Lin.radd q18 q34 q11 _ (Tropic.spot_intro q18 q34 23 q11 31 rfl rfl) q13 _ (@Tropic.spot_intro q18 q34 24 q13 31 rfl rfl) q14 _
     (@Tropic.spot_intro q18 q34 25 q14 31 rfl rfl) rfl))
   have q137 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q18 q34 _ _ (@Tropic.spot_intro q18 q34 26 _ 31 rfl rfl) q12 _ (@Tropic.spot_intro q18 q34 27 q12 31 rfl rfl) q19 _ (@Tropic.spot_intro q18 q34 1 q19 31 rfl rfl)
     (@Tropic.Op.subRow q18 q19 q12)) _ (@Tropic.Lin.rzNeg q18 q34 _ (@Tropic.Lin.radd q18 q34 q23 _ (Tropic.spot_intro q18 q34 13 q23 31 rfl rfl) q22 _ (Tropic.spot_intro q18 q34 14 q22 31 rfl rfl) q19 _
     (@Tropic.spot_intro q18 q34 1 q19 31 rfl rfl) (@Tropic.Op.subRow q18 q19 q22)))
   have q140 := Tropic.spot_intro q18 q34 26 (Tropic.Op.sub q18 q19 q12) 31 rfl rfl
   have q141 := @Iff.mp (1 ≤ q12) (Tropic.Good q18 true true (Tropic.Op.sub q18 q19 q12)) (Tropic.Op.leSub q18 q19 q12) (@And.left _ _ (@Ambient.bound_K0 _))
   have q142 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 26))) (Tropic.Lin.ofGood _ _ _ q22 _ _ _ q140 q141) (Tropic.Pack.spot (Nat.pow 31 13)) q54
   have q144 := fun (q136 : ¬Tropic.Promo q18 true q22 q12) => have q138 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q18 q34 27 q12 31 rfl rfl) q136 :); have q139 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q22 _ q137) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 27))) q138 :);
     (Tropic.Lin.finish q18 q34 true q22 true (Tropic.Pack.spot (Nat.pow 31 14)) (Tropic.spot_intro q18 q34 14 q22 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 31 26)) (Tropic.Pack.spot (Nat.pow 31 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.Pack.spot (Nat.pow 31 14)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 27)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 26))) (Tropic.Pack.spot (Nat.pow 31 13))))
        (Tropic.Lin.plus _ _ _ _ _ q139 _ q142) 0 (@Tropic.checked q18 q34 _ 31 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q18 q33 q22) (HB.ell_pos (Slot.I s))) :)
   have q146 := fun (q135 : ¬Tropic.Good q18 true false q12) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q144) (Tropic.Step.sign_cover _ _ q135)
   have q148 := Tropic.spot_intro q18 q34 31 (Slot.self s) 31 rfl rfl
   have q149 := Tropic.spot_intro q18 q34 28 (Slot.t s * Slot.nu s / 2) 31 rfl rfl
   have q150 := Tropic.spot_intro q18 q34 29 (Slot.t s * Slot.nu s) 31 rfl rfl
   have q151 := Tropic.Op.flipMul q18 (Slot.t s * Slot.nu s) (Tropic.Op.inv q18 2) (Slot.t s * Slot.nu s / 2) (Tropic.Op.divRow q18 (Slot.t s * Slot.nu s) 2)
   have q152 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q18 2)
   have q153 := Tropic.Lin.rscale _ _ _ _ q149 _ _ q150 _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q151 q152)
   have q154 := Tropic.Lin.rzPlus _ _ _ q153 _ (@Tropic.Lin.rzTimes q18 q34 _ (@Tropic.Lin.radd q18 q34 _ _ (@Tropic.spot_intro q18 q34 30 _ 31 rfl rfl) _ _ q148 _ _ q149 (@Tropic.Op.subRow q18 _ _)) 2)
   have q155 := Tropic.Step.prod_sign q18 (Slot.t s) (Slot.nu s) (Slot.t s * Slot.nu s) rfl false false (Classical.byContradiction q111) (Classical.byContradiction q130)
   have q156 := Tropic.Lin.ofGood _ _ _ (Slot.self s) false _ _ q150 q155
   have q157 := Tropic.spot_intro q18 q34 30 (Tropic.Op.sub q18 (Slot.t s * Slot.nu s / 2) (Slot.self s)) 31 rfl rfl
   have q158 := Tropic.Op.leSub q18 (Slot.t s * Slot.nu s / 2) (Slot.self s)
   have q159 := @Iff.mp _ (Tropic.Good q18 true true (Tropic.Op.sub q18 (Slot.t s * Slot.nu s / 2) (Slot.self s))) q158 (@And.left _ _ (@Slot.self_bounds s))
   have q160 := Tropic.Lin.ofGood _ _ _ (Slot.self s) _ _ _ q157 q159
   have q161 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 30))) q160 2
   have q162 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 29)) q156 _ q161
   have q163 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true (Slot.self s) _ q154) _ q162
   have q165 := fun (q147 : ¬Tropic.Good q18 true false (Slot.self s)) => Tropic.Lin.finish q18 q34 true (Slot.self s) false (Tropic.Pack.spot (Nat.pow 31 31)) q148 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 31 28)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 29)) 1))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 30)) (Tropic.Pack.spot
     (Nat.pow 31 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 28)))) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 29)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 30))) 2))) q163 1
     (@Tropic.checked q18 q34 _ 31 rfl rfl) q147
   have q166 := Tropic.Step.prod_sign q18 q12 (Slot.self s) q13 rfl false false (Classical.byContradiction q146) (Classical.byContradiction q165)
   have q167 := fun (q134 : Tropic.Promo q18 false q11 q13) => Tropic.Step.promo_sign _ _ _ _ q134 q166
   have q168 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q18 q34 24 q13 31 rfl rfl) q167
   have q171 := Tropic.spot_intro q18 q34 33 (Scale.R.val (base b)) 31 rfl rfl
   have q172 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q18 q34 32 q15 31 rfl rfl) _ _ q171 _ _ (Tropic.spot_intro q18 q34 25 q14 31 rfl rfl) (Tropic.Op.subRow q18 q14 (Scale.R.val (base b)))
   have q173 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q18 q34 _ (@Tropic.Lin.radd q18 q34 q27 _ (@Tropic.spot_intro q18 q34 34 q27 31 rfl rfl) q15 _ (Tropic.spot_intro q18 q34 32 q15 31 rfl rfl) q10 _
     (@Tropic.spot_intro q18 q34 35 q10 31 rfl rfl) (@Tropic.Op.subRow q18 q10 q15))) _ (@Tropic.Lin.radd q18 q34 _ _ (@Tropic.spot_intro q18 q34 36 _ 31 rfl rfl) q27 _ (@Tropic.spot_intro q18 q34 34 q27 31 rfl rfl) q28 _
     (@Tropic.spot_intro q18 q34 37 q28 31 rfl rfl) (@Tropic.Op.subRow q18 q28 q27))
   have q174 := Tropic.Lin.ofZero _ _ true q14 _ (Tropic.Lin.rzPlus _ _ _ q172 _ q173)
   have q178 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q5)))
   have q179 := @Iff.mp _ (¬Tropic.Cmp q18 q6 (Scale.v q5.h) q19) (@Iff.refl _) (And.left (And.right q178))
   have q180 := @Iff.mp _ (¬Tropic.Cmp q18 (Scale.v q5.u) q5.bar q19) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q5))
   have q181 := Tropic.Step.cmp_link q18 q6 q5.bar q19 (@And.left _ _ q178) (Tropic.Step.cmp_z _ _ _ _ q180)
   have q182 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q18 q34 39 _ 31 rfl rfl) (@Tropic.Mag.rightMark q18 _ q6 _ (@Tropic.Mag.leftMark q18 _ _ q29 (@Tropic.Mag.rootMark q18 _)))
   have q183 := Tropic.Mag.plus _ _ _ _ q182 _ (@Tropic.Mag.weak q18 q34 _ q43 _ _ (@Tropic.spot_intro q18 q34 38 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q18 q34 39 _ 31 rfl rfl) (@Tropic.Step.cost_lb q18 _)
     (@Tropic.Step.cmp_z q18 q6 _ q19 q179) (@Tropic.Mag.twoMark q18 _))
   have q184 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q18 q34 _ _ (@Tropic.Mag.ofOne q18 q34 _ (Tropic.spot_intro q18 q34 1 q19 31 rfl rfl))) _ q183
   have q185 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q18 q34 1 q19 31 rfl rfl) _ _ (@Tropic.spot_intro q18 q34 38 _ 31 rfl rfl) q179 q181 _ q184 (@Tropic.checked q18 q34 _ 31 rfl rfl)
   have q186 := Tropic.spot_intro q18 q34 41 (Tropic.Step.cost q18 q29) 31 rfl rfl
   have q187 := @Iff.mp _ (¬Tropic.Cmp q18 (Scale.v q5.h) q29 q19) (@Iff.refl _) (@And.right _ _ (And.right q178))
   have q188 := Tropic.Mag.twoMark q18 (Tropic.Mag.join q18 (Tropic.Mag.join q18 q6 (Scale.v q5.h)) q29)
   have q189 := Tropic.Mag.weak _ _ _ q43 _ _ (Tropic.spot_intro q18 q34 40 q29 31 rfl rfl) _ _ q186 (Tropic.Step.cost_lb q18 q29) (Tropic.Step.cmp_z _ _ _ _ q187) q188
   have q190 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q18 q34 _ q29 _ (@Tropic.spot_intro q18 q34 41 _ 31 rfl rfl) (@Tropic.Mag.rightMark q18 _ _ q29 (@Tropic.Mag.rootMark q18 _))) _ q189
   have q191 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q18 q34 _ _ (@Tropic.Mag.ofOne q18 q34 _ (Tropic.spot_intro q18 q34 1 q19 31 rfl rfl))) _ q190
   have q192 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q18 q34 1 q19 31 rfl rfl) _ _ (Tropic.spot_intro q18 q34 40 q29 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (And.right q178))) q181 _ q191
     (@Tropic.checked q18 q34 _ 31 rfl rfl)
   have q194 := Tropic.Lin.rzPlus _ _ _ q172 _ (@Tropic.Lin.rzNeg q18 q34 _ (@Tropic.Lin.radd q18 q34 q27 _ (@Tropic.spot_intro q18 q34 34 q27 31 rfl rfl) q15 _ (Tropic.spot_intro q18 q34 32 q15 31 rfl rfl) q10 _
     (Tropic.spot_intro q18 q34 35 q10 31 rfl rfl) (@Tropic.Op.subRow q18 q10 q15)))
   have q195 := Tropic.Lin.rzPlus _ _ _ q194 _ (@Tropic.Lin.rzPlus q18 q34 _ (@Tropic.Lin.radd q18 q34 _ _ (@Tropic.spot_intro q18 q34 36 _ 31 rfl rfl) q27 _ (@Tropic.spot_intro q18 q34 34 q27 31 rfl rfl) q28 _
     (Tropic.spot_intro q18 q34 37 q28 31 rfl rfl) (@Tropic.Op.subRow q18 q28 q27)) _ (@Tropic.Lin.radd q18 q34 _ _ (@Tropic.spot_intro q18 q34 43 _ 31 rfl rfl) q30 _ (@Tropic.spot_intro q18 q34 44 q30 31 rfl rfl) q32 _
     (@Tropic.spot_intro q18 q34 45 q32 31 rfl rfl) (@Tropic.Op.subRow q18 q32 q30)))
   have q196 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q18 q34 _ (@Tropic.Lin.radd q18 q34 q10 _ (Tropic.spot_intro q18 q34 35 q10 31 rfl rfl) _ _ q171 _ _ (@Tropic.spot_intro q18 q34 46 _ 31 rfl rfl) rfl)) _
     (@Tropic.Lin.radd q18 q34 _ _ (@Tropic.spot_intro q18 q34 47 _ 31 rfl rfl) q32 _ (@Tropic.spot_intro q18 q34 45 q32 31 rfl rfl) _ _ (@Tropic.spot_intro q18 q34 46 _ 31 rfl rfl) (@Tropic.Op.subRow q18 _ q32))
   have q197 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q18 q34 _ (@Tropic.Lin.radd q18 q34 _ _ (@Tropic.spot_intro q18 q34 48 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q18 q34 47 _ 31 rfl rfl) _ _
     (@Tropic.spot_intro q18 q34 49 _ 31 rfl rfl) (@Tropic.Op.subRow q18 _ _))) _ (@Tropic.Lin.rzNeg q18 q34 _ (@Tropic.Lin.radd q18 q34 q31 _ (Tropic.spot_intro q18 q34 42 q31 31 rfl rfl) q30 _
     (@Tropic.spot_intro q18 q34 44 q30 31 rfl rfl) q14 _ (Tropic.spot_intro q18 q34 25 q14 31 rfl rfl) (@Tropic.Op.subRow q18 q14 q30)))
   have q198 := Tropic.Lin.rzPlus _ _ _ q195 _ (Tropic.Lin.rzPlus _ _ _ q196 _ q197)
   have q200 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) q33)
   have q201 := Tropic.Lin.ofGood _ _ _ q28 _ _ _ (Tropic.spot_intro q18 q34 51 q33 31 rfl rfl) q200
   have q202 := Tropic.spot_intro q18 q34 50 (Tropic.Op.sub q18 q28 q33) 31 rfl rfl
   have q210 := Tropic.Lin.ofZero _ _ true q28 _ (@Tropic.Lin.rzNeg q18 q34 _ (@Tropic.Lin.radd q18 q34 _ _ q202 q33 _ (Tropic.spot_intro q18 q34 51 q33 31 rfl rfl) q28 _ (Tropic.spot_intro q18 q34 37 q28 31 rfl rfl)
     (@Tropic.Op.subRow q18 q28 q33)))
   have q211 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q33)
   have q212 := Tropic.Lin.ofGood _ _ _ q28 _ _ _ (Tropic.spot_intro q18 q34 51 q33 31 rfl rfl) q211
   have q213 := Tropic.Lin.ofGood _ _ true q28 false _ _ q202 (Tropic.Op.maxY q18 q27 q33)
   have q214 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 51)) q212 (Tropic.Pack.spot (Nat.pow 31 50)) q213
   have q216 := fun (q209 : ¬Tropic.Good q18 true false q28) => Tropic.Lin.finish q18 q34 true q28 false (Tropic.Pack.spot (Nat.pow 31 37)) (Tropic.spot_intro q18 q34 37 q28 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 50)) (Tropic.Pack.spot (Nat.pow 31 51))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 37))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 51)) (Tropic.Pack.spot (Nat.pow 31 50))))
     (Tropic.Lin.plus _ _ _ _ _ q210 _ q214) 0 (@Tropic.checked q18 q34 _ 31 rfl rfl) q209
   have q224 := @Iff.mp _ (Tropic.Good q18 true true (Tropic.Op.sub q18 q32 q30)) (Tropic.Op.leSub q18 q32 q30) (@Iff.mp _ _ (@RTrop.le q7 _ _) (@ht_MM q2 (@price_page _) s x y A (@live z s x i a) (@wide z s x i a)
     (@wide z s y i b) hd ha hw))
   have q225 := Tropic.Lin.ofGood _ _ _ q28 _ _ _ (@Tropic.spot_intro q18 q34 43 _ 31 rfl rfl) q224
   have q229 := Tropic.Mag.rootMark q18 (Tropic.Mag.join q18 (Scale.v q5.h) q6)
   have q232 := Tropic.spot_intro q18 q34 49 (max (Scale.R.val (q9 + base b) - q32) 0) 31 rfl rfl
   have q233 := Tropic.Mag.twoMark q18 (Tropic.Mag.join q18 (Scale.v q5.h) q6)
   have q236 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q18 q34 _ _ (@Tropic.Mag.ofOne q18 q34 _ (Tropic.spot_intro q18 q34 1 q19 31 rfl rfl))) _ (@Tropic.Mag.plus q18 q34 _ _ (@Tropic.Mag.marked q18 q34 _ _ _
     (@Tropic.spot_intro q18 q34 39 _ 31 rfl rfl) (@Tropic.Mag.leftMark q18 _ _ q6 q229)) _ (@Tropic.Mag.weak q18 q34 _ q43 _ _ (@Tropic.spot_intro q18 q34 38 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q18 q34 39 _ 31 rfl rfl)
     (@Tropic.Step.cost_lb q18 _) (@Tropic.Step.cmp_z q18 q6 _ q19 q179) q233))
   have q237 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q18 q34 1 q19 31 rfl rfl) _ _ (@Tropic.spot_intro q18 q34 38 _ 31 rfl rfl) q179 q181 _ q236 (@Tropic.checked q18 q34 _ 31 rfl rfl)
   have q242 := Tropic.Lin.ofGood _ _ true q28 false _ _ (@Tropic.spot_intro q18 q34 48 _ 31 rfl rfl) (@Tropic.Op.maxX q18 _ q33)
   have q248 := Tropic.Mag.rootMark q18 (Tropic.Mag.join q18 (Tropic.Mag.join q18 q6 (Scale.v q5.h)) q29)
   have q249 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q248)
   have q270 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q18 q34 37 q28 31 rfl rfl) (Classical.byContradiction q216)
   have q287 := Tropic.Lin.ofGood _ _ true x false _ _ q35 (htB_nonneg q4 A)
   have q290 := Tropic.Lin.ofGood _ _ true x false _ _ (@Tropic.spot_intro q18 q34 11 _ 31 rfl rfl) (@Tropic.Op.maxX q18 _ q33)
   have q292 := Tropic.Lin.ofGood _ _ true x false _ _ (@Tropic.spot_intro q18 q34 7 _ 31 rfl rfl) (@And.left _ _ (@credit_ok q4))
   have q296 := And.left (@And.left _ _ (@Tropic.Op.impApp _ _ (@wide z s x i) a))
   have q298 := fun (q295 : Tropic.Good q18 true true x) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q62) q65 (Tropic.Step.sign_zero q18 x q296 q295)
   have q302 := @Iff.mp _ (¬Tropic.Cmp q18 (slotCap q4) q20 q19) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap q4)))
   have q303 := Tropic.Mag.strong _ _ (Scale.v q5.sharp) _ _ _ (Tropic.spot_intro q18 q34 1 q19 31 rfl rfl) _ _ (Tropic.spot_intro q18 q34 2 q20 31 rfl rfl) q302 q181
   have q307 := @Iff.mp _ (¬Tropic.Cmp q18 (Scale.v q5.u) q20 q19) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide q4)))
   have q312 := fun (q306 : Tropic.Cmp q18 q43 q20 q22) => have q308 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q18 q34 2 q20 31 rfl rfl) _ _ (Tropic.spot_intro q18 q34 14 q22 31 rfl rfl) q306 (Tropic.Step.cmp_z _ _ _ _ q307)
     (Tropic.Mag.twoMark q18 (slotCap q4)) :); have q309 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q18 q34 _ q43 q22 _ (Tropic.spot_intro q18 q34 14 q22 31 rfl rfl) q12 _ (Tropic.spot_intro q18 q34 27 q12 31 rfl rfl)
     (@Tropic.Step.promo_cmp q18 q22 q12 _ (Classical.byContradiction q144)) q65 (@Tropic.Mag.twoMark q18 _)) _ q308 :); have q310 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q18 q34 _ q43 q12 _
     (Tropic.spot_intro q18 q34 27 q12 31 rfl rfl) q19 _ (Tropic.spot_intro q18 q34 1 q19 31 rfl rfl) (@And.right _ _ (@Ambient.bound_K0 _)) (@Tropic.Step.cmp_link q18 q43 q22 q12 (@Tropic.Step.promo_cmp q18 q22 q12 _
     (Classical.byContradiction q144)) q65) (@Tropic.Mag.twoMark q18 _)) _ q309 :); have q311 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q18 q34 1 q19 31 rfl rfl) _ _ (Tropic.spot_intro q18 q34 2 q20 31 rfl rfl) q302 q181 _ q310
     (@Tropic.checked q18 q34 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q311 :)
   have q313 := Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q18 q34 14 q22 31 rfl rfl) q312
   have q314 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q18 q34 _ q20 _ q45) (Tropic.Pack.spot (Nat.pow 31 14)) q313
   have q317 := Tropic.Lin.ofZero _ _ true q23 _ (@Tropic.Lin.rzNeg q18 q34 _ (@Tropic.Lin.radd q18 q34 q23 _ (Tropic.spot_intro q18 q34 13 q23 31 rfl rfl) q22 _ (Tropic.spot_intro q18 q34 14 q22 31 rfl rfl) q19 _
     (Tropic.spot_intro q18 q34 1 q19 31 rfl rfl) (@Tropic.Op.subRow q18 q19 q22)))
   have q319 := Tropic.Lin.ofGood _ _ _ q23 _ _ _ (Tropic.spot_intro q18 q34 14 q22 31 rfl rfl) (Classical.byContradiction q114)
   have q323 := fun (q321 : Tropic.Good q18 true true q23) => @Iff.mp (q22 < 1) _ (Tropic.Op.ltNot q18 q22 q19) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q18 q19 q22) q321)
   have q325 := fun (q316 : ¬Tropic.Cmp q18 q43 q23 q19) => have q318 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q18 q34 1 q19 31 rfl rfl) q316 :); have q320 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 1))) q318 (Tropic.Pack.spot (Nat.pow 31 14)) q319 :); (Tropic.Lin.finish q18 q34 true q23 true (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.spot_intro q18 q34 13 q23 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.Pack.spot (Nat.pow 31 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))))
                                                                          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.spot (Nat.pow 31 14)))) (Tropic.Lin.plus _ _ _ _ _ q317 _ q320) 0
                                                                          (@Tropic.checked q18 q34 _ 31 rfl rfl) q323 :)
   have q329 := fun (q326 : Tropic.Good q18 false false q23) => have q327 := (@Iff.mpr _ (Tropic.Good q18 true true q23) (Tropic.Op.leSub q18 q19 q22) (Tropic.Step.of_zero _ _ true q326) :);
     (@Iff.mp (q22 < 1) _ (Tropic.Op.ltNot q18 q22 q19) (Slot.ell_lt s) q327 :)
   have q330 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q18 q34 13 q23 31 rfl rfl) _ _ (Tropic.spot_intro q18 q34 1 q19 31 rfl rfl) (Classical.byContradiction q325) q329 (Tropic.Mag.twoMark q18 (slotCap q4))
   have q333 := fun (q315 : Tropic.Cmp q18 q43 q20 q23) => have q331 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q18 q34 _ q43 q20 _ (Tropic.spot_intro q18 q34 2 q20 31 rfl rfl) q23 _ (Tropic.spot_intro q18 q34 13 q23 31 rfl rfl) q315
     (Tropic.Step.cmp_z _ _ _ _ q307) (Tropic.Mag.twoMark q18 (slotCap q4))) _ q330 :); have q332 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q18 q34 1 q19 31 rfl rfl) _ _
     (Tropic.spot_intro q18 q34 2 q20 31 rfl rfl) q302 q181 _ q331 (@Tropic.checked q18 q34 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q332 :)
   have q334 := Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q18 q34 13 q23 31 rfl rfl) q333
   have q338 := fun (q305 : ¬Tropic.Cmp q18 q43 q20 q21) => have q335 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q18 q34 4 q21 31 rfl rfl) q305 :); have q336 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 31 13)) q334 (Tropic.Pack.spot (Nat.pow 31 4)) q335 :); (Tropic.Lin.finish q18 q34 false q20 false (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.spot_intro q18 q34 2 q20 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.Pack.spot (Nat.pow 31 14))) (Tropic.Pack.swap
                                                                         (Tropic.Pack.spot (Nat.pow 31 1))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.Pack.spot (Nat.pow 31 1)))
                                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))))) (Tropic.Pack.spot (Nat.pow 31 14))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.Pack.spot
                                                                         (Nat.pow 31 4)))) (Tropic.Lin.plus _ _ _ _ _ q314 _ q336) 0 (@Tropic.checked q18 q34 _ 31 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q307) :)
   have q339 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q18 q34 2 q20 31 rfl rfl) _ _ (Tropic.spot_intro q18 q34 4 q21 31 rfl rfl) (Classical.byContradiction q338) (Tropic.Step.cmp_z _ _ _ _ q307) (Tropic.Mag.twoMark q18
     (Scale.v q5.sharp))
   have q341 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q18 q34 _ _ (@Tropic.spot_intro q18 q34 12 _ 31 rfl rfl) x _ (Tropic.spot_intro q18 q34 3 x 31 rfl rfl) q20 _ (Tropic.spot_intro q18 q34 2 q20 31 rfl rfl)
     (@Tropic.Op.subRow q18 q20 x)) _ (@Tropic.Lin.rzNeg q18 q34 _ (@Tropic.Lin.radd q18 q34 q21 _ (Tropic.spot_intro q18 q34 4 q21 31 rfl rfl) q19 _ (Tropic.spot_intro q18 q34 1 q19 31 rfl rfl) q20 _
     (Tropic.spot_intro q18 q34 2 q20 31 rfl rfl) (@Tropic.Op.subRow q18 q20 q19)))
   have q344 := fun (q342 : ¬Tropic.Good q18 true false q19) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q342)
   have q345 := Tropic.Lin.ofGood _ _ _ q21 _ _ _ (Tropic.spot_intro q18 q34 1 q19 31 rfl rfl) (Classical.byContradiction q344)
   have q346 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q21 _ q341) (Tropic.Pack.spot (Nat.pow 31 1)) q345
   have q351 := fun (q349 : Tropic.Good q18 true true q21) => @Iff.mp (1 < q20) _ (Tropic.Op.ltNot q18 q19 q20) (@And.left _ _ (@gaps_floorWide q4)) (@Iff.mpr _ _ (@Tropic.Op.leSub q18 q20 q19) q349)
   have q353 := fun (q340 : ¬Tropic.Cmp q18 q43 q21 x) => have q347 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q18 q34 3 x 31 rfl rfl) q340 :); have q348 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 3))) q347 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12))) (@Tropic.Lin.ofGood q18 q34 _ q21 _ _ _ (@Tropic.spot_intro q18 q34 12 _ 31 rfl rfl) q49) :);
     (Tropic.Lin.finish q18 q34 true q21 true (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.spot_intro q18 q34 4 q21 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 31 12)) (Tropic.Pack.spot (Nat.pow 31 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.Pack.spot (Nat.pow 31 1)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))))) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12)))))
        (Tropic.Lin.plus _ _ _ _ _ q346 _ q348) 0 (@Tropic.checked q18 q34 _ 31 rfl rfl) q351 :)
   have q357 := fun (q354 : Tropic.Good q18 false false q21) => have q355 := (@Iff.mpr _ (Tropic.Good q18 true true q21) (Tropic.Op.leSub q18 q20 q19) (Tropic.Step.of_zero _ _ true q354) :);
     (@Iff.mp (1 < q20) _ (Tropic.Op.ltNot q18 q19 q20) (And.left (gaps_floorWide q4)) q355 :)
   have q358 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q18 q34 4 q21 31 rfl rfl) _ _ (Tropic.spot_intro q18 q34 3 x 31 rfl rfl) (Classical.byContradiction q353) q357 (Tropic.Mag.twoMark q18 (Scale.v q5.sharp))
   have q360 := Tropic.spot_intro q18 q34 0 (max (x + htB q4 A + credit q4 - y) 0) 31 rfl rfl
   have q361 := @Iff.mp _ (¬Tropic.Cmp q18 (Scale.v q5.sharp) q19 (max (x + htB q4 A + credit q4 - y) 0)) (@Iff.refl _) hw
   have q362 := Tropic.checked q18 q34 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 31 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 31 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))))))) 31 rfl rfl
   have q364 := fun (q1 : ¬AlmostLE q6 q10 q15) => have q208 := (fun (q207 : ¬Tropic.Cmp q18 q6 q19 q28) => q1 (@Iff.mpr _ _ (@Iff.refl _) q207) :); have q219 := (fun (q206 : Tropic.Good q18 true true q28) =>
     have q217 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q216) q206 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q208) q181 q217 :) :); have q221 := (fun (q199 : ¬Tropic.Good q18 false false
     (Tropic.Op.sub q18 q28 q27)) => have q203 := (Tropic.Step.of_zero _ (Tropic.Op.sub q18 q28 q33) true (Tropic.Op.maxComp q18 q27 q33 q199) :); have q204 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 51))) q201 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 50))) (Tropic.Lin.ofGood _ _ _ q28 _ _ _ q202 q203) :); have q205 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q18 q34 _ q28 _ (@Tropic.Lin.radd q18 q34 _ _
     (@Tropic.spot_intro q18 q34 50 _ 31 rfl rfl) q33 _ (@Tropic.spot_intro q18 q34 51 q33 31 rfl rfl) q28 _ (Tropic.spot_intro q18 q34 37 q28 31 rfl rfl) (@Tropic.Op.subRow q18 q28 q33))) _ q204 :); (Tropic.Lin.finish q18 q34 true q28 true
     (Tropic.Pack.spot (Nat.pow 31 37)) (Tropic.spot_intro q18 q34 37 q28 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 50)) (Tropic.Pack.spot (Nat.pow 31 51))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 31 37)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 51))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 50))))) q205 0 (@Tropic.checked q18 q34 _ 31 rfl rfl) q219 :) :);
     have q222 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q221) :); have q223 := (Tropic.Lin.ofGood _ _ _ q28 _ _ _ (@Tropic.spot_intro q18 q34 36 _ 31 rfl rfl) q222 :); have q226 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 36))) q223 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 43))) q225 :); have q227 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q28 _ q198) _ q226 :);
     have q230 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q18 q34 1 q19 31 rfl rfl) _ _ (Tropic.spot_intro q18 q34 37 q28 31 rfl rfl) (Classical.byContradiction q208) q181 (Tropic.Mag.rightMark _ _ _ _ q229) :);
     have q231 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q208) q181 :); have q239 := (fun (q228 : Tropic.Promo q18 true q28 (max (Scale.R.val (q9 + base b) - q32) 0)) => have q234 := (Tropic.Mag.weak _ _ _ q43 _ _
     (Tropic.spot_intro q18 q34 37 q28 31 rfl rfl) _ _ q232 (Tropic.Step.promo_cmp _ _ _ _ q228) q231 q233 :); have q235 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q18 q34 49 _ 31 rfl rfl) _ _
     (Tropic.spot_intro q18 q34 1 q19 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) h) (@Tropic.Step.cmp_link q18 q43 q28 _ (@Tropic.Step.promo_cmp q18 q28 _ _ q228) (@Tropic.Step.cmp_link q18 q6 q19 q28 (Classical.byContradiction q208) q181)) _
     (Tropic.Mag.plus _ _ _ _ q230 _ q234) (@Tropic.checked q18 q34 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q235 q237) :) :); have q240 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (@Tropic.spot_intro q18 q34 49 _ 31 rfl rfl) q239 :); have q246 := (fun (q193 : ¬Tropic.Promo q18 false q28 q31) => have q241 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q18 q34 42 q31 31 rfl rfl) q193 :);
     have q243 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 48)) q242 (Tropic.Pack.spot (Nat.pow 31 42)) q241 :); have q244 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 49))) q240 _ q243 :);
     (Tropic.Lin.finish q18 q34 true q28 true (Tropic.Pack.spot (Nat.pow 31 37)) (Tropic.spot_intro q18 q34 37 q28 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 32)) (Tropic.Pack.spot (Nat.pow 31 33))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 25)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 34))
     (Tropic.Pack.spot (Nat.pow 31 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 35)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 36)) (Tropic.Pack.spot (Nat.pow 31 34))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 31 37)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 43)) (Tropic.Pack.spot (Nat.pow 31 44))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 45)))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 35)) (Tropic.Pack.spot (Nat.pow 31 33))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 46))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 31 47)) (Tropic.Pack.spot (Nat.pow 31 45))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 46))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 48))
     (Tropic.Pack.spot (Nat.pow 31 47))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 49))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 42)) (Tropic.Pack.spot (Nat.pow 31 44))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 31 25)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 43))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 49))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 48)) (Tropic.Pack.spot (Nat.pow 31 42))))) (Tropic.Lin.plus _ _ _ _ _ q227 _ q244) 0 (@Tropic.checked q18 q34 _ 31 rfl rfl) q219 :) :);
     have q247 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q246) :); have q250 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q18 q34 1 q19 31 rfl rfl) _ _ (Tropic.spot_intro q18 q34 37 q28 31 rfl rfl)
     (Classical.byContradiction q208) q181 q249 :); have q251 := (Tropic.Mag.plus _ _ _ _ q250 _ (@Tropic.Mag.weak q18 q34 _ q43 q28 _ (Tropic.spot_intro q18 q34 37 q28 31 rfl rfl) q31 _
     (Tropic.spot_intro q18 q34 42 q31 31 rfl rfl) q247 q231 q188) :); have q254 := (fun (q177 : ¬Tropic.Cmp q18 q29 q19 q31) => have q252 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q18 q34 42 q31 31 rfl rfl) _ _
     (Tropic.spot_intro q18 q34 1 q19 31 rfl rfl) q177 (Tropic.Step.cmp_link _ q43 _ _ q247 q231) _ q251 (@Tropic.checked q18 q34 _ 31 rfl rfl) :); have q253 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q185 q192) q252 :);
     (Tropic.Mag.finish _ _ q253 :) :); have q256 := (fun (q176 : Tropic.Cmp q18 q29 q14 q19) => @Iff.mp _ (¬Tropic.Cmp q18 q29 q19 q31) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx q7 q14) q176)
     (Classical.byContradiction q254) :); have q261 := (fun (q175 : Tropic.Promo q18 true q14 q10) => have q257 := (Tropic.Step.cmp_link _ q43 _ _ (Tropic.Step.promo_cmp _ _ _ _ q175) (Tropic.Step.cmp_z _ _ _ _ q256) :);
     have q258 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q18 q34 35 q10 31 rfl rfl) _ _ (Tropic.spot_intro q18 q34 1 q19 31 rfl rfl) (@Scale.R.mod q7 q9) q257 (Tropic.Mag.rootMark q18 q29) :);
     have q259 := (Tropic.Mag.weak _ _ _ q43 _ _ (Tropic.spot_intro q18 q34 25 q14 31 rfl rfl) _ _ (Tropic.spot_intro q18 q34 35 q10 31 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q175) (Tropic.Step.cmp_z _ _ _ _ q256)
     (Tropic.Mag.twoMark q18 q29) :); have q260 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q18 q34 1 q19 31 rfl rfl) _ _ (Tropic.spot_intro q18 q34 25 q14 31 rfl rfl) q256 q181 _ (Tropic.Mag.plus _ _ _ _ q258 _ q259)
     (@Tropic.checked q18 q34 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q260 :) :); have q262 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q18 q34 35 q10 31 rfl rfl) q261 :); have q263 := (Tropic.Lin.plus _ _ _ _ _ q174
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 35))) q262 :); have q269 := (fun (q264 : Tropic.Promo q18 true q14 (Scale.R.val (base b))) => have q265 := (Tropic.Step.cmp_link _ q43 _ _ (Tropic.Step.promo_cmp _ _ _ _ q264)
     (Tropic.Step.cmp_z _ _ _ _ q256) :); have q266 := (Tropic.Mag.weak _ _ _ _ _ _ q171 _ _ (Tropic.spot_intro q18 q34 1 q19 31 rfl rfl) (@Scale.R.mod q7 (base b)) q265 (Tropic.Mag.rootMark q18 q29) :);
     have q267 := (Tropic.Mag.weak _ _ _ q43 _ _ (Tropic.spot_intro q18 q34 25 q14 31 rfl rfl) _ _ q171 (Tropic.Step.promo_cmp _ _ _ _ q264) (Tropic.Step.cmp_z _ _ _ _ q256) (Tropic.Mag.twoMark q18 q29) :);
     have q268 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q18 q34 1 q19 31 rfl rfl) _ _ (Tropic.spot_intro q18 q34 25 q14 31 rfl rfl) q256 q181 _ (Tropic.Mag.plus _ _ _ _ q266 _ q267) (@Tropic.checked q18 q34 _ 31 rfl rfl) :);
     (Tropic.Mag.finish _ _ q268 :) :); have q271 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 37)) q270 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 36))) (@Tropic.Lin.ofGood q18 q34 _ q14 _ _ _
     (@Tropic.spot_intro q18 q34 36 _ 31 rfl rfl) q222) :); have q272 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 33))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q171 q269) _ q271 :); have q274 := (fun
     (q170 : ¬Tropic.Good q18 true true q14) => Tropic.Lin.finish q18 q34 true q14 true (Tropic.Pack.spot (Nat.pow 31 25)) (Tropic.spot_intro q18 q34 25 q14 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 32)) (Tropic.Pack.spot (Nat.pow 31 33))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 25)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 31 34)) (Tropic.Pack.spot (Nat.pow 31 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 35))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 36)) (Tropic.Pack.spot (Nat.pow 31 34))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 31 37)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 35)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 33))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 37))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 36)))))) (Tropic.Lin.plus _ _ _ _ _ q263 _ q272) 0 (@Tropic.checked q18 q34 _ 31 rfl rfl) q170 :); have q276 := (fun (q169 : Tropic.Promo q18 true q11 q14) =>
     Tropic.Step.promo_sign _ _ _ _ q169 (Classical.byContradiction q274) :); have q277 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q18 q34 25 q14 31 rfl rfl) q276 :); have q278 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 31 24)) q168 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 25))) q277 :); have q280 := (fun (q132 : ¬Tropic.Good q18 true true q11) => Tropic.Lin.finish q18 q34 true q11 true (Tropic.Pack.spot (Nat.pow 31 23))
     (Tropic.spot_intro q18 q34 23 q11 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 23)) (Tropic.Pack.spot (Nat.pow 31 24))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 25))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 24)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 25))))) (Tropic.Lin.plus _ _ _ _ _ q133 _ q278) 0 (@Tropic.checked q18 q34 _ 31 rfl rfl) q132 :);
     have q281 := (Tropic.Step.sign_zero _ _ q131 (Classical.byContradiction q280) :); have q283 := (fun (q67 : ¬Tropic.Good q18 false false y) => Tropic.Step.prod_nz q18 y (Slot.nu s) q11 rfl q67 q123 q281 :); have q285 := (fun
     (q42 : Tropic.Cmp q18 q43 x y) => Tropic.Step.cmp_link _ _ _ _ q42 q66 (Classical.byContradiction q283) :); have q286 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q18 q34 10 y 31 rfl rfl) q285 :);
     have q288 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10))) q286 (Tropic.Pack.spot (Nat.pow 31 5)) q287 :); have q300 := (fun (q16 : ¬Tropic.Promo q18 true x (max (x + htB q4 A + credit q4 - y) 0)) =>
     have q289 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q18 q34 0 _ 31 rfl rfl) q16 :); have q291 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))) q289 (Tropic.Pack.spot
     (Nat.pow 31 11)) q290 :); have q293 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 7)) q292 _ q291 :); have q294 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q41 _ q288) _ q293 :);
     (Tropic.Lin.finish q18 q34 true x true (Tropic.Pack.spot (Nat.pow 31 3)) (@Tropic.spot_intro q18 _ 3 x 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 6))
     (Tropic.Pack.spot (Nat.pow 31 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 9)) (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 31 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 11)) (Tropic.Pack.spot (Nat.pow 31 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))))))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.spot (Nat.pow 31 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))) (Tropic.Pack.spot
     (Nat.pow 31 11))))) q294 0 (@Tropic.checked q18 q34 _ 31 rfl rfl) q298 :) :); have q301 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q300) :); have q304 := (Tropic.Mag.plus _ _ _ _ q303 _
     (@Tropic.Mag.weak q18 q34 _ q43 x _ (Tropic.spot_intro q18 q34 3 x 31 rfl rfl) _ _ (@Tropic.spot_intro q18 q34 0 _ 31 rfl rfl) q301 q66 (@Tropic.Mag.twoMark q18 _)) :); have q359 := (Tropic.Mag.plus _ _ _ _ q304 _
     (Tropic.Mag.plus _ _ _ _ q339 _ q358) :); have q363 := (Tropic.Mag.forceOut _ _ _ _ _ _ q360 _ _ (Tropic.spot_intro q18 q34 1 q19 31 rfl rfl) q361 (Tropic.Step.cmp_link _ q43 _ _ q301 q66) _ q359 q362 :); (Tropic.Mag.finish _ _ q363 :)
   exact Classical.byContradiction q364)


set_option maxHeartbeats 4000000 in
/-- Transfer the booked bound back, using the volume difference. -/
theorem dyad_pole (hd : z.Dyad s) (ha : z.OkB A) (hc : z.CheapB A)
    (hw : x + z.htB A ≤ₐ[z.sharp.v] y) :
    (a.deck (z.untwist i .canon)).Budget z.r
      (b.deck (z.advance (z.untwist i .canon))) (z.br s A) (z.tax s) := by
  have c : z.Ticket s (y + z.credit) i := ⟨a.live, by (set_option backward.isDefEq.respectTransparency false in
                                                       let q2 := z.toParams
                                                       let q3 := credit q2
                                                       let q4 := y + q3
                                                       have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                       let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                       let q7 := floorWide q2
                                                       let q8 := Tropic.Op.sub q6 q7 q4
                                                       let q9 := Tropic.Step.one q6
                                                       let q10 : (Tropic.Basis q6) := { base := 13, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => y) fun h => q3) (Tropic.fork q6 2 (fun h => q4) fun h => q8))
                                                                                          (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q7) fun h => Tropic.Op.sub q6 q7 y) (Tropic.fork q6 6 (fun h => Tropic.Op.sub q6 q7 q9) fun h => q9)) }
                                                       have q11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q10 3 q8 13 rfl rfl) _ _ (Tropic.spot_intro q6 q10 2 q4 13 rfl rfl) _ _ (Tropic.spot_intro q6 q10 4 q7 13 rfl rfl)
                                                         (Tropic.Op.subRow q6 q7 q4)
                                                       have q12 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q6 q10 5 _ 13 rfl rfl) _ _ (Tropic.spot_intro q6 q10 0 y 13 rfl rfl) _ _ (Tropic.spot_intro q6 q10 4 q7 13 rfl rfl)
                                                         (Tropic.Op.subRow q6 q7 y)
                                                       have q13 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q11) _ q12
                                                       have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q10 0 y 13 rfl rfl) _ _ (Tropic.spot_intro q6 q10 1 q3 13 rfl rfl) _ _ (Tropic.spot_intro q6 q10 2 q4 13 rfl rfl) rfl
                                                       have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ q13
                                                       have q16 := Tropic.Lin.ofGood _ _ true q8 false _ _ (Tropic.spot_intro q6 q10 1 q3 13 rfl rfl) (@And.left _ _ (@credit_ok q2))
                                                       have q17 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q7 y)) (Tropic.Op.leSub q6 q7 y) (@And.right _ _ (@Tropic.Op.impApp _ _ (@wide z s y i) b))
                                                       have q18 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (@Tropic.spot_intro q6 q10 5 _ 13 rfl rfl) q17
                                                       have q19 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 1)) q16 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) q18
                                                       have q20 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q15) _ q19
                                                       have q24 := Tropic.Lin.ofGood _ _ true y false _ _ (Tropic.spot_intro q6 q10 1 q3 13 rfl rfl) (@And.left _ _ (@credit_ok q2))
                                                       let q30 := Tropic.Step.two q6
                                                       have q31 := Tropic.Lin.rzPlus _ _ _ q12 _ (@Tropic.Lin.rzNeg q6 q10 _ (@Tropic.Lin.radd q6 q10 _ _ (@Tropic.spot_intro q6 q10 6 _ 13 rfl rfl) q9 _
                                                         (Tropic.spot_intro q6 q10 7 q9 13 rfl rfl) q7 _ (Tropic.spot_intro q6 q10 4 q7 13 rfl rfl) (@Tropic.Op.subRow q6 q7 q9)))
                                                       have q36 := fun (q34 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q7 q9)) => @Iff.mp (1 < q7) _ (Tropic.Op.ltNot q6 q9 q7) (@And.left _ _ (@gaps_floorWide q2)) (@Iff.mpr _ _
                                                         (@Tropic.Op.leSub q6 q7 q9) (@Tropic.Step.sign_cover q6 _ q34))
                                                       have q37 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (@Tropic.spot_intro q6 q10 6 _ 13 rfl rfl) (Classical.byContradiction q36)
                                                       have q38 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (@Tropic.Lin.ofGood q6 q10 _ q9 _ _ _ (@Tropic.spot_intro q6 q10 5 _ 13 rfl rfl) q17)
                                                         (Tropic.Pack.spot (Nat.pow 13 6)) q37
                                                       have q40 := fun (q29 : ¬Tropic.Cmp q6 q30 q9 y) => have q32 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q10 0 y 13 rfl rfl) q29 :);
                                                         have q33 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q31) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) q32 :);
                                                         (Tropic.Lin.finish q6 q10 true q9 true (Tropic.Pack.spot (Nat.pow 13 7)) (Tropic.spot_intro q6 q10 7 q9 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.swap
                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))))) (Tropic.Pack.swap
                                                            (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.spot (Nat.pow 13 6))))
                                                            (Tropic.Lin.plus _ _ _ _ _ q33 _ q38) 0 (@Tropic.checked q6 q10 _ 13 rfl rfl) (Tropic.Step.pos_one q6) :)
                                                       let q41 := q2.toSettings
                                                       have q42 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q41.h) (Scale.v q41.G) q9) (@Iff.refl _) (@And.left _ _ (@Settings.on_h _))
                                                       have q43 := Tropic.Step.cmp_link q6 (Scale.v q41.sharp) (Scale.v q41.G) q9 (@And.right _ _ (@And.right _ _ (@Settings.on_G _))) (Tropic.Step.cmp_z _ _ _ _ q42)
                                                       have q44 := And.left (@And.left _ _ (@Tropic.Op.impApp _ _ (@wide z s y i) b))
                                                       have q46 := fun (q28 : Tropic.Good q6 true true y) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q40) q43 (Tropic.Step.sign_zero q6 y q44 q28)
                                                       have q48 := fun (q23 : ¬Tropic.Promo q6 true y q4) => have q25 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q10 2 q4 13 rfl rfl) q23 :);
                                                         have q26 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 1)) q24 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))) q25 :); have q27 := (Tropic.Lin.plus _ _ _ _ _
                                                         (@Tropic.Lin.ofZero q6 q10 _ y _ (Tropic.Lin.rzNeg _ _ _ q14)) _ q26 :);
                                                         (Tropic.Lin.finish q6 q10 true y true (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.spot_intro q6 q10 0 y 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                            (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) q27 0 (@Tropic.checked q6 q10 _ 13 rfl rfl) q46 :)
                                                       have q50 := fun (q22 : ¬Tropic.Good q6 true false q4) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q48) (Tropic.Step.sign_cover _ _ q22)
                                                       let q52 := Params.d q2
                                                       have q55 := And.right (@And.left _ _ (@Tropic.Op.impApp _ _ (@wide z s y i) b))
                                                       have q56 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q40) q43
                                                       have q57 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q10 0 y 13 rfl rfl) _ _ (Tropic.spot_intro q6 q10 7 q9 13 rfl rfl) q55 q56 (@Tropic.Mag.rootMark q6 _)
                                                       have q65 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q48)
                                                       have q68 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q48)
                                                       have q73 := fun (q51 : ¬Tropic.Cmp q6 (Scale.v q52) q4 q9) => have q60 := (fun (q54 : Tropic.Cmp q6 q30 q4 y) => have q58 := (Tropic.Mag.plus _ _ _ _ q57 _
                                                         (@Tropic.Mag.weak q6 q10 _ q30 q4 _ (Tropic.spot_intro q6 q10 2 q4 13 rfl rfl) y _ (Tropic.spot_intro q6 q10 0 y 13 rfl rfl) q54 (@Tropic.Step.cmp_link q6 q30 y q4
                                                         (@Tropic.Step.promo_cmp q6 y q4 _ (Classical.byContradiction q48)) q56) (@Tropic.Mag.twoMark q6 _)) :); have q59 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                         (Tropic.spot_intro q6 q10 7 q9 13 rfl rfl) _ _ (Tropic.spot_intro q6 q10 2 q4 13 rfl rfl) q51 q43 _ q58 (@Tropic.checked q6 q10 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q59 :) :);
                                                         have q61 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q10 0 y 13 rfl rfl) q60 :); have q67 := (fun (q53 : ¬Tropic.Cmp q6 q30 q4 q3) =>
                                                         have q62 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q10 1 q3 13 rfl rfl) q53 :); have q63 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 13 0))) q61 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))) q62 :); have q64 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q10 _ q4 _ q14) _ q63 :);
                                                         (Tropic.Lin.finish q6 q10 true q4 true (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.spot_intro q6 q10 2 q4 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                         (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))) q64 0 (@Tropic.checked q6 q10 _ 13 rfl rfl) q65 :) :); have q69 := (Tropic.Step.cmp_link _ _ _ _
                                                         (Classical.byContradiction q67) (Tropic.Step.cmp_link _ q30 _ _ q68 q56) :); have q70 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q10 1 q3 13 rfl rfl) _ _
                                                         (Tropic.spot_intro q6 q10 7 q9 13 rfl rfl) (@And.right _ _ (@credit_ok q2)) q69 (@Tropic.Mag.rootMark q6 _) :); have q71 := (Tropic.Mag.plus _ _ _ _ q70 _
                                                         (@Tropic.Mag.weak q6 q10 _ q30 q4 _ (Tropic.spot_intro q6 q10 2 q4 13 rfl rfl) q3 _ (Tropic.spot_intro q6 q10 1 q3 13 rfl rfl) (Classical.byContradiction q67)
                                                         (Tropic.Step.cmp_link _ q30 _ _ q68 q56) (@Tropic.Mag.twoMark q6 _)) :); have q72 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q10 7 q9 13 rfl rfl) _ _
                                                         (Tropic.spot_intro q6 q10 2 q4 13 rfl rfl) q51 q43 _ q71 (@Tropic.checked q6 q10 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q72 :)
                                                       have q74 := @And.intro (0 ≤ q4) (Scale.Mod q52 q4) (Classical.byContradiction q50) (Classical.byContradiction q73)
                                                       have q78 := fun (q1 : ¬Wide q2 q4) => have q76 := (fun (q21 : Tropic.Good q6 true true q8) => have q75 := (@And.intro (Width q2 q4) _ q74 (@Iff.mpr _ _
                                                         (@Tropic.Op.leSub q6 q7 q4) q21) :); (q1 q75 :) :); (Tropic.Lin.finish q6 q10 true q8 true (Tropic.Pack.spot (Nat.pow 13 3)) (@Tropic.spot_intro _ _ 3 _ 13 rfl rfl) (Tropic.Pack.plus
                                                                                                                (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot
                                                                                                                (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                (Nat.pow 13 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 0)))
                                                                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap
                                                                                                                (Tropic.Pack.spot (Nat.pow 13 5))))) q20 0 (@Tropic.checked q6 q10 _ 13 rfl rfl) q76 :)
                                                       exact Classical.byContradiction q78),a.seat⟩
  have hm := z.worn_canon.untwist b.seat
  have g := b.arrow_ver c (z.worn_advance hm) hm
    (show z.OK z.bank from z.ok_natMat _) (by (set_option backward.isDefEq.respectTransparency false in
                                               let q2 := z.toParams
                                               let q3 := q2.toSettings
                                               let q4 := Scale.v q3.sharp
                                               let q5 := y + Params.ht q2 (bank q2)
                                               let q6 := y + credit q2
                                               have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                               let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                               let q9 := q5 - q6
                                               let q10 := max q9 0
                                               let q11 := Tropic.Op.sub q8 q10 (Tropic.Step.zero q8)
                                               let q12 : (Tropic.Basis q8) := { base := 23, env := Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => y) fun h => Params.ht q2 (bank q2)) (Tropic.fork q8 2 (fun h => q5)
                                                                                  (Tropic.fork q8 3 (fun h => credit q2) fun h => q6))) (Tropic.fork q8 7 (Tropic.fork q8 5 (fun h => q9) (Tropic.fork q8 6 (fun h => Tropic.Op.sub q8 q10 q9)
                                                 fun h => q10)) (Tropic.fork q8 8 (fun h => q11) (Tropic.fork q8 9 (fun h => Tropic.Step.zero q8) fun h => Tropic.Op.sub q8 (Params.ht q2 (bank q2)) (credit q2)))) }
                                               have q13 := Tropic.spot_intro q8 q12 3 (credit q2) 23 rfl rfl
                                               have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q12 0 y 23 rfl rfl) _ _ q13 _ _ (Tropic.spot_intro q8 q12 4 q6 23 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q6)
                                               have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q12 5 q9 23 rfl rfl) _ _ (Tropic.spot_intro q8 q12 4 q6 23 rfl rfl) _ _ (Tropic.spot_intro q8 q12 2 q5 23 rfl rfl)
                                                 (Tropic.Op.subRow q8 q5 q6)
                                               have q16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ (Tropic.Lin.rzNeg _ _ _ q15)
                                               have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q12 0 y 23 rfl rfl) _ _ (@Tropic.spot_intro q8 q12 1 _ 23 rfl rfl) _ _ (Tropic.spot_intro q8 q12 2 q5 23 rfl rfl) rfl
                                               have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q12 _ (@Tropic.Lin.radd q8 q12 q11 _ (@Tropic.spot_intro q8 q12 8 q11 23 rfl rfl) _ _ (@Tropic.spot_intro q8 q12 9 _ 23 rfl rfl) q10 _
                                                 (@Tropic.spot_intro q8 q12 7 q10 23 rfl rfl) (@Tropic.Op.subRow q8 q10 _))) _ (@Tropic.Lin.radd q8 q12 _ _ (@Tropic.spot_intro q8 q12 10 _ 23 rfl rfl) _ _ q13 _ _
                                                 (@Tropic.spot_intro q8 q12 1 _ 23 rfl rfl) (@Tropic.Op.subRow q8 _ _))
                                               have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q12 _ _ (@Tropic.spot_intro q8 q12 6 _ 23 rfl rfl) q9 _ (Tropic.spot_intro q8 q12 5 q9 23 rfl rfl) q10 _
                                                 (@Tropic.spot_intro q8 q12 7 q10 23 rfl rfl) (@Tropic.Op.subRow q8 q10 q9)) _ q18
                                               have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q17 _ q16) _ q19
                                               have q21 := Tropic.spot_intro q8 q12 9 (Tropic.Step.zero q8) 23 rfl rfl
                                               have q22 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q8)
                                               have q23 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ q21 (Tropic.Step.of_zero _ _ false q22)
                                               have q24 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q20) (Tropic.Pack.spot (Nat.pow 23 9)) q23
                                               let q31 := Tropic.Step.one q8
                                               let q33 := q3.bar
                                               have q34 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q3.u) q33 q31) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                               have q35 := Tropic.Step.cmp_link q8 (Scale.v q3.r) q33 q31 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q34)
                                               have q41 := Tropic.spot_intro q8 q12 10 (Tropic.Op.sub q8 (Params.ht q2 (bank q2)) (credit q2)) 23 rfl rfl
                                               have q42 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 (Params.ht q2 (bank q2)) (credit q2))) (@Tropic.Op.leSub q8 _ _) (bank_ht q2)
                                               have q52 := fun (q1 : ¬AlmostLE q4 q5 q6) => have q32 := (fun (q30 : ¬Tropic.Cmp q8 q4 q31 q10) => q1 (@Iff.mpr _ _ (@Iff.refl _) q30) :); have q36 := (Tropic.Step.cmp_link _ _ _ _
                                                 (Classical.byContradiction q32) q35 :); have q38 := (fun (q25 : ¬Tropic.Good q8 false false (Tropic.Op.sub q8 q10 q9)) => have q26 := (Tropic.Op.maxComp q8 q9 (Tropic.Step.zero q8) q25 :);
                                                 have q27 := (Tropic.Lin.ofGood _ _ false q10 true _ _ (Tropic.spot_intro q8 q12 8 q11 23 rfl rfl) q26 :); have q28 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 23 9))) (Tropic.Lin.ofGood _ _ false q10 true _ _ q21 rfl) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) q27 :); have q29 := (Tropic.Lin.plus _ _ _ _ _
                                                 (@Tropic.Lin.ofZero q8 q12 _ q10 _ (@Tropic.Lin.radd q8 q12 q11 _ (@Tropic.spot_intro q8 q12 8 q11 23 rfl rfl) _ _ q21 q10 _ (Tropic.spot_intro q8 q12 7 q10 23 rfl rfl)
                                                 (@Tropic.Op.subRow q8 q10 _))) _ q28 :); (Tropic.Lin.finish q8 q12 false q10 true (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.spot_intro q8 q12 7 q10 23 rfl rfl) (Tropic.Pack.plus
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.plus
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))))) q29 0 (@Tropic.checked q8 q12 _ 23 rfl rfl) q36 :) :);
                                                 have q39 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q38) :); have q40 := (Tropic.Lin.ofGood _ _ _ q11 _ _ _ (@Tropic.spot_intro q8 q12 6 _ 23 rfl rfl) q39 :);
                                                 have q43 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) q40 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))
                                                 (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q41 q42) :); have q50 := (fun (q44 : Tropic.Good q8 true true q11) => have q45 := (Tropic.Step.sign_zero _ q11 (Tropic.Op.maxY q8 q9
                                                 (Tropic.Step.zero q8)) q44 :); have q46 := (Tropic.Lin.ofGood _ _ false q10 true _ _ (Tropic.spot_intro q8 q12 8 q11 23 rfl rfl) q45 :); have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                 (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Lin.ofGood _ _ false q10 true _ _ q21 rfl) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) q46 :); have q48 := (Tropic.Lin.plus _ _ _ _ _
                                                 (@Tropic.Lin.ofZero q8 q12 _ q10 _ (@Tropic.Lin.radd q8 q12 q11 _ (Tropic.spot_intro q8 q12 8 q11 23 rfl rfl) _ _ q21 q10 _ (Tropic.spot_intro q8 q12 7 q10 23 rfl rfl)
                                                 (@Tropic.Op.subRow q8 q10 _))) _ q47 :); (Tropic.Lin.finish q8 q12 false q10 true (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.spot_intro q8 q12 7 q10 23 rfl rfl) (Tropic.Pack.plus
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.plus
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))))) q48 0 (@Tropic.checked q8 q12 _ 23 rfl rfl) q36 :) :);
                                                 (Tropic.Lin.finish q8 q12 true q11 true (Tropic.Pack.spot (Nat.pow 23 8)) (@Tropic.spot_intro _ _ 8 _ 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus
                                                    (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))))
                                                    (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))))))
                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))
                                                    (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 23 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))))))
                                                    (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))))
                                                    (Tropic.Lin.plus _ _ _ _ _ q24 _ q43) 0 (@Tropic.checked q8 q12 _ 23 rfl rfl) q50 :)
                                               exact Classical.byContradiction q52))
    (fun p hp => z.bank_flies _ _ _ hp)
  have full := z.ver_full a.live z.bank_cheap z.bank_full
  have left : ((z.ver s z.bank).inv full).comp (z.ver s z.bank) = Hom.id _ := by
    ext; simp
  have h := ((g.budget le_rfl).inverse _ (by ext; simp) left).comp
    (a.booked_pole c hd ha hc (by (set_option backward.isDefEq.respectTransparency false in
                                   let q2 := z.toParams
                                   let q3 := q2.toSettings
                                   let q4 := Scale.v q3.sharp
                                   let q5 := x + htB q2 A
                                   let q6 := credit q2
                                   let q7 := q5 + q6
                                   let q8 := y + q6
                                   have q10 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                   let q11 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q10 }
                                   let q12 := q7 - q8
                                   let q13 := max q12 0
                                   let q14 := Tropic.Op.sub q11 q13 (Tropic.Step.zero q11)
                                   let q15 := Tropic.Step.one q11
                                   let q16 : (Tropic.Basis q11) := { base := 27, env := Tropic.fork q11 6 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => max (q5 - y) 0) (Tropic.fork q11 1 (fun h => q15) fun h => q13)) (Tropic.fork q11 4
                                                                       (Tropic.fork q11 3 (fun h => q14) fun h => q5) (Tropic.fork q11 5 (fun h => q6) fun h => q7))) (Tropic.fork q11 9 (Tropic.fork q11 7 (fun h => y) (Tropic.fork q11 8
                                     (fun h => q8) fun h => q12)) (Tropic.fork q11 11 (Tropic.fork q11 10 (fun h => Tropic.Op.sub q11 q13 q12) fun h => Tropic.Step.zero q11) (Tropic.fork q11 12 (fun h => q5 - y) fun h => Tropic.Op.sub q11
                                     (max (q5 - y) 0) (q5 - y)))) }
                                   have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q16 7 y 27 rfl rfl) _ _ (Tropic.spot_intro q11 q16 5 q6 27 rfl rfl) _ _ (Tropic.spot_intro q11 q16 8 q8 27 rfl rfl) (@Eq.refl (NSA.Obj.El
                                     (fixed ℝ)) q8)
                                   have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q16 9 q12 27 rfl rfl) _ _ (Tropic.spot_intro q11 q16 8 q8 27 rfl rfl) _ _ (Tropic.spot_intro q11 q16 6 q7 27 rfl rfl) (Tropic.Op.subRow q11 q7 q8)
                                   have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q17) _ (Tropic.Lin.rzNeg _ _ _ q18)
                                   have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q11 _ q5 _ (@Tropic.spot_intro q11 _ 4 q5 27 rfl rfl) q6 _ (@Tropic.spot_intro q11 _ 5 q6 27 rfl rfl) q7 _
                                     (@Tropic.spot_intro q11 _ 6 q7 27 rfl rfl) rfl) _ q19
                                   have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q11 q16 _ _ (@Tropic.spot_intro q11 q16 10 _ 27 rfl rfl) q12 _ (Tropic.spot_intro q11 q16 9 q12 27 rfl rfl) q13 _
                                     (@Tropic.spot_intro q11 q16 2 q13 27 rfl rfl) (@Tropic.Op.subRow q11 q13 q12)) _ (@Tropic.Lin.rzNeg q11 q16 _ (@Tropic.Lin.radd q11 q16 q14 _ (@Tropic.spot_intro q11 q16 3 q14 27 rfl rfl) _ _
                                     (@Tropic.spot_intro q11 q16 11 _ 27 rfl rfl) q13 _ (@Tropic.spot_intro q11 q16 2 q13 27 rfl rfl) (@Tropic.Op.subRow q11 q13 _)))
                                   have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q11 q16 _ _ (@Tropic.spot_intro q11 q16 12 _ 27 rfl rfl) y _ (Tropic.spot_intro q11 q16 7 y 27 rfl rfl) q5 _
                                     (@Tropic.spot_intro q11 q16 4 q5 27 rfl rfl) (@Tropic.Op.subRow q11 q5 y)) _ (@Tropic.Lin.rzNeg q11 q16 _ (@Tropic.Lin.radd q11 q16 _ _ (@Tropic.spot_intro q11 q16 13 _ 27 rfl rfl) _ _
                                     (@Tropic.spot_intro q11 q16 12 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q11 q16 0 _ 27 rfl rfl) (@Tropic.Op.subRow q11 _ _)))
                                   have q23 := Tropic.Lin.rzPlus _ _ _ q20 _ (Tropic.Lin.rzPlus _ _ _ q21 _ q22)
                                   have q24 := Tropic.spot_intro q11 q16 11 (Tropic.Step.zero q11) 27 rfl rfl
                                   have q25 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q11)
                                   have q26 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ q24 (Tropic.Step.of_zero _ _ false q25)
                                   have q27 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q14 _ q23) (Tropic.Pack.spot (Nat.pow 27 11)) q26
                                   have q29 := Tropic.Lin.ofZero _ _ false q13 _ (@Tropic.Lin.rzNeg q11 q16 _ (@Tropic.Lin.radd q11 q16 q14 _ (@Tropic.spot_intro q11 q16 3 q14 27 rfl rfl) _ _ q24 q13 _
                                     (Tropic.spot_intro q11 q16 2 q13 27 rfl rfl) (@Tropic.Op.subRow q11 q13 _)))
                                   have q30 := Tropic.Lin.ofGood _ _ false q13 false _ _ q24 rfl
                                   let q36 := q3.bar
                                   have q37 := @Iff.mp _ (¬Tropic.Cmp q11 (Scale.v q3.u) q36 q15) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                   have q38 := Tropic.Step.cmp_link q11 (Scale.v q3.r) q36 q15 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q37)
                                   have q45 := Tropic.Lin.ofGood _ _ true q14 false _ _ (@Tropic.spot_intro q11 q16 13 _ 27 rfl rfl) (@Tropic.Op.maxX q11 _ _)
                                   let q60 := Tropic.Step.two q11
                                   have q65 := Tropic.checked q11 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 11)))
                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 3)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                     (Nat.pow 27 2)) 1))) 27 rfl rfl
                                   have q70 := Tropic.spot_intro q11 q16 0 (max (q5 - y) 0) 27 rfl rfl
                                   have q71 := @Iff.mp _ (¬Tropic.Cmp q11 q4 q15 (max (q5 - y) 0)) (@Iff.refl _) hw
                                   have q72 := Tropic.checked q11 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                     (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 27 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))))) 27 rfl rfl
                                   have q74 := fun (q1 : ¬AlmostLE q4 q7 q8) => have q35 := (fun (q34 : ¬Tropic.Cmp q11 q4 q15 q13) => q1 (@Iff.mpr _ _ (@Iff.refl _) q34) :); have q39 := (Tropic.Step.cmp_link _ _ _ _
                                     (Classical.byContradiction q35) q38 :); have q41 := (fun (q28 : ¬Tropic.Good q11 false false (Tropic.Op.sub q11 q13 q12)) => have q31 := (Tropic.Op.maxComp q11 q12 (Tropic.Step.zero q11) q28 :);
                                     have q32 := (Tropic.Lin.ofGood _ _ false q13 false _ _ (Tropic.spot_intro q11 q16 3 q14 27 rfl rfl) q31 :); have q33 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 11)) q30 (Tropic.Pack.spot
                                     (Nat.pow 27 3)) q32 :); (Tropic.Lin.finish q11 q16 false q13 false (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.spot_intro q11 q16 2 q13 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11))
                                     (Tropic.Pack.spot (Nat.pow 27 3)))) (Tropic.Lin.plus _ _ _ _ _ q29 _ q33) 0 (@Tropic.checked q11 q16 _ 27 rfl rfl) q39 :) :); have q42 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q41) :);
                                     have q43 := (Tropic.Lin.ofGood _ _ _ q14 _ _ _ (@Tropic.spot_intro q11 q16 10 _ 27 rfl rfl) q42 :); have q53 := (fun (q48 : Tropic.Good q11 true true q14) => have q49 := (Tropic.Step.sign_zero _ q14
                                     (Tropic.Op.maxY q11 q12 (Tropic.Step.zero q11)) q48 :); have q50 := (Tropic.Lin.ofGood _ _ false q13 false _ _ (Tropic.spot_intro q11 q16 3 q14 27 rfl rfl) q49 :); have q51 := (Tropic.Lin.plus _ _ _ _
                                     (Tropic.Pack.spot (Nat.pow 27 11)) q30 (Tropic.Pack.spot (Nat.pow 27 3)) q50 :); (Tropic.Lin.finish q11 q16 false q13 false (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.spot_intro q11 q16 2 q13 27 rfl rfl)
                                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))))
                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 3)))) (Tropic.Lin.plus _ _ _ _ _ q29 _ q51) 0 (@Tropic.checked q11 q16 _ 27 rfl rfl) q39 :) :); have q55 := (fun
                                     (q9 : ¬Tropic.Promo q11 true q14 (max (q5 - y) 0)) => have q44 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q11 q16 0 _ 27 rfl rfl) q9 :); have q46 := (Tropic.Lin.plus _ _ _ _
                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))) q44 (Tropic.Pack.spot (Nat.pow 27 13)) q45 :); have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 27 10))) q43 _ q46 :); (Tropic.Lin.finish q11 q16 true q14 true (Tropic.Pack.spot (Nat.pow 27 3)) (@Tropic.spot_intro q11 _ 3 q14 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))))
                                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))))
                                     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))))))) (Tropic.Pack.plus
                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.swap
                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                     (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.Pack.spot (Nat.pow 27 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))))))) (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.plus (Tropic.Pack.swap
                                     (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))) (Tropic.Pack.spot (Nat.pow 27 13))))) (Tropic.Lin.plus _ _ _ _ _ q27 _ q47) 0
                                     (@Tropic.checked q11 q16 _ 27 rfl rfl) q53 :) :); have q56 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q55) :); have q59 := (fun (q57 : Tropic.Good q11 false false q14) =>
                                     Tropic.Lin.finish q11 q16 false q13 false (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.spot_intro q11 q16 2 q13 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                     (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot
                                     (Nat.pow 27 3)))) (@Tropic.Lin.plus q11 q16 _ q13 _ q29 _ (@Tropic.Lin.plus q11 q16 _ q13 _ q30 _ (@Tropic.Lin.ofGood q11 q16 _ q13 _ q14 _ (Tropic.spot_intro q11 q16 3 q14 27 rfl rfl) q57))) 0
                                     (@Tropic.checked q11 q16 _ 27 rfl rfl) q39 :); have q61 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q16 1 q15 27 rfl rfl) _ _ (Tropic.spot_intro q11 q16 2 q13 27 rfl rfl)
                                     (Classical.byContradiction q35) q38 (Tropic.Mag.rootMark q11 q4) :); have q67 := (fun (q62 : ¬Tropic.Cmp q11 q60 q13 q14) => have q63 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                     (Tropic.spot_intro q11 q16 3 q14 27 rfl rfl) q62 :); have q64 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 11)) q30 (Tropic.Pack.spot (Nat.pow 27 3)) q63 :);
                                     (Tropic.Lin.finish q11 q16 false q13 false (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.spot_intro q11 q16 2 q13 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                     (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot
                                     (Nat.pow 27 3)))) (Tropic.Lin.plus _ _ _ _ _ q29 _ q64) 0 q65 q39 :) :); have q68 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q16 2 q13 27 rfl rfl) _ _
                                     (Tropic.spot_intro q11 q16 3 q14 27 rfl rfl) (Classical.byContradiction q67) q39 (Tropic.Mag.twoMark q11 q4) :); have q69 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q11 q16 q4 q60 q14 _
                                     (Tropic.spot_intro q11 q16 3 q14 27 rfl rfl) _ _ (@Tropic.spot_intro q11 q16 0 _ 27 rfl rfl) q56 q59 (@Tropic.Mag.twoMark q11 q4)) _ q68 :); have q73 := (Tropic.Mag.forceOut _ _ _ _ _ _ q70 _ _
                                     (Tropic.spot_intro q11 q16 1 q15 27 rfl rfl) q71 (Tropic.Step.cmp_link _ q60 _ _ q56 q59) _ (Tropic.Mag.plus _ _ _ _ q61 _ q69) q72 :); (Tropic.Mag.finish _ _ q73 :)
                                   exact Classical.byContradiction q74)))
  rw [← Hom.comp_assoc,left,Hom.id_comp,← base,add_mul] at h
  exact h.relax (by (set_option backward.isDefEq.respectTransparency false in
                     let q2 := z.toParams
                     let q3 := q2.toSettings
                     let q4 := Settings.roof q3
                     let q5 := Scale.v q4.r
                     let q6 := credit q2 * Slot.nu s
                     let q7 := Scale.R.val (Bundle.vol (deck b (advance z (untwist z i Swatch.canon))))
                     let q8 := y * Slot.nu s + q6 + q2.K0 * Slot.self s - Scale.R.val (base c) + (0 + (Scale.R.val (base c) - q7))
                     have q10 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                     let q11 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q10 }
                     let q12 := q8 - tax z s
                     let q13 := max q12 0
                     let q14 := Tropic.Op.sub q11 q13 (Tropic.Step.zero q11)
                     let q15 := Tropic.Step.one q11
                     let q16 : (Tropic.Basis q11) := { base := 59, env := Tropic.fork q11 13 (Tropic.fork q11 6 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => max (-(Slot.mu s * Slot.nu s) - Scale.R.val (rent b)) 0) (Tropic.fork q11 1
                                                         (fun h => q15) fun h => q13)) (Tropic.fork q11 4 (Tropic.fork q11 3 (fun h => q14) fun h => y * Slot.nu s) (Tropic.fork q11 5 (fun h => q6) fun h => y * Slot.nu s + q6)))
                                                         (Tropic.fork q11 9 (Tropic.fork q11 7 (fun h => q2.K0 * Slot.self s) (Tropic.fork q11 8 (fun h => y * Slot.nu s + q6 + q2.K0 * Slot.self s) fun h =>
                                                         y * Slot.nu s + q6 + q2.K0 * Slot.self s - Scale.R.val (base c))) (Tropic.fork q11 11 (Tropic.fork q11 10 (fun h => Scale.R.val (base c)) fun h => Scale.R.val (base c) - q7)
                                                         (Tropic.fork q11 12 (fun h => q7) fun h => Tropic.Step.zero q11)))) (Tropic.fork q11 20 (Tropic.fork q11 16 (Tropic.fork q11 14 (fun h => 0 + (Scale.R.val (base c) - q7))
                       (Tropic.fork q11 15 (fun h => q8) fun h => q12)) (Tropic.fork q11 18 (Tropic.fork q11 17 (fun h => (q2.K0 + 2) * Slot.self s) fun h => Tropic.Op.sub q11 q13 q12) (Tropic.fork q11 19 (fun h => Scale.R.val (rent b))
                       fun h => Scale.R.val (rent b) + y * Slot.nu s))) (Tropic.fork q11 24 (Tropic.fork q11 22 (Tropic.fork q11 21 (fun h => Scale.R.val (rent b) + y * Slot.nu s + q6) fun h => q7 - (Scale.R.val
                       (rent b) + y * Slot.nu s + q6)) (Tropic.fork q11 23 (fun h => -(Slot.mu s * Slot.nu s)) fun h => Slot.mu s * Slot.nu s)) (Tropic.fork q11 26 (Tropic.fork q11 25 (fun h => -(Slot.mu s * Slot.nu s) - Scale.R.val
                       (rent b)) fun h => Tropic.Op.sub q11 (max (-(Slot.mu s * Slot.nu s) - Scale.R.val (rent b)) 0) (-(Slot.mu s * Slot.nu s) - Scale.R.val (rent b))) (Tropic.fork q11 27 (fun h =>
                       q2.K0 * Slot.self s + Slot.mu s * Slot.nu s) fun h => Tropic.Op.sub q11 (q2.K0 * Slot.self s + Slot.mu s * Slot.nu s) ((q2.K0 + 2) * Slot.self s))))) }
                     have q17 := Tropic.spot_intro q11 q16 9 (y * Slot.nu s + q6 + q2.K0 * Slot.self s - Scale.R.val (base c)) 59 rfl rfl
                     have q18 := Tropic.spot_intro q11 q16 10 (Scale.R.val (base c)) 59 rfl rfl
                     have q19 := Tropic.spot_intro q11 q16 8 (y * Slot.nu s + q6 + q2.K0 * Slot.self s) 59 rfl rfl
                     have q20 := Tropic.Op.subRow q11 (y * Slot.nu s + q6 + q2.K0 * Slot.self s) (Scale.R.val (base c))
                     have q21 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q17 _ _ q18 _ _ q19 q20)
                     have q22 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q11 q16 _ _ (@Tropic.spot_intro q11 q16 11 _ 59 rfl rfl) q7 _ (@Tropic.spot_intro q11 q16 12 q7 59 rfl rfl) _ _ q18 (@Tropic.Op.subRow q11 _ q7))
                     have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q11 _ _ (@Tropic.Lin.radd q11 _ _ _ (@Tropic.spot_intro q11 _ 4 _ 59 rfl rfl) q6 _ (@Tropic.spot_intro q11 _ 5 q6 59 rfl rfl) _ _
                       (@Tropic.spot_intro q11 _ 6 _ 59 rfl rfl) rfl) _ (@Tropic.Lin.radd q11 _ _ _ (@Tropic.spot_intro q11 _ 6 _ 59 rfl rfl) _ _ (@Tropic.spot_intro q11 _ 7 _ 59 rfl rfl) _ _
                       (@Tropic.spot_intro q11 _ 8 _ 59 rfl rfl) rfl)) _ (Tropic.Lin.rzPlus _ _ _ q21 _ q22)
                     have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q16 _ (@Tropic.Lin.radd q11 q16 q12 _ (@Tropic.spot_intro q11 q16 16 q12 59 rfl rfl) _ _ (@Tropic.spot_intro q11 q16 17 _ 59 rfl rfl) q8 _
                       (@Tropic.spot_intro q11 q16 15 q8 59 rfl rfl) (@Tropic.Op.subRow q11 q8 _))) _ (@Tropic.Lin.radd q11 q16 _ _ (@Tropic.spot_intro q11 q16 18 _ 59 rfl rfl) q12 _ (@Tropic.spot_intro q11 q16 16 q12 59 rfl rfl) q13 _
                       (@Tropic.spot_intro q11 q16 2 q13 59 rfl rfl) (@Tropic.Op.subRow q11 q13 q12))
                     have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q11 q16 _ (@Tropic.Lin.radd q11 q16 _ _ (@Tropic.spot_intro q11 q16 13 _ 59 rfl rfl) _ _ (@Tropic.spot_intro q11 q16 11 _ 59 rfl rfl) _ _
                       (@Tropic.spot_intro q11 q16 14 _ 59 rfl rfl) rfl) _ (@Tropic.Lin.radd q11 q16 _ _ q17 _ _ (@Tropic.spot_intro q11 q16 14 _ 59 rfl rfl) q8 _ (@Tropic.spot_intro q11 q16 15 q8 59 rfl rfl) rfl)) _ q24
                     have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q16 _ (@Tropic.Lin.radd q11 q16 q14 _ (@Tropic.spot_intro q11 q16 3 q14 59 rfl rfl) _ _ (@Tropic.spot_intro q11 q16 13 _ 59 rfl rfl) q13 _
                       (@Tropic.spot_intro q11 q16 2 q13 59 rfl rfl) (@Tropic.Op.subRow q11 q13 _))) _ (@Tropic.Lin.rzNeg q11 q16 _ (@Tropic.Lin.radd q11 q16 _ _ (@Tropic.spot_intro q11 q16 19 _ 59 rfl rfl) _ _
                       (@Tropic.spot_intro q11 q16 4 _ 59 rfl rfl) _ _ (@Tropic.spot_intro q11 q16 20 _ 59 rfl rfl) rfl))
                     have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q16 _ (@Tropic.Lin.radd q11 q16 _ _ (@Tropic.spot_intro q11 q16 20 _ 59 rfl rfl) q6 _ (@Tropic.spot_intro q11 q16 5 q6 59 rfl rfl) _ _
                       (@Tropic.spot_intro q11 q16 21 _ 59 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q11 q16 _ (@Tropic.Lin.radd q11 q16 _ _ (@Tropic.spot_intro q11 q16 22 _ 59 rfl rfl) _ _ (@Tropic.spot_intro q11 q16 21 _ 59 rfl rfl) q7 _
                       (@Tropic.spot_intro q11 q16 12 q7 59 rfl rfl) (@Tropic.Op.subRow q11 q7 _)))
                     have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q16 _ (@Tropic.Lin.radd q11 q16 _ _ (@Tropic.spot_intro q11 q16 7 _ 59 rfl rfl) _ _ (@Tropic.spot_intro q11 q16 24 _ 59 rfl rfl) _ _
                       (@Tropic.spot_intro q11 q16 27 _ 59 rfl rfl) rfl)) _ (@Tropic.Lin.radd q11 q16 _ _ (@Tropic.spot_intro q11 q16 28 _ 59 rfl rfl) _ _ (@Tropic.spot_intro q11 q16 17 _ 59 rfl rfl) _ _
                       (@Tropic.spot_intro q11 q16 27 _ 59 rfl rfl) (@Tropic.Op.subRow q11 _ _))
                     have q29 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q16 _ (@Tropic.Lin.radd q11 q16 _ _ (@Tropic.spot_intro q11 q16 26 _ 59 rfl rfl) _ _ (@Tropic.spot_intro q11 q16 25 _ 59 rfl rfl) _ _
                       (@Tropic.spot_intro q11 q16 0 _ 59 rfl rfl) (@Tropic.Op.subRow q11 _ _))) _ q28
                     have q30 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q11 q16 _ (@Tropic.Lin.radd q11 q16 _ _ (@Tropic.spot_intro q11 q16 23 _ 59 rfl rfl) _ _ (@Tropic.spot_intro q11 q16 24 _ 59 rfl rfl) _ _
                       (@Tropic.spot_intro q11 q16 13 _ 59 rfl rfl) (@Tropic.Op.negRow q11 _)) _ (@Tropic.Lin.radd q11 q16 _ _ (@Tropic.spot_intro q11 q16 25 _ 59 rfl rfl) _ _ (@Tropic.spot_intro q11 q16 19 _ 59 rfl rfl) _ _
                       (@Tropic.spot_intro q11 q16 23 _ 59 rfl rfl) (@Tropic.Op.subRow q11 _ _))) _ q29
                     have q31 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q26 _ q27) _ q30
                     have q32 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q23 _ q25) _ q31
                     have q33 := Tropic.spot_intro q11 q16 13 (Tropic.Step.zero q11) 59 rfl rfl
                     have q34 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q11)
                     have q35 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ q33 (Tropic.Step.of_zero _ _ false q34)
                     have q37 := Tropic.Lin.ofZero _ _ false q13 _ (@Tropic.Lin.rzNeg q11 q16 _ (@Tropic.Lin.radd q11 q16 q14 _ (@Tropic.spot_intro q11 q16 3 q14 59 rfl rfl) _ _ q33 q13 _ (Tropic.spot_intro q11 q16 2 q13 59 rfl rfl)
                       (@Tropic.Op.subRow q11 q13 _)))
                     have q38 := Tropic.Lin.ofGood _ _ false q13 false _ _ q33 rfl
                     have q44 := @Iff.mp _ (¬Tropic.Cmp q11 (Scale.v q4.h) (Scale.v q3.G) q15) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q3))
                     have q45 := Tropic.Step.cmp_link q11 (Scale.v q3.sharp) (Scale.v q3.G) q15 (@And.right _ _ (@Settings.on_sharp q3)) (Tropic.Step.cmp_z _ _ _ _ q44)
                     let q57 := Tropic.Step.two q11
                     have q63 := Tropic.checked q11 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 3)) (Tropic.Pack.spot (Nat.pow 59 13))) (Tropic.Pack.swap
                       (Tropic.Pack.spot (Nat.pow 59 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 13)) (Tropic.Pack.spot (Nat.pow 59 3)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 59 2)) 1))) 59 rfl rfl
                     have q72 := Tropic.Lin.ofGood _ _ true q14 false _ _ (@Tropic.spot_intro q11 q16 26 _ 59 rfl rfl) (@Tropic.Op.maxX q11 _ _)
                     have q73 := Tropic.spot_intro q11 q16 28 (Tropic.Op.sub q11 (q2.K0 * Slot.self s + Slot.mu s * Slot.nu s) ((q2.K0 + 2) * Slot.self s)) 59 rfl rfl
                     have q74 := @Iff.mp (q2.K0 * Slot.self s + Slot.mu s * Slot.nu s ≤ tax z s) (Tropic.Good q11 true true (Tropic.Op.sub q11 (q2.K0 * Slot.self s + Slot.mu s * Slot.nu s) ((q2.K0 + 2) * Slot.self s)))
                       (@Tropic.Op.leSub q11 _ _) (tax_covers z s)
                     have q75 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 59 26)) q72 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 28))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q73 q74)
                     have q87 := Tropic.spot_intro q11 q16 0 (max (-(Slot.mu s * Slot.nu s) - Scale.R.val (rent b)) 0) 59 rfl rfl
                     have q88 := @Iff.mp _ (¬Tropic.Cmp q11 q5 q15 (max (-(Slot.mu s * Slot.nu s) - Scale.R.val (rent b)) 0)) (@Iff.refl _) (rent_lower b)
                     have q89 := Tropic.checked q11 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                       (Nat.pow 59 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 3)))) (Tropic.Pack.plus
                       (Tropic.Pack.spot (Nat.pow 59 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 2))))))) 59 rfl rfl
                     have q91 := fun (q1 : ¬AlmostLE q5 q8 (tax z s)) => have q43 := (fun (q42 : ¬Tropic.Cmp q11 q5 q15 q13) => q1 (@Iff.mpr _ _ (@Iff.refl _) q42) :); have q46 := (Tropic.Step.cmp_link _ _ _ _
                       (Classical.byContradiction q43) q45 :); have q48 := (fun (q36 : ¬Tropic.Good q11 false false (Tropic.Op.sub q11 q13 q12)) => have q39 := (Tropic.Op.maxComp q11 q12 (Tropic.Step.zero q11) q36 :);
                       have q40 := (Tropic.Lin.ofGood _ _ false q13 false _ _ (Tropic.spot_intro q11 q16 3 q14 59 rfl rfl) q39 :); have q41 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 59 13)) q38 (Tropic.Pack.spot
                       (Nat.pow 59 3)) q40 :); (Tropic.Lin.finish q11 q16 false q13 false (Tropic.Pack.spot (Nat.pow 59 2)) (Tropic.spot_intro q11 q16 2 q13 59 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                       (Tropic.Pack.spot (Nat.pow 59 3)) (Tropic.Pack.spot (Nat.pow 59 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 13)) (Tropic.Pack.spot (Nat.pow 59 3))))
                       (Tropic.Lin.plus _ _ _ _ _ q37 _ q41) 0 (@Tropic.checked q11 q16 _ 59 rfl rfl) q46 :) :); have q49 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q48) :); have q50 := (Tropic.Lin.ofGood _ _ _ q14 _ _ _
                       (@Tropic.spot_intro q11 q16 18 _ 59 rfl rfl) q49 :); have q51 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 59 13)) q35 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 18))) q50 :);
                       have q52 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q14 _ q32) _ q51 :); have q56 := (fun (q54 : Tropic.Good q11 false false q14) => Tropic.Lin.finish q11 q16 false q13 false (Tropic.Pack.spot
                       (Nat.pow 59 2)) (Tropic.spot_intro q11 q16 2 q13 59 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 3)) (Tropic.Pack.spot (Nat.pow 59 13)))
                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 13)) (Tropic.Pack.spot (Nat.pow 59 3)))) (@Tropic.Lin.plus q11 q16 _ q13 _ q37 _
                       (@Tropic.Lin.plus q11 q16 _ q13 _ q38 _ (@Tropic.Lin.ofGood q11 q16 _ q13 _ q14 _ (Tropic.spot_intro q11 q16 3 q14 59 rfl rfl) q54))) 0 (@Tropic.checked q11 q16 _ 59 rfl rfl) q46 :);
                       have q59 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q16 1 q15 59 rfl rfl) _ _ (Tropic.spot_intro q11 q16 2 q13 59 rfl rfl) (Classical.byContradiction q43) q45 (Tropic.Mag.rootMark q11 q5) :);
                       have q65 := (fun (q60 : ¬Tropic.Cmp q11 q57 q13 q14) => have q61 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q11 q16 3 q14 59 rfl rfl) q60 :); have q62 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                       (Nat.pow 59 13)) q38 (Tropic.Pack.spot (Nat.pow 59 3)) q61 :); (Tropic.Lin.finish q11 q16 false q13 false (Tropic.Pack.spot (Nat.pow 59 2)) (Tropic.spot_intro q11 q16 2 q13 59 rfl rfl) (Tropic.Pack.plus
                       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 3)) (Tropic.Pack.spot (Nat.pow 59 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 2))))) (Tropic.Pack.plus (Tropic.Pack.spot
                       (Nat.pow 59 13)) (Tropic.Pack.spot (Nat.pow 59 3)))) (Tropic.Lin.plus _ _ _ _ _ q37 _ q62) 0 q63 q46 :) :); have q66 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q16 2 q13 59 rfl rfl) _ _
                       (Tropic.spot_intro q11 q16 3 q14 59 rfl rfl) (Classical.byContradiction q65) q46 (Tropic.Mag.twoMark q11 q5) :); have q69 := (fun (q53 : Tropic.Promo q11 false q14 (q7 - (Scale.R.val
                       (rent b) + y * Slot.nu s + q6))) => have q58 := (Tropic.Step.cmp_link _ q57 _ _ (@Tropic.Step.promo_cmp q11 q14 _ _ q53) q56 :); have q67 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q11 q16 q5 q57 q14 _
                       (Tropic.spot_intro q11 q16 3 q14 59 rfl rfl) _ _ (@Tropic.spot_intro q11 q16 22 _ 59 rfl rfl) (@Tropic.Step.promo_cmp q11 q14 _ _ q53) q56 (@Tropic.Mag.twoMark q11 q5)) _ q66 :);
                       have q68 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q11 q16 22 _ 59 rfl rfl) _ _ (Tropic.spot_intro q11 q16 1 q15 59 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@advance_vol z s y i b)) q58 _
                       (Tropic.Mag.plus _ _ _ _ q59 _ q67) (@Tropic.checked q11 q16 _ 59 rfl rfl) :); (Tropic.Mag.finish _ _ q68 :) :); have q70 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q11 q16 22 _ 59 rfl rfl) q69 :);
                       have q82 := (fun (q77 : Tropic.Good q11 true true q14) => have q78 := (Tropic.Step.sign_zero _ q14 (Tropic.Op.maxY q11 q12 (Tropic.Step.zero q11)) q77 :); have q79 := (Tropic.Lin.ofGood _ _ false q13 false _ _
                       (Tropic.spot_intro q11 q16 3 q14 59 rfl rfl) q78 :); have q80 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 59 13)) q38 (Tropic.Pack.spot (Nat.pow 59 3)) q79 :); (Tropic.Lin.finish q11 q16 false q13 false
                       (Tropic.Pack.spot (Nat.pow 59 2)) (Tropic.spot_intro q11 q16 2 q13 59 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 3)) (Tropic.Pack.spot
                       (Nat.pow 59 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 13)) (Tropic.Pack.spot (Nat.pow 59 3)))) (Tropic.Lin.plus _ _ _ _ _ q37 _ q80) 0 q63 q46 :) :);
                       have q84 := (fun (q9 : ¬Tropic.Promo q11 true q14 (max (-(Slot.mu s * Slot.nu s) - Scale.R.val (rent b)) 0)) => have q71 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 59 22)) q70 (Tropic.Pack.swap
                       (Tropic.Pack.spot (Nat.pow 59 0))) (@Tropic.Lin.ofNotPromo q11 q16 q14 _ _ _ (@Tropic.spot_intro q11 q16 0 _ 59 rfl rfl) q9) :); have q76 := (Tropic.Lin.plus _ _ _ _ _ q52 _ (Tropic.Lin.plus _ _ _ _ _ q71 _ q75) :);
                       (Tropic.Lin.finish q11 q16 true q14 true (Tropic.Pack.spot (Nat.pow 59 3)) (@Tropic.spot_intro q11 _ 3 q14 59 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 4)) (Tropic.Pack.spot (Nat.pow 59 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 6)))) (Tropic.Pack.plus (Tropic.Pack.plus
                       (Tropic.Pack.spot (Nat.pow 59 6)) (Tropic.Pack.spot (Nat.pow 59 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                       (Nat.pow 59 9)) (Tropic.Pack.spot (Nat.pow 59 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 8))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 11)) (Tropic.Pack.spot
                       (Nat.pow 59 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 10))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 13)) (Tropic.Pack.spot
                       (Nat.pow 59 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 14)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 9)) (Tropic.Pack.spot (Nat.pow 59 14))) (Tropic.Pack.swap (Tropic.Pack.spot
                       (Nat.pow 59 15))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 16)) (Tropic.Pack.spot (Nat.pow 59 17))) (Tropic.Pack.swap (Tropic.Pack.spot
                       (Nat.pow 59 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 18)) (Tropic.Pack.spot (Nat.pow 59 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 2))))))) (Tropic.Pack.plus
                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 3)) (Tropic.Pack.spot (Nat.pow 59 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 2)))))
                       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 19)) (Tropic.Pack.spot (Nat.pow 59 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 20)))))) (Tropic.Pack.plus (Tropic.Pack.swap
                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 20)) (Tropic.Pack.spot (Nat.pow 59 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 21))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                       (Tropic.Pack.spot (Nat.pow 59 22)) (Tropic.Pack.spot (Nat.pow 59 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 12))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                       (Tropic.Pack.spot (Nat.pow 59 23)) (Tropic.Pack.spot (Nat.pow 59 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 13)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 25)) (Tropic.Pack.spot
                       (Nat.pow 59 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 23))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 26)) (Tropic.Pack.spot (Nat.pow 59 25)))
                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 7)) (Tropic.Pack.spot (Nat.pow 59 24))) (Tropic.Pack.swap
                       (Tropic.Pack.spot (Nat.pow 59 27))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 28)) (Tropic.Pack.spot (Nat.pow 59 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 27)))))))))
                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 18))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 22)) (Tropic.Pack.swap (Tropic.Pack.spot
                       (Nat.pow 59 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 26)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 28)))))) q76 0 (@Tropic.checked q11 q16 _ 59 rfl rfl) q82 :) :);
                       have q85 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q84) :); have q86 := (Tropic.Mag.plus _ _ _ _ q59 _ (@Tropic.Mag.plus q11 q16 q5 _ (@Tropic.Mag.weak q11 q16 q5 q57 q14 _
                       (Tropic.spot_intro q11 q16 3 q14 59 rfl rfl) _ _ (@Tropic.spot_intro q11 q16 0 _ 59 rfl rfl) q85 q56 (Tropic.Mag.twoMark q11 q5)) _ q66) :); have q90 := (Tropic.Mag.forceOut _ _ _ _ _ _ q87 _ _
                       (Tropic.spot_intro q11 q16 1 q15 59 rfl rfl) q88 (Tropic.Step.cmp_link _ q57 _ _ q85 q56) _ q86 q89 :); (Tropic.Mag.finish _ _ q90 :)
                     exact Classical.byContradiction q91))

end Ticket
end Station
end OAI.NumberTheory.RankCircuits.Square
