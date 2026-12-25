-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Rebase.Spiral

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

namespace Params
variable (z : Params)

theorem legal_slim : Legal z.Slim := by unfold Slim; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (legal_and J) (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push
                                          ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty 0) J) ‹Plot x›))) (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ)
  (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) ‹Plot x›) (legal_auto (ledge z) J)))

/-- Guard interpolating between comparisons through `sharp`. -/
def Near (x y : ℝˢ) := x ≤ y + (Ej 30)⁻¹

/-- Guard for `Pass`. -/
def Hatch (x y : ℝˢ) (A : z.mat) :=
  z.Slim x ∧ z.Slim y ∧ z.OK A ∧ Near (x + z.ht A) y

set_option maxRecDepth 100000 in
theorem legal_hatch : Legal z.Hatch := by unfold Hatch; (set_option backward.isDefEq.respectTransparency false in
                                                                  let q5 := fixed ℝ
                                                                  let q7 := internalSpace Dyn
                                                                  let q15 := mat z
                                                                  let q21 := fun (ρ : PUnit.{1}) => StationField
                                                                  have q22 := instAllLegalEl (fixed (Option ((_ : (_ : Sigma q21) × Type) × Type)))
                                                                  let q23 := z.L
                                                                  exact fun (q1 : Probe) => have q56 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El q5) (q6 : Plot q4) => have q54 := (fun
                                                                    (q8 : Probe) (q9 : NSA.Obj.El (Arr q8.obj q2.obj)) (q10 : NSA.Obj.El q8.obj → NSA.Obj.El q5) (q11 : Plot q10) => have q52 := (fun (q12 : Probe) (q13 : NSA.Obj.El
                                                                    (Arr q12.obj q8.obj)) (q14 : NSA.Obj.El q12.obj → NSA.Obj.El q15) (q16 : Plot q14) => have q17 := (Plot.app (@legal_ieval_const q12.obj q8.obj q13 q12) (plot_id q12) :);
                                                                    have q18 := (Plot.app (@legal_ieval_const q8.obj q2.obj q9 q12) q17 :); have q19 := (Plot.app (legal_slim z q12) (Plot.app (Plot.asLegal q6 q12) q18) :);
                                                                    have q20 := (Plot.app (legal_slim z q12) (Plot.app (Plot.asLegal q11 q12) q17) :); have q24 := (@legal_auto _ _ _ q22 (Transfer.Prog.push ((_ : Sigma q21) × Type) (fun ρ =>
                                                                    Type) (GermKit.U.standard Type) (Transfer.Prog.push (Sigma q21) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} q21
                                                                    (fixed StationField) Transfer.Prog.empty z.k) q23) q23) q12 :); have q25 := (Transfer.Prog.plot_push _ (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) q24 q16 :);
                                                                    have q26 := (Transfer.Prog.plot_readProp _ (fun ρ => Integral ρ.2) q25 :); have q27 := (@Plot.app _ _ _ _ _ _ _ _ (legal_and q12) (fun i => OK z (q14 i)) q26 :);
                                                                    have q28 := (@legal_auto _ _ _ (instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q12 :); have q31 := (fun (q29 : NSA.Obj.El q12.obj) =>
                                                                    @instAddHy._proof_1 ℝ Real.instAdd (q4 (ieval q9 (ieval q13 q29))) (ht z (q14 q29)) :); have q32 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q28 (Plot.app
                                                                    (Plot.asLegal q6 q12) q18) :); have q35 := (fun (q33 : NSA.Obj.El q12.obj) => @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (NF.ht (q14 q33)) (hnatCast z.n) :);
                                                                    have q37 := (fun (q36 : NSA.Obj.El q12.obj) => @NF.ht._proof_1 z.k q23 q23 (q14 q36) :); have q38 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => NF.ht
                                                                    (q14 i)) q28 (@Transfer.Prog.plot_read _ _ _ _ _ _ q37 q25) :); have q39 := (@legal_auto _ _ _ (instAllLegalEl q5) (hnatCast z.n) q12 :);
                                                                    have q40 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q35 (Transfer.Prog.plot_push _ (fun ρ => ℝ) q38 q39) :); have q41 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _
                                                                    (fun i => ht z (q14 i)) q32 q40 :); have q42 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q28 (@Transfer.Prog.plot_read _ _ _ _ _ _ q31 q41) :); have q45 := (fun
                                                                    (q43 : NSA.Obj.El q12.obj) => @instAddHy._proof_1 ℝ Real.instAdd (q10 (ieval q13 q43)) ((Ej 30)⁻¹) :); have q46 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q28 (Plot.app
                                                                    (Plot.asLegal q11 q12) q17) :); have q47 := (@legal_auto _ _ _ (instAllLegalEl q5) ((Ej 30)⁻¹) q12 :); have q48 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q45
                                                                    (Transfer.Prog.plot_push _ (fun ρ => ℝ) q46 q47) :); have q49 := (Transfer.Prog.plot_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push _ (fun ρ => ℝ) q42 q48) :);
                                                                    have q50 := (@Plot.app _ _ _ _ _ _ _ _ q27 (fun i => Near (q4 (ieval q9 (ieval q13 i)) + ht z (q14 i)) (q10 (ieval q13 i))) q49 :); (Plot.app (Plot.app (legal_and q12) q19)
                                                                    (Plot.app (Plot.app (legal_and q12) q20) q50) :) :); (@plot_fun q8 (fun i => NSA.Obj.El q15) (fun i x => Prop) q7 (internalSpace (fixed Prop)) (fun i =>
                                                                    instLawElInternalSpaceDyn q15) (fun i x => instLawPropInternalSpaceFixed) (fun i A => Slim z (q4 (ieval q9 i)) ∧ Slim z (q10 i) ∧ OK z A ∧ Near (q4 (ieval q9 i) + ht z A)
                                                                    (q10 i)) q52 :) :); (@plot_fun q2 (fun i => NSA.Obj.El q5) (fun i x => NSA.Obj.El q15 → Prop) q7 (Space.hom q7 (internalSpace (fixed Prop))) (fun i =>
                                                                    instLawElInternalSpaceDyn q5) (fun i x => instLawForallHom) (fun i y A => Slim z (q4 i) ∧ Slim z y ∧ OK z A ∧ Near (q4 i + ht z A) y) q54 :) :);
                                                                    (@plot_fun q1 (fun i => NSA.Obj.El q5) (fun i x => NSA.Obj.El q5 → NSA.Obj.El q15 → Prop) q7 (Space.hom q7 (Space.hom q7 (internalSpace (fixed Prop)))) (fun i =>
                                                                       instLawElInternalSpaceDyn q5) (fun i x => instLawForallHom) (fun i x y A => Slim z x ∧ Slim z y ∧ OK z A ∧ Near (x + ht z A) y) q56 :))

/-- Guard for `CheapB`. -/
def ListB (A : z.branch) := z.priceB A ≤ z.ledge
/-- Guard for `Valid`. -/
def Board (m : Mode) := |z.load m.shift| ≤ z.ledge
/-- Guard for `Seat`. -/
def Sit (q : ℕˢ) := |z.load q| ≤ z.ledge

end Params

namespace Plates
variable (z : Plates true) [Rooted z]

theorem near {x y} (h : Params.Near x y) : x ≤ₐ[z.sharp.v] y := by
  rw [Rooted.sharp,Rooted.mid]; (set_option backward.isDefEq.respectTransparency false in
                                 let q2 := Scale.v (EjS 17)
                                 have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                 let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                 let q5 := max (x - y) 0
                                 let q6 := Tropic.Op.sub q4 q5 (x - y)
                                 let q7 := (Ej 30)⁻¹
                                 let q8 := Tropic.Op.sub q4 x (y + q7)
                                 let q9 := Tropic.Step.cost q4 q2
                                 let q10 := Tropic.Step.one q4
                                 let q11 := Q 510000000
                                 have q12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                 let q13 : (Tropic.Basis q4) := { base := 21, env := Tropic.fork q4 9 (Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => x - y) fun h => y) (Tropic.fork q4 2 (fun h => x) (Tropic.fork q4 3
                                                                    (fun h => q6) fun h => q5))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => Tropic.Op.sub q4 q5 (Tropic.Step.zero q4)) fun h => Tropic.Step.zero q4) (Tropic.fork q4 7
                                                                    (fun h => q7) (Tropic.fork q4 8 (fun h => y + q7) fun h => q8)))) (Tropic.fork q4 14 (Tropic.fork q4 11 (Tropic.fork q4 10 (fun h => q9) fun h => q10) (Tropic.fork q4 12
                                   (fun h => q11) (Tropic.fork q4 13 (fun h => Ej 30) fun h => Tropic.Op.sub q4 (Ej 0) (Ej 30)))) (Tropic.fork q4 16 (Tropic.fork q4 15 (fun h => Ej 0) fun h => Tropic.Op.sub q4 (Ej 0) q11) (Tropic.fork q4 17
                                   (fun h => q2) (Tropic.fork q4 18 (fun h => 2) fun h => Tropic.Op.sub q4 2 q2)))) }
                                 have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q13 0 (x - y) 21 rfl rfl) _ _ (Tropic.spot_intro q4 q13 1 y 21 rfl rfl) _ _ (Tropic.spot_intro q4 q13 2 x 21 rfl rfl) (Tropic.Op.subRow q4 x y)
                                 have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q13 3 q6 21 rfl rfl) _ _ (Tropic.spot_intro q4 q13 0 (x - y) 21 rfl rfl) _ _ (Tropic.spot_intro q4 q13 4 q5 21 rfl rfl) (Tropic.Op.subRow q4 q5
                                   (x - y))
                                 have q16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ q15
                                 have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q13 _ (@Tropic.Lin.radd q4 q13 _ _ (@Tropic.spot_intro q4 q13 5 _ 21 rfl rfl) _ _ (@Tropic.spot_intro q4 q13 6 _ 21 rfl rfl) q5 _
                                   (Tropic.spot_intro q4 q13 4 q5 21 rfl rfl) (@Tropic.Op.subRow q4 q5 _))) _ (@Tropic.Lin.rzPlus q4 q13 _ (@Tropic.Lin.radd q4 q13 y _ (Tropic.spot_intro q4 q13 1 y 21 rfl rfl) q7 _
                                   (@Tropic.spot_intro q4 q13 7 q7 21 rfl rfl) _ _ (@Tropic.spot_intro q4 q13 8 _ 21 rfl rfl) rfl) _ (@Tropic.Lin.radd q4 q13 q8 _ (@Tropic.spot_intro q4 q13 9 q8 21 rfl rfl) _ _
                                   (@Tropic.spot_intro q4 q13 8 _ 21 rfl rfl) x _ (Tropic.spot_intro q4 q13 2 x 21 rfl rfl) (@Tropic.Op.subRow q4 x _)))
                                 have q18 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q16 _ q17)
                                 have q19 := Tropic.spot_intro q4 q13 6 (Tropic.Step.zero q4) 21 rfl rfl
                                 have q20 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q4)
                                 have q21 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ q19 (Tropic.Step.of_zero _ _ false q20)
                                 have q22 := Tropic.Lin.plus _ _ _ _ _ q18 (Tropic.Pack.spot (Nat.pow 21 6)) q21
                                 have q24 := Tropic.Lin.ofZero _ _ false q5 _ (@Tropic.Lin.rzNeg q4 q13 _ (@Tropic.Lin.radd q4 q13 _ _ (@Tropic.spot_intro q4 q13 5 _ 21 rfl rfl) _ _ q19 q5 _ (Tropic.spot_intro q4 q13 4 q5 21 rfl rfl)
                                   (@Tropic.Op.subRow q4 q5 _)))
                                 have q30 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 17 rfl)
                                 have q31 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 0) (Ej 17) q10) (@Iff.refl _) q30
                                 have q32 := Tropic.Step.cmp_link q4 q2 (Ej 17) q10 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q31)
                                 let q39 := Tropic.Step.two q4
                                 have q41 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q13 11 q10 21 rfl rfl)
                                 have q42 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Ej 17) _ q41) 2
                                 have q43 := Tropic.Mag.ofUnit _ _ (Ej 17) _ (Tropic.Mag.negUnit _ _ _ q41)
                                 have q45 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q39 _ q41) 2
                                 have q46 := Tropic.Mag.ofUnit _ _ q39 _ (Tropic.Mag.negUnit _ _ _ q41)
                                 have q49 := fun (q47 : Tropic.Good q4 false false q9) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q47)
                                 have q53 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 17) 30 rfl)
                                 have q54 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 17) (Ej 30) q10) (@Iff.refl _) q53
                                 have q55 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q4 q13 13 (Ej 30) 21 rfl rfl) _ _ (Tropic.spot_intro q4 q13 7 q7 21 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q54)
                                 have q56 := Tropic.Mag.ofUnit _ _ q39 _ (Tropic.Mag.negUnit _ _ _ q55)
                                 have q58 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q13 _ _ (@Tropic.spot_intro q4 q13 14 _ 21 rfl rfl) _ _ (Tropic.spot_intro q4 q13 13 (Ej 30) 21 rfl rfl) _ _
                                   (@Tropic.spot_intro q4 q13 15 _ 21 rfl rfl) (@Tropic.Op.subRow q4 _ _)) _ (@Tropic.Lin.rzNeg q4 q13 _ (@Tropic.Lin.radd q4 q13 _ _ (@Tropic.spot_intro q4 q13 16 _ 21 rfl rfl) q11 _
                                   (Tropic.spot_intro q4 q13 12 q11 21 rfl rfl) _ _ (@Tropic.spot_intro q4 q13 15 _ 21 rfl rfl) (@Tropic.Op.subRow q4 _ q11)))
                                 have q61 := Tropic.spot_intro q4 q13 14 (Tropic.Op.sub q4 (Ej 0) (Ej 30)) 21 rfl rfl
                                 have q62 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (Ej 0) (Ej 30))) (Tropic.Op.leSub q4 (Ej 0) (Ej 30)) (@And.left _ _ (@Ej_trigger _))
                                 have q63 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 (Ej 0) q11)) (Tropic.Op.eqSub q4 (Ej 0) q11) (And.left (And.right (Ej_trigger 0)))
                                 have q64 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (@Tropic.spot_intro q4 q13 16 _ 21 rfl rfl) (Tropic.Step.of_zero _ _ false q63)
                                 have q65 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 14))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q61 q62) (Tropic.Pack.spot (Nat.pow 21 16)) q64
                                 have q67 := fun (q57 : ¬Tropic.Promo q4 true q11 (Ej 30)) => have q59 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q13 13 (Ej 30) 21 rfl rfl) q57 :); have q60 := (Tropic.Lin.plus _ _ _ _ _
                                   (Tropic.Lin.ofZero _ _ true q11 _ q58) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 13))) q59 :);
                                   (Tropic.Lin.finish q4 q13 true q11 true (Tropic.Pack.spot (Nat.pow 21 12)) (Tropic.spot_intro q4 q13 12 q11 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 14)) (Tropic.Pack.spot (Nat.pow 21 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 15)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                      (Tropic.Pack.spot (Nat.pow 21 16)) (Tropic.Pack.spot (Nat.pow 21 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 15)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 13)))) (Tropic.Pack.plus
                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 14))) (Tropic.Pack.spot (Nat.pow 21 16)))) (Tropic.Lin.plus _ _ _ _ _ q60 _ q65) 0 (@Tropic.checked q4 q13 _ 21 rfl rfl) (@Iff.mp _ _
                                   (@Tropic.Op.ltNot q4 _ q11) (@And.left _ _ (@Q_large _))) :)
                                 have q68 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q67)
                                 have q71 := fun (q69 : Tropic.Good q4 false false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q4 true true q11) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q11) (@And.left _ _ (@Q_large _))
                                   (Tropic.Step.of_zero q4 q11 true q69)
                                 have q72 := Tropic.Mag.weak _ _ _ q39 _ _ (Tropic.spot_intro q4 q13 12 q11 21 rfl rfl) _ _ (Tropic.spot_intro q4 q13 13 (Ej 30) 21 rfl rfl) q68 q71 (Tropic.Mag.rootMark q4 q39)
                                 have q76 := @Iff.mp _ (¬Tropic.Cmp q4 q39 q11 q10) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                 have q77 := Tropic.checked q4 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 11)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 11)) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 11))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 13)) (Tropic.Pack.spot (Nat.pow 21 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 13)) (Tropic.Pack.swap (Tropic.Pack.spot
                                   (Nat.pow 21 12)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4)))))))) 21 rfl rfl
                                 have q82 := Tropic.Lin.ofZero _ _ true q10 _ (@Tropic.Lin.rzPlus q4 q13 _ (@Tropic.Lin.rscale q4 q13 _ _ (@Tropic.spot_intro q4 q13 18 _ 21 rfl rfl) q10 _ (Tropic.spot_intro q4 q13 11 q10 21 rfl rfl) 1 2
                                   (@Tropic.Op.castRow q4 2)) _ (@Tropic.Lin.radd q4 q13 _ _ (@Tropic.spot_intro q4 q13 19 _ 21 rfl rfl) q2 _ (Tropic.spot_intro q4 q13 17 q2 21 rfl rfl) _ _ (@Tropic.spot_intro q4 q13 18 _ 21 rfl rfl)
                                   (@Tropic.Op.subRow q4 _ q2)))
                                 have q84 := Tropic.spot_intro q4 q13 19 (Tropic.Op.sub q4 2 q2) 21 rfl rfl
                                 have q85 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 2 q2)) (Tropic.Op.leSub q4 2 q2) (Scale.two_le (EjS 17))
                                 have q88 := fun (q81 : ¬Tropic.Promo q4 true q10 q2) => have q83 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q13 17 q2 21 rfl rfl) q81 :); have q86 := (Tropic.Lin.plus _ _ _ _
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 17))) q83 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 19))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q84 q85) :);
                                   (Tropic.Lin.finish q4 q13 true q10 true (Tropic.Pack.spot (Nat.pow 21 11)) (Tropic.spot_intro q4 q13 11 q10 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                      (Tropic.Pack.spot (Nat.pow 21 18)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 11)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 19))
                                      (Tropic.Pack.spot (Nat.pow 21 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 18))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 17))) (Tropic.Pack.swap (Tropic.Pack.spot
                                      (Nat.pow 21 19))))) (Tropic.Lin.plus _ _ _ _ _ q82 _ q86) 1 (@Tropic.checked q4 q13 _ 21 rfl rfl) (Tropic.Step.pos_one q4) :)
                                 have q89 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q88)
                                 have q90 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q13 17 q2 21 rfl rfl) _ _ (Tropic.spot_intro q4 q13 11 q10 21 rfl rfl) (@And.left _ _ (@EjS_cmp _)) (Tropic.Step.cmp_link _ q39 _ _ q89 q32)
                                   (Tropic.Mag.rootMark q4 (Ej 17))
                                 have q95 := Tropic.checked q4 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 11)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 11)) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 11))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 13)) (Tropic.Pack.spot (Nat.pow 21 7)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.swap (Tropic.Pack.spot
                                   (Nat.pow 21 4))))))) 21 rfl rfl
                                 have q100 := fun (q98 : Tropic.Good q4 false false q7) => Tropic.Step.cmp_z _ _ _ _ q54 (@Iff.mp _ _ (@Tropic.Step.inv_good q4 _ q7 rfl _ _) q98)
                                 have q102 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q13 _ (@Tropic.Lin.radd q4 q13 y _ (Tropic.spot_intro q4 q13 1 y 21 rfl rfl) q7 _ (Tropic.spot_intro q4 q13 7 q7 21 rfl rfl) _ _
                                   (@Tropic.spot_intro q4 q13 8 _ 21 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q4 q13 _ (@Tropic.Lin.radd q4 q13 q8 _ (Tropic.spot_intro q4 q13 9 q8 21 rfl rfl) _ _ (@Tropic.spot_intro q4 q13 8 _ 21 rfl rfl) x _
                                   (Tropic.spot_intro q4 q13 2 x 21 rfl rfl) (@Tropic.Op.subRow q4 x _)))
                                 have q103 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q4 q13 _ q14 _ (@Tropic.Lin.rzNeg q4 q13 _ q15)) _ q102
                                 have q120 := Tropic.Lin.ofGood _ _ true q8 false _ _ (@Tropic.spot_intro q4 q13 5 _ 21 rfl rfl) (Tropic.Op.maxY q4 (x - y) (Tropic.Step.zero q4))
                                 have q128 := fun (q1 : ¬AlmostLE q2 x y) => have q29 := (fun (q28 : ¬Tropic.Cmp q4 q2 q10 q5) => q1 (@Iff.mpr _ _ (@Iff.refl _) q28) :); have q33 := (Tropic.Step.cmp_link _ _ _ _
                                   (Classical.byContradiction q29) q32 :); have q35 := (fun (q23 : ¬Tropic.Good q4 false false q6) => have q25 := (Tropic.Op.maxComp q4 (x - y) (Tropic.Step.zero q4) q23 :);
                                   have q26 := (Tropic.Lin.ofGood _ _ false q5 false _ _ (@Tropic.spot_intro q4 q13 5 _ 21 rfl rfl) q25 :); have q27 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 6))
                                   (Tropic.Lin.ofGood _ _ false q5 false _ _ q19 rfl) (Tropic.Pack.spot (Nat.pow 21 5)) q26 :); (Tropic.Lin.finish q4 q13 false q5 false (Tropic.Pack.spot (Nat.pow 21 4))
                                   (Tropic.spot_intro q4 q13 4 q5 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap
                                   (Tropic.Pack.spot (Nat.pow 21 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.spot (Nat.pow 21 5)))) (Tropic.Lin.plus _ _ _ _ _ q24 _ q27) 0
                                   (@Tropic.checked q4 q13 _ 21 rfl rfl) q33 :) :); have q36 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q35) :); have q37 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _
                                   (Tropic.spot_intro q4 q13 3 q6 21 rfl rfl) q36 :); have q97 := (fun (q40 : Tropic.Cmp q4 q39 q5 q7) => have q73 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q13 4 q5 21 rfl rfl) _ _
                                   (Tropic.spot_intro q4 q13 7 q7 21 rfl rfl) q40 q33 (Tropic.Mag.rootMark q4 q39) :); have q74 := (Tropic.Mag.plus _ _ _ _ q56 _ (Tropic.Mag.plus _ _ _ _ q72 _ q73) :); have q79 := (fun
                                   (q44 : Tropic.Cmp q4 q39 q9 q10) => have q50 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q13 10 q9 21 rfl rfl) _ _ (Tropic.spot_intro q4 q13 11 q10 21 rfl rfl) q44 q49
                                   (Tropic.Mag.rootMark q4 q39) :); have q51 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q13 10 q9 21 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q46 _ q50) (@Tropic.checked q4 q13 _ 21 rfl rfl) :);
                                   have q52 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q13 11 q10 21 rfl rfl) _ _ (Tropic.spot_intro q4 q13 4 q5 21 rfl rfl) (Classical.byContradiction q29) q32 q51 :);
                                   have q75 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q45 _ q52) _ q74 :); have q78 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q13 11 q10 21 rfl rfl) _ _
                                   (Tropic.spot_intro q4 q13 12 q11 21 rfl rfl) q76 q32 _ q75 q77 :); (Tropic.Mag.finish _ _ q78 :) :); have q80 := (Tropic.Mag.weak _ _ _ q39 _ _ (Tropic.spot_intro q4 q13 10 q9 21 rfl rfl) _ _
                                   (Tropic.spot_intro q4 q13 17 q2 21 rfl rfl) (Tropic.Step.cost_ub _ _ q79) q49 (Tropic.Mag.twoMark q4 (Ej 17)) :); have q91 := (Tropic.Mag.plus _ _ _ _ q43 _ (Tropic.Mag.plus _ _ _ _ q80 _ q90) :);
                                   have q92 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q13 10 q9 21 rfl rfl) _ q91 (@Tropic.checked q4 q13 _ 21 rfl rfl) :); have q93 := (Tropic.Mag.weak _ _ _ _ _ _
                                   (Tropic.spot_intro q4 q13 11 q10 21 rfl rfl) _ _ (Tropic.spot_intro q4 q13 4 q5 21 rfl rfl) (Classical.byContradiction q29) q32 q92 :); have q94 := (Tropic.Mag.plus _ _ _ _
                                   (Tropic.Mag.plus _ _ _ _ q42 _ q93) _ (@Tropic.Mag.plus q4 q13 _ _ (@Tropic.Mag.ofUnit q4 q13 _ _ (Tropic.Mag.negUnit _ _ _ q55)) _ (@Tropic.Mag.weak q4 q13 _ q39 q5 _
                                   (Tropic.spot_intro q4 q13 4 q5 21 rfl rfl) q7 _ (Tropic.spot_intro q4 q13 7 q7 21 rfl rfl) q40 q33 (Tropic.Mag.twoMark q4 (Ej 17)))) :); have q96 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                   (Tropic.spot_intro q4 q13 11 q10 21 rfl rfl) _ _ (Tropic.spot_intro q4 q13 13 (Ej 30) 21 rfl rfl) q54 q32 _ q94 q95 :); (Tropic.Mag.finish _ _ q96 :) :); have q106 := (fun
                                   (q104 : Tropic.Cmp q4 q39 q5 q6) => Tropic.Step.cmp_link _ _ _ _ q104 q33 (Classical.byContradiction q35) :); have q107 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                   (Tropic.spot_intro q4 q13 3 q6 21 rfl rfl) q106 :); have q108 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q5 _ q103) (Tropic.Pack.spot (Nat.pow 21 3)) q107 :);
                                   have q109 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q13 7 q7 21 rfl rfl) q97 :); have q113 := (fun (q101 : ¬Tropic.Cmp q4 q39 q5 q8) =>
                                   have q110 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q13 9 q8 21 rfl rfl) q101 :); have q111 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 7)) q109 (Tropic.Pack.spot
                                   (Nat.pow 21 9)) q110 :); (Tropic.Lin.finish q4 q13 false q5 false (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.spot_intro q4 q13 4 q5 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))) (Tropic.Pack.swap
                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4)))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))))) (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.plus
                                   (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.spot (Nat.pow 21 9)))) (Tropic.Lin.plus _ _ _ _ _ q108 _ q111) 0 (@Tropic.checked q4 q13 _ 21 rfl rfl) q33 :) :); have q114 := (Tropic.Mag.weak _ _ _ _ _ _
                                   (Tropic.spot_intro q4 q13 4 q5 21 rfl rfl) _ _ (Tropic.spot_intro q4 q13 9 q8 21 rfl rfl) (Classical.byContradiction q113) q33 (Tropic.Mag.rootMark q4 q39) :); have q115 := (Tropic.Step.cmp_link _ _ _ _
                                   (Classical.byContradiction q113) q33 :); have q118 := (fun (q38 : Tropic.Cmp q4 q39 q8 q7) => have q116 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q13 9 q8 21 rfl rfl) _ _
                                   (Tropic.spot_intro q4 q13 7 q7 21 rfl rfl) q38 q115 (Tropic.Mag.rootMark q4 q39) :); have q117 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q13 7 q7 21 rfl rfl) _ _
                                   (Tropic.spot_intro q4 q13 4 q5 21 rfl rfl) q97 q100 _ (Tropic.Mag.plus _ _ _ _ q114 _ q116) (@Tropic.checked q4 q13 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q117 :) :);
                                   have q119 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q13 7 q7 21 rfl rfl) q118 :); have q121 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 5)) q120 (Tropic.Pack.swap
                                   (Tropic.Pack.spot (Nat.pow 21 7))) q119 :); have q122 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))) q37 _ q121 :); have q126 := (fun
                                   (q123 : Tropic.Good q4 true false q8) => have q124 := (Tropic.Step.sign_zero _ _ q123 (@Iff.mp _ _ (@Tropic.Op.leSub q4 x _) h) :); (Tropic.Step.cmp_link _ _ _ _
                                   (Classical.byContradiction q113) q33 q124 :) :); (Tropic.Lin.finish q4 q13 true q8 false (Tropic.Pack.spot (Nat.pow 21 9)) (@Tropic.spot_intro _ _ 9 _ 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot
                                                                                       (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3))
                                                                                       (Tropic.Pack.spot (Nat.pow 21 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4)))))
                                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap
                                                                                       (Tropic.Pack.spot (Nat.pow 21 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.spot (Nat.pow 21 8)))
                                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))))) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                       (Nat.pow 21 3))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))))))
                                                                                       (Tropic.Lin.plus _ _ _ _ _ q22 _ q122) 0 (@Tropic.checked q4 q13 _ 21 rfl rfl) q126 :)
                                 exact Classical.byContradiction q128)

theorem hatch_pass {x y A} (h : z.Hatch x y A) : z.Pass x y A :=
  ⟨z.slim_width h.1,z.slim_width h.2.1,h.2.2.1,z.near h.2.2.2⟩
theorem listed {A} (h : z.ListB A) : z.CheapB A := by (set_option backward.isDefEq.respectTransparency false in
                                                       rename_i qi1
                                                       let q2 := z.toParams
                                                       have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                       let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                       let q5 := Tropic.Step.two q4
                                                       let q6 := q2.toSettings
                                                       let q7 := Tropic.Step.one q4
                                                       have q8 := @Iff.mp _ (¬Tropic.Cmp q4 q5 (Scale.v q6.G) q7) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                                                       have q9 := Tropic.Step.cmp_link q4 (Scale.v q6.sharp) (Scale.v q6.G) q7 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q8)
                                                       let q10 := Params.ledge q2
                                                       let q11 := Params.priceB q2 A
                                                       have q12 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q7) (Tropic.fork q4 1 (fun h => q11) fun h => Tropic.Step.cost q4 q10))
                                                                                             (Tropic.fork q4 3 (fun h => q10) (Tropic.fork q4 4 (fun h => Params.loft q2) fun h => Tropic.Op.sub q4 q11 q10)) }) 0 q7 9 rfl rfl
                                                       have q13 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q4 (Scale.v (Params.d q2)) q10) _ (Tropic.Mag.ofOne _ _ _ q12)
                                                       have q14 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q7) (Tropic.fork q4 1 (fun h => q11) fun h => Tropic.Step.cost q4 q10))
                                                                                             (Tropic.fork q4 3 (fun h => q10) (Tropic.fork q4 4 (fun h => Params.loft q2) fun h => Tropic.Op.sub q4 q11 q10)) }) 2
                                                         (Tropic.Step.cost q4 q10) 9 rfl rfl
                                                       have q15 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Scale.v (Params.d q2)) q10)
                                                       have q16 := Tropic.Mag.marked _ _ _ _ _ q14 (Tropic.Mag.rightMark _ _ _ _ q15)
                                                       have q17 := And.left (@And.right _ _ (@And.right _ _ (@Params.ledge_gaps q2)))
                                                       have q18 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v (Params.basic q2)) q10 q7) (@Iff.refl _) q17
                                                       have q19 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q7) (Tropic.fork q4 1 (fun h => q11) fun h => Tropic.Step.cost q4 q10))
                                                                                             (Tropic.fork q4 3 (fun h => q10) (Tropic.fork q4 4 (fun h => Params.loft q2) fun h => Tropic.Op.sub q4 q11 q10)) }) 3 q10 9 rfl rfl
                                                       have q20 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (Scale.v (Params.d q2)) q10)
                                                       have q21 := Tropic.Mag.weak _ _ _ q5 _ _ q19 _ _ q14 (Tropic.Step.cost_lb q4 q10) (Tropic.Step.cmp_z _ _ _ _ q18) q20
                                                       have q23 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q7) (Tropic.fork q4 1 (fun h => q11) fun h => Tropic.Step.cost q4 q10))
                                                                                             (Tropic.fork q4 3 (fun h => q10) (Tropic.fork q4 4 (fun h => Params.loft q2) fun h => Tropic.Op.sub q4 q11 q10)) }) 5
                                                         (Tropic.Op.sub q4 q11 q10) 9 rfl rfl
                                                       have q24 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 q11 q10)) (Tropic.Op.leSub q4 q11 q10) h
                                                       have q36 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q7) (Tropic.fork q4 1 (fun h => q11) fun h => Tropic.Step.cost q4 q10))
                                                                                             (Tropic.fork q4 3 (fun h => q10) (Tropic.fork q4 4 (fun h => Params.loft q2) fun h => Tropic.Op.sub q4 q11 q10)) }) 1 q11 9 rfl rfl
                                                       have q37 := Tropic.checked q4 ({ base := 9, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q7) (Tropic.fork q4 1 (fun h => q11) fun h => Tropic.Step.cost q4 q10)) (Tropic.fork q4 3
                                                         (fun h => q10) (Tropic.fork q4 4 (fun h => Params.loft q2) fun h => Tropic.Op.sub q4 q11 q10)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1))
                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))
                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3))
                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
                                                       have q39 := And.right (@And.right _ _ (@And.right _ _ (@Params.ledge_gaps q2)))
                                                       have q40 := @Iff.mp _ (¬Tropic.Cmp q4 q10 (Params.loft q2) q7) (@Iff.refl _) q39
                                                       have q41 := Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _ (@Tropic.spot_intro q4 _ 4 _ 9 rfl rfl) q40 q9 _ (@Tropic.Mag.weak q4 _ _ _ _ _ (@Tropic.spot_intro q4 _ 4 _ 9 rfl rfl) q7 _ q12
                                                         (@loft_mod z qi1) (@Tropic.Step.cmp_z q4 q10 _ q7 q40) (@Tropic.Mag.leftMark q4 _ _ q10 q15)) (@Tropic.checked q4 _ _ 9 rfl rfl)
                                                       have q43 := fun (q1 : ¬Params.CheapB q2 A) => have q30 := (fun (q27 : Tropic.Good q4 true true q11) => have q28 := (Tropic.Step.sign_zero q4 q11 (Params.priceB_nonneg q2 A) q27 :);
                                                         (Tropic.Step.cmp_z q4 (Scale.v (Params.d q2)) q11 q7 q1 q28 :) :); have q32 := (fun (q22 : ¬Tropic.Promo q4 true q11 q10) => have q25 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                         (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q19 q22) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q23 q24) :);
                                                         have q26 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 _ _ q11 _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 5 _ 9 rfl rfl) q10 _ q19 q11 _
                                                         (@Tropic.spot_intro q4 _ 1 q11 9 rfl rfl) (@Tropic.Op.subRow q4 q11 q10))) _ q25 :); (Tropic.Lin.finish q4
                                                         ({ base := 9, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q7) (Tropic.fork q4 1 (fun h => q11) fun h => Tropic.Step.cost q4 q10)) (Tropic.fork q4 3 (fun h => q10)
                                                         (Tropic.fork q4 4 (fun h => Params.loft q2) fun h => Tropic.Op.sub q4 q11 q10)) }) true q11 true (Tropic.Pack.spot (Nat.pow 9 1)) (@Tropic.spot_intro q4 _ 1 q11 9 rfl rfl)
                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 5)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))
                                                         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))))) q26 0 (@Tropic.checked q4 _ _ 9 rfl rfl) q30 :) :);
                                                         have q33 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q32) :); have q34 := (Tropic.Mag.weak _ _ _ q5 _ _ (@Tropic.spot_intro q4 _ 1 q11 9 rfl rfl) _ _ q19 q33
                                                         (@Tropic.Step.cmp_z q4 _ q11 q7 q1) q20 :); have q35 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q13 _ q16) _ (Tropic.Mag.plus _ _ _ _ q21 _ q34) :);
                                                         have q38 := (Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _ q36 q1 q9 _ q35 q37 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q38 q41) :)
                                                       exact Classical.byContradiction q43)
theorem valid {m} (h : z.Board m) : z.Valid m := by (set_option backward.isDefEq.respectTransparency false in
                                                     rename_i qi1
                                                     let q2 := z.toParams
                                                     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                     let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                     let q5 := Tropic.Step.two q4
                                                     let q6 := q2.toSettings
                                                     let q7 := Tropic.Step.one q4
                                                     have q8 := @Iff.mp _ (¬Tropic.Cmp q4 q5 (Scale.v q6.G) q7) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                                                     have q9 := Tropic.Step.cmp_link q4 (Scale.v q6.sharp) (Scale.v q6.G) q7 (@And.right _ _ (@And.right _ _ (@Settings.on_G _))) (Tropic.Step.cmp_z _ _ _ _ q8)
                                                     let q10 := Params.ledge q2
                                                     let q11 : (Hy ℝ) := hintCast (Mode.shift m) / hnatCast q6.n
                                                     let q12 := |Params.load q2 (Mode.shift m)|
                                                     let q13 := Tropic.Op.sub q4 q12 (Tropic.Op.neg q4 q11)
                                                     let q14 := Tropic.Op.sub q4 q12 q11
                                                     let q15 : (Tropic.Basis q4) := { base := 23, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q7) fun h => q11) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q10)
                                                                                        (Tropic.fork q4 3 (fun h => q10) fun h => q13))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Params.loft q2) (Tropic.fork q4 6 (fun h =>
                                                       Tropic.Op.neg q4 q11) fun h => Tropic.Step.zero q4)) (Tropic.fork q4 8 (fun h => q14) (Tropic.fork q4 9 (fun h => q12) fun h => Tropic.Op.sub q4 q12 q10))) }
                                                     have q16 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q15 0 q7 23 rfl rfl)
                                                     have q17 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q4 (Scale.v (Params.d q2)) q10) _ q16
                                                     have q18 := Tropic.spot_intro q4 q15 2 (Tropic.Step.cost q4 q10) 23 rfl rfl
                                                     have q19 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Scale.v (Params.d q2)) q10)
                                                     have q20 := Tropic.Mag.marked _ _ _ _ _ q18 (Tropic.Mag.rightMark _ _ _ _ q19)
                                                     have q21 := And.left (@And.right _ _ (@And.right _ _ (@Params.ledge_gaps q2)))
                                                     have q22 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v (Params.basic q2)) q10 q7) (@Iff.refl _) q21
                                                     have q23 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (Scale.v (Params.d q2)) q10)
                                                     have q24 := Tropic.Mag.weak _ _ _ q5 _ _ (Tropic.spot_intro q4 q15 3 q10 23 rfl rfl) _ _ q18 (Tropic.Step.cost_lb q4 q10) (Tropic.Step.cmp_z _ _ _ _ q22) q23
                                                     have q26 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q15 8 q14 23 rfl rfl) _ _ (Tropic.spot_intro q4 q15 1 q11 23 rfl rfl) _ _ (Tropic.spot_intro q4 q15 9 q12 23 rfl rfl)
                                                       (Tropic.Op.subRow q4 q12 q11)
                                                     have q27 := Tropic.Lin.rzPlus _ _ _ q26 _ (@Tropic.Lin.rzNeg q4 q15 _ (@Tropic.Lin.radd q4 q15 q13 _ (Tropic.spot_intro q4 q15 4 q13 23 rfl rfl) _ _
                                                       (@Tropic.spot_intro q4 q15 6 _ 23 rfl rfl) q12 _ (Tropic.spot_intro q4 q15 9 q12 23 rfl rfl) (@Tropic.Op.subRow q4 q12 _)))
                                                     have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q15 _ _ (@Tropic.spot_intro q4 q15 6 _ 23 rfl rfl) q11 _ (Tropic.spot_intro q4 q15 1 q11 23 rfl rfl) _ _
                                                       (@Tropic.spot_intro q4 q15 7 _ 23 rfl rfl) (@Tropic.Op.negRow q4 q11)) _ q27
                                                     have q29 := Tropic.spot_intro q4 q15 7 (Tropic.Step.zero q4) 23 rfl rfl
                                                     have q30 := Tropic.Lin.ofGood _ _ false q11 false _ _ q29 rfl
                                                     have q31 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q11 _ q28) (Tropic.Pack.spot (Nat.pow 23 7)) q30
                                                     have q34 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q15 _ (@Tropic.Lin.radd q4 q15 q13 _ (Tropic.spot_intro q4 q15 4 q13 23 rfl rfl) _ _
                                                       (@Tropic.spot_intro q4 q15 6 _ 23 rfl rfl) q12 _ (Tropic.spot_intro q4 q15 9 q12 23 rfl rfl) (@Tropic.Op.subRow q4 q12 _))) _ (@Tropic.Lin.rzTimes q4 q15 _ (@Tropic.Lin.radd q4 q15 _ _
                                                       (@Tropic.spot_intro q4 q15 10 _ 23 rfl rfl) q10 _ (Tropic.spot_intro q4 q15 3 q10 23 rfl rfl) q12 _ (Tropic.spot_intro q4 q15 9 q12 23 rfl rfl) (@Tropic.Op.subRow q4 q12 q10)) 2)
                                                     have q35 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q4 q15 _ (@Tropic.Lin.radd q4 q15 _ _ (@Tropic.spot_intro q4 q15 6 _ 23 rfl rfl) q11 _
                                                       (Tropic.spot_intro q4 q15 1 q11 23 rfl rfl) _ _ q29 (@Tropic.Op.negRow q4 q11)) _ (@Tropic.Lin.rzNeg q4 q15 _ q26)) _ q34
                                                     have q36 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q4)
                                                     have q37 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ q29 (Tropic.Step.of_zero _ _ false q36)
                                                     have q38 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q14 _ q35) (Tropic.Pack.spot (Nat.pow 23 7)) q37
                                                     have q39 := Tropic.Lin.ofGood _ _ true q14 false _ _ (Tropic.spot_intro q4 q15 4 q13 23 rfl rfl) (@Tropic.Op.maxY q4 q11 _)
                                                     have q42 := Tropic.spot_intro q4 q15 10 (Tropic.Op.sub q4 q12 q10) 23 rfl rfl
                                                     have q43 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 q12 q10)) (Tropic.Op.leSub q4 q12 q10) h
                                                     have q44 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q42 q43) 2
                                                     have q58 := And.right (@And.right _ _ (@And.right _ _ (@Params.ledge_gaps q2)))
                                                     have q59 := @Iff.mp _ (¬Tropic.Cmp q4 q10 (Params.loft q2) q7) (@Iff.refl _) q58
                                                     have q60 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q15 0 q7 23 rfl rfl) _ _ (@Tropic.spot_intro q4 q15 5 _ 23 rfl rfl) q59 q9 _ (@Tropic.Mag.weak q4 q15 _ _ _ _
                                                       (@Tropic.spot_intro q4 q15 5 _ 23 rfl rfl) q7 _ (Tropic.spot_intro q4 q15 0 q7 23 rfl rfl) (@loft_mod z qi1) (@Tropic.Step.cmp_z q4 q10 _ q7 q59) (@Tropic.Mag.leftMark q4 _ _ q10 q19))
                                                       (@Tropic.checked q4 q15 _ 23 rfl rfl)
                                                     have q70 := Tropic.Lin.ofGood _ _ true q13 false _ _ (Tropic.spot_intro q4 q15 8 q14 23 rfl rfl) (@Tropic.Op.maxX q4 q11 _)
                                                     have q73 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) (@Tropic.Lin.ofGood q4 q15 _ q13 _ _ _ q42 q43) 2
                                                     have q75 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ q29 (Tropic.Step.of_zero _ _ false q36)
                                                     have q76 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q15 _ q13 _ q35) (Tropic.Pack.spot (Nat.pow 23 7)) q75
                                                     have q88 := Tropic.checked q4 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2))
                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))
                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))))))) 23 rfl rfl
                                                     have q91 := fun (q1 : ¬Params.Valid q2 m) => have q62 := (fun (q32 : Tropic.Cmp q4 q5 q11 q14) => have q49 := (fun (q46 : Tropic.Good q4 true true q14) =>
                                                       have q47 := (Tropic.Step.sign_zero _ q14 (@Tropic.Op.maxX q4 q11 _) q46 :); (Tropic.Step.cmp_link _ _ _ _ q32 (@Tropic.Step.cmp_z q4 _ q11 q7 q1) q47 :) :); have q51 := (fun
                                                       (q33 : ¬Tropic.Promo q4 true q14 q10) => have q40 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q15 3 q10 23 rfl rfl) q33 :); have q41 := (Tropic.Lin.times _ _ _ _
                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) q40 2 :); have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 4)) q39 _ (Tropic.Lin.plus _ _ _ _ _ q41 _ q44) :);
                                                       (Tropic.Lin.finish q4 q15 true q14 true (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.spot_intro q4 q15 8 q14 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))
                                                       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))))))
                                                       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 23 9))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 23 9)))) 2))) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 23 3))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) 2)))) (Tropic.Lin.plus _ _ _ _ _ q38 _ q45) 0
                                                       (@Tropic.checked q4 q15 _ 23 rfl rfl) q49 :) :); have q52 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q51) :); have q53 := (Tropic.Step.cmp_link _ _ _ _ q32
                                                       (@Tropic.Step.cmp_z q4 _ q11 q7 q1) :); have q54 := (Tropic.Mag.weak _ _ _ q5 _ _ (Tropic.spot_intro q4 q15 8 q14 23 rfl rfl) _ _
                                                       (Tropic.spot_intro q4 q15 3 q10 23 rfl rfl) q52 q53 q23 :); have q55 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 q15 _ q5 q11 _ (Tropic.spot_intro q4 q15 1 q11 23 rfl rfl) q14 _
                                                       (Tropic.spot_intro q4 q15 8 q14 23 rfl rfl) q32 (@Tropic.Step.cmp_z q4 _ q11 q7 q1) q23) _ q54 :); have q56 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q17 _ q20) _
                                                       (Tropic.Mag.plus _ _ _ _ q24 _ q55) :); have q57 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q15 0 q7 23 rfl rfl) _ _
                                                       (Tropic.spot_intro q4 q15 1 q11 23 rfl rfl) q1 q9 _ q56 (@Tropic.checked q4 q15 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q57 q60) :) :);
                                                       have q63 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q15 8 q14 23 rfl rfl) q62 :); have q67 := (fun (q25 : ¬Tropic.Cmp q4 q5 q11 q13) =>
                                                       have q64 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q15 4 q13 23 rfl rfl) q25 :); have q65 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 23 8))) q63 (Tropic.Pack.spot (Nat.pow 23 4)) q64 :); (Tropic.Lin.finish q4 q15 false q11 false (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.spot_intro q4 q15 1 q11 23 rfl rfl)
                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap
                                                       (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap
                                                       (Tropic.Pack.spot (Nat.pow 23 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap
                                                       (Tropic.Pack.spot (Nat.pow 23 9))))))) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.spot (Nat.pow 23 4))))
                                                       (Tropic.Lin.plus _ _ _ _ _ q31 _ q65) 1 (@Tropic.checked q4 q15 _ 23 rfl rfl) (@Tropic.Step.cmp_z q4 _ q11 q7 q1) :) :); have q68 := (Tropic.Mag.weak _ _ _ _ _ _
                                                       (Tropic.spot_intro q4 q15 1 q11 23 rfl rfl) _ _ (Tropic.spot_intro q4 q15 4 q13 23 rfl rfl) (Classical.byContradiction q67) (@Tropic.Step.cmp_z q4 _ q11 q7 q1) q23 :); have q80 := (fun
                                                       (q77 : Tropic.Good q4 true true q13) => have q78 := (Tropic.Step.sign_zero _ q13 (@Tropic.Op.maxY q4 q11 _) q77 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q67)
                                                       (@Tropic.Step.cmp_z q4 _ q11 q7 q1) q78 :) :); have q82 := (fun (q69 : ¬Tropic.Promo q4 true q13 q10) => have q71 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                       (Tropic.spot_intro q4 q15 3 q10 23 rfl rfl) q69 :); have q72 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) q71 2 :);
                                                       have q74 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 8)) q70 _ (Tropic.Lin.plus _ _ _ _ _ q72 _ q73) :); (Tropic.Lin.finish q4 q15 true q13 true (Tropic.Pack.spot
                                                       (Nat.pow 23 4)) (Tropic.spot_intro q4 q15 4 q13 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                       (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                       (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))) 2))) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.plus
                                                       (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 23 10))) 2)))) (Tropic.Lin.plus _ _ _ _ _ q76 _ q74) 0 (@Tropic.checked q4 q15 _ 23 rfl rfl) q80 :) :); have q83 := (Tropic.Step.promo_cmp _ _ _ _
                                                       (Classical.byContradiction q82) :); have q84 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q67) (@Tropic.Step.cmp_z q4 _ q11 q7 q1) :);
                                                       have q85 := (Tropic.Mag.weak _ _ _ q5 _ _ (Tropic.spot_intro q4 q15 4 q13 23 rfl rfl) _ _ (Tropic.spot_intro q4 q15 3 q10 23 rfl rfl) q83 q84 q23 :);
                                                       have q86 := (Tropic.Mag.plus _ _ _ _ q24 _ (Tropic.Mag.plus _ _ _ _ q68 _ q85) :); have q87 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q17 _ q20) _ q86 :);
                                                       have q89 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q15 0 q7 23 rfl rfl) _ _ (Tropic.spot_intro q4 q15 1 q11 23 rfl rfl) q1 q9 _ q87 q88 :);
                                                       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q89 q60) :)
                                                     exact Classical.byContradiction q91)
theorem seat {q} (h : z.Sit q) : z.Seat q := by (set_option backward.isDefEq.respectTransparency false in
                                                 rename_i qqi1
                                                 let qq2 := z.toParams
                                                 have qq3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                 let qq4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq3 }
                                                 let qq5 := Tropic.Step.two qq4
                                                 let qq6 := qq2.toSettings
                                                 let qq7 := Tropic.Step.one qq4
                                                 have qq8 := @Iff.mp _ (¬Tropic.Cmp qq4 qq5 (Scale.v qq6.G) qq7) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                                                 have qq9 := Tropic.Step.cmp_link qq4 (Scale.v qq6.sharp) (Scale.v qq6.G) qq7 (@And.right _ _ (@And.right _ _ (@Settings.on_G _))) (Tropic.Step.cmp_z _ _ _ _ qq8)
                                                 let qq10 := Params.ledge qq2
                                                 let qq11 : (Hy ℝ) := hintCast (hnatCast q) / hnatCast qq6.n
                                                 let qq12 := |Params.load qq2 (hnatCast q)|
                                                 let qq13 := Tropic.Op.sub qq4 qq12 (Tropic.Op.neg qq4 qq11)
                                                 let qq14 := Tropic.Op.sub qq4 qq12 qq11
                                                 let qq15 : (Tropic.Basis qq4) := { base := 23, env := Tropic.fork qq4 4 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq7) fun h => qq11) (Tropic.fork qq4 2 (fun h =>
                                                                                      Tropic.Step.cost qq4 qq10) (Tropic.fork qq4 3 (fun h => qq10) fun h => qq13))) (Tropic.fork qq4 7 (Tropic.fork qq4 5 (fun h => Params.loft qq2)
                                                   (Tropic.fork qq4 6 (fun h => Tropic.Op.neg qq4 qq11) fun h => Tropic.Step.zero qq4)) (Tropic.fork qq4 8 (fun h => qq14) (Tropic.fork qq4 9 (fun h => qq12) fun h =>
                                                   Tropic.Op.sub qq4 qq12 qq10))) }
                                                 have qq16 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq4 qq15 0 qq7 23 rfl rfl)
                                                 have qq17 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join qq4 (Scale.v (Params.d qq2)) qq10) _ qq16
                                                 have qq18 := Tropic.spot_intro qq4 qq15 2 (Tropic.Step.cost qq4 qq10) 23 rfl rfl
                                                 have qq19 := Tropic.Mag.rootMark qq4 (Tropic.Mag.join qq4 (Scale.v (Params.d qq2)) qq10)
                                                 have qq20 := Tropic.Mag.marked _ _ _ _ _ qq18 (Tropic.Mag.rightMark _ _ _ _ qq19)
                                                 have qq21 := And.left (@And.right _ _ (@And.right _ _ (@Params.ledge_gaps qq2)))
                                                 have qq22 := @Iff.mp _ (¬Tropic.Cmp qq4 (Scale.v (Params.basic qq2)) qq10 qq7) (@Iff.refl _) qq21
                                                 have qq23 := Tropic.Mag.twoMark qq4 (Tropic.Mag.join qq4 (Scale.v (Params.d qq2)) qq10)
                                                 have qq24 := Tropic.Mag.weak _ _ _ qq5 _ _ (Tropic.spot_intro qq4 qq15 3 qq10 23 rfl rfl) _ _ qq18 (Tropic.Step.cost_lb qq4 qq10) (Tropic.Step.cmp_z _ _ _ _ qq22) qq23
                                                 have qq26 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq4 qq15 8 qq14 23 rfl rfl) _ _ (Tropic.spot_intro qq4 qq15 1 qq11 23 rfl rfl) _ _ (Tropic.spot_intro qq4 qq15 9 qq12 23 rfl rfl)
                                                   (Tropic.Op.subRow qq4 qq12 qq11)
                                                 have qq27 := Tropic.Lin.rzPlus _ _ _ qq26 _ (@Tropic.Lin.rzNeg qq4 qq15 _ (@Tropic.Lin.radd qq4 qq15 qq13 _ (Tropic.spot_intro qq4 qq15 4 qq13 23 rfl rfl) _ _
                                                   (@Tropic.spot_intro qq4 qq15 6 _ 23 rfl rfl) qq12 _ (Tropic.spot_intro qq4 qq15 9 qq12 23 rfl rfl) (@Tropic.Op.subRow qq4 qq12 _)))
                                                 have qq28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq4 qq15 _ _ (@Tropic.spot_intro qq4 qq15 6 _ 23 rfl rfl) qq11 _ (Tropic.spot_intro qq4 qq15 1 qq11 23 rfl rfl) _ _
                                                   (@Tropic.spot_intro qq4 qq15 7 _ 23 rfl rfl) (@Tropic.Op.negRow qq4 qq11)) _ qq27
                                                 have qq29 := Tropic.spot_intro qq4 qq15 7 (Tropic.Step.zero qq4) 23 rfl rfl
                                                 have qq30 := Tropic.Lin.ofGood _ _ false qq11 false _ _ qq29 rfl
                                                 have qq31 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false qq11 _ qq28) (Tropic.Pack.spot (Nat.pow 23 7)) qq30
                                                 have qq34 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq4 qq15 _ (@Tropic.Lin.radd qq4 qq15 qq13 _ (Tropic.spot_intro qq4 qq15 4 qq13 23 rfl rfl) _ _
                                                   (@Tropic.spot_intro qq4 qq15 6 _ 23 rfl rfl) qq12 _ (Tropic.spot_intro qq4 qq15 9 qq12 23 rfl rfl) (@Tropic.Op.subRow qq4 qq12 _))) _ (@Tropic.Lin.rzTimes qq4 qq15 _
                                                   (@Tropic.Lin.radd qq4 qq15 _ _ (@Tropic.spot_intro qq4 qq15 10 _ 23 rfl rfl) qq10 _ (Tropic.spot_intro qq4 qq15 3 qq10 23 rfl rfl) qq12 _ (Tropic.spot_intro qq4 qq15 9 qq12 23 rfl rfl)
                                                   (@Tropic.Op.subRow qq4 qq12 qq10)) 2)
                                                 have qq35 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus qq4 qq15 _ (@Tropic.Lin.radd qq4 qq15 _ _ (@Tropic.spot_intro qq4 qq15 6 _ 23 rfl rfl) qq11 _
                                                   (Tropic.spot_intro qq4 qq15 1 qq11 23 rfl rfl) _ _ qq29 (@Tropic.Op.negRow qq4 qq11)) _ (@Tropic.Lin.rzNeg qq4 qq15 _ qq26)) _ qq34
                                                 have qq36 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero qq4)
                                                 have qq37 := Tropic.Lin.ofGood _ _ _ qq14 _ _ _ qq29 (Tropic.Step.of_zero _ _ false qq36)
                                                 have qq38 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq14 _ qq35) (Tropic.Pack.spot (Nat.pow 23 7)) qq37
                                                 have qq39 := Tropic.Lin.ofGood _ _ true qq14 false _ _ (Tropic.spot_intro qq4 qq15 4 qq13 23 rfl rfl) (@Tropic.Op.maxY qq4 qq11 _)
                                                 have qq42 := Tropic.spot_intro qq4 qq15 10 (Tropic.Op.sub qq4 qq12 qq10) 23 rfl rfl
                                                 have qq43 := @Iff.mp _ (Tropic.Good qq4 true true (Tropic.Op.sub qq4 qq12 qq10)) (Tropic.Op.leSub qq4 qq12 qq10) h
                                                 have qq44 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Lin.ofGood _ _ _ qq14 _ _ _ qq42 qq43) 2
                                                 have qq58 := And.right (@And.right _ _ (@And.right _ _ (@Params.ledge_gaps qq2)))
                                                 have qq59 := @Iff.mp _ (¬Tropic.Cmp qq4 qq10 (Params.loft qq2) qq7) (@Iff.refl _) qq58
                                                 have qq60 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq4 qq15 0 qq7 23 rfl rfl) _ _ (@Tropic.spot_intro qq4 qq15 5 _ 23 rfl rfl) qq59 qq9 _ (@Tropic.Mag.weak qq4 qq15 _ _ _ _
                                                   (@Tropic.spot_intro qq4 qq15 5 _ 23 rfl rfl) qq7 _ (Tropic.spot_intro qq4 qq15 0 qq7 23 rfl rfl) (@loft_mod z qqi1) (@Tropic.Step.cmp_z qq4 qq10 _ qq7 qq59)
                                                   (@Tropic.Mag.leftMark qq4 _ _ qq10 qq19)) (@Tropic.checked qq4 qq15 _ 23 rfl rfl)
                                                 have qq70 := Tropic.Lin.ofGood _ _ true qq13 false _ _ (Tropic.spot_intro qq4 qq15 8 qq14 23 rfl rfl) (@Tropic.Op.maxX qq4 qq11 _)
                                                 have qq73 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) (@Tropic.Lin.ofGood qq4 qq15 _ qq13 _ _ _ qq42 qq43) 2
                                                 have qq75 := Tropic.Lin.ofGood _ _ _ qq13 _ _ _ qq29 (Tropic.Step.of_zero _ _ false qq36)
                                                 have qq76 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq4 qq15 _ qq13 _ qq35) (Tropic.Pack.spot (Nat.pow 23 7)) qq75
                                                 have qq88 := Tropic.checked qq4 qq15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))
                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))))))) 23 rfl rfl
                                                 have qq91 := fun (qq1 : ¬Params.Seat qq2 q) => have qq62 := (fun (qq32 : Tropic.Cmp qq4 qq5 qq11 qq14) => have qq49 := (fun (qq46 : Tropic.Good qq4 true true qq14) =>
                                                   have qq47 := (Tropic.Step.sign_zero _ qq14 (@Tropic.Op.maxX qq4 qq11 _) qq46 :); (Tropic.Step.cmp_link _ _ _ _ qq32 (@Tropic.Step.cmp_z qq4 _ qq11 qq7 qq1) qq47 :) :); have qq51 := (fun
                                                   (qq33 : ¬Tropic.Promo qq4 true qq14 qq10) => have qq40 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq4 qq15 3 qq10 23 rfl rfl) qq33 :); have qq41 := (Tropic.Lin.times _ _ _ _
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) qq40 2 :); have qq45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 4)) qq39 _ (Tropic.Lin.plus _ _ _ _ _ qq41 _ qq44) :);
                                                   (Tropic.Lin.finish qq4 qq15 true qq14 true (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.spot_intro qq4 qq15 8 qq14 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))
                                                   (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))))))
                                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 23 9))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 23 9)))) 2))) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 23 3))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) 2)))) (Tropic.Lin.plus _ _ _ _ _ qq38 _ qq45) 0
                                                   (@Tropic.checked qq4 qq15 _ 23 rfl rfl) qq49 :) :); have qq52 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq51) :); have qq53 := (Tropic.Step.cmp_link _ _ _ _ qq32
                                                   (@Tropic.Step.cmp_z qq4 _ qq11 qq7 qq1) :); have qq54 := (Tropic.Mag.weak _ _ _ qq5 _ _ (Tropic.spot_intro qq4 qq15 8 qq14 23 rfl rfl) _ _
                                                   (Tropic.spot_intro qq4 qq15 3 qq10 23 rfl rfl) qq52 qq53 qq23 :); have qq55 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak qq4 qq15 _ qq5 qq11 _
                                                   (Tropic.spot_intro qq4 qq15 1 qq11 23 rfl rfl) qq14 _ (Tropic.spot_intro qq4 qq15 8 qq14 23 rfl rfl) qq32 (@Tropic.Step.cmp_z qq4 _ qq11 qq7 qq1) qq23) _ qq54 :);
                                                   have qq56 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq17 _ qq20) _ (Tropic.Mag.plus _ _ _ _ qq24 _ qq55) :); have qq57 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                   (Tropic.spot_intro qq4 qq15 0 qq7 23 rfl rfl) _ _ (Tropic.spot_intro qq4 qq15 1 qq11 23 rfl rfl) qq1 qq9 _ qq56 (@Tropic.checked qq4 qq15 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _
                                                   (Tropic.Mag.joinOut _ _ _ _ qq57 qq60) :) :); have qq63 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro qq4 qq15 8 qq14 23 rfl rfl) qq62 :); have qq67 := (fun
                                                   (qq25 : ¬Tropic.Cmp qq4 qq5 qq11 qq13) => have qq64 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq4 qq15 4 qq13 23 rfl rfl) qq25 :);
                                                   have qq65 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) qq63 (Tropic.Pack.spot (Nat.pow 23 4)) qq64 :); (Tropic.Lin.finish qq4 qq15 false qq11 false
                                                   (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.spot_intro qq4 qq15 1 qq11 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                   (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                   (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                   (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))))))) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.spot (Nat.pow 23 4)))) (Tropic.Lin.plus _ _ _ _ _ qq31 _ qq65) 1 (@Tropic.checked qq4 qq15 _ 23 rfl rfl)
                                                   (@Tropic.Step.cmp_z qq4 _ qq11 qq7 qq1) :) :); have qq68 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq4 qq15 1 qq11 23 rfl rfl) _ _ (Tropic.spot_intro qq4 qq15 4 qq13 23 rfl rfl)
                                                   (Classical.byContradiction qq67) (@Tropic.Step.cmp_z qq4 _ qq11 qq7 qq1) qq23 :); have qq80 := (fun (qq77 : Tropic.Good qq4 true true qq13) => have qq78 := (Tropic.Step.sign_zero _ qq13
                                                   (@Tropic.Op.maxY qq4 qq11 _) qq77 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq67) (@Tropic.Step.cmp_z qq4 _ qq11 qq7 qq1) qq78 :) :); have qq82 := (fun
                                                   (qq69 : ¬Tropic.Promo qq4 true qq13 qq10) => have qq71 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq4 qq15 3 qq10 23 rfl rfl) qq69 :); have qq72 := (Tropic.Lin.times _ _ _ _
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) qq71 2 :); have qq74 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 8)) qq70 _ (Tropic.Lin.plus _ _ _ _ _ qq72 _ qq73) :);
                                                   (Tropic.Lin.finish qq4 qq15 true qq13 true (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.spot_intro qq4 qq15 4 qq13 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))
                                                   (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))))))
                                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 23 9))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 23 9)))) 2))) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 23 3))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) 2)))) (Tropic.Lin.plus _ _ _ _ _ qq76 _ qq74) 0
                                                   (@Tropic.checked qq4 qq15 _ 23 rfl rfl) qq80 :) :); have qq83 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq82) :); have qq84 := (Tropic.Step.cmp_link _ _ _ _
                                                   (Classical.byContradiction qq67) (@Tropic.Step.cmp_z qq4 _ qq11 qq7 qq1) :); have qq85 := (Tropic.Mag.weak _ _ _ qq5 _ _ (Tropic.spot_intro qq4 qq15 4 qq13 23 rfl rfl) _ _
                                                   (Tropic.spot_intro qq4 qq15 3 qq10 23 rfl rfl) qq83 qq84 qq23 :); have qq86 := (Tropic.Mag.plus _ _ _ _ qq24 _ (Tropic.Mag.plus _ _ _ _ qq68 _ qq85) :);
                                                   have qq87 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq17 _ qq20) _ qq86 :); have qq89 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq4 qq15 0 qq7 23 rfl rfl) _ _
                                                   (Tropic.spot_intro qq4 qq15 1 qq11 23 rfl rfl) qq1 qq9 _ qq87 qq88 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq89 qq60) :)
                                                 exact Classical.byContradiction qq91)

end Plates

open HX.Obj
namespace Span
attribute [local implicit_reducible] sheets
variable {z : Plates true} [Rooted z] (b : Span z)

theorem slim {x} (h : b.sheets.Width x) : z.Slim x := by
  change 0 ≤ x ∧ z.basic.Mod x at h
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := z.toParams
   have q3 := And.left (@And.right _ _ (@And.right _ _ (@Params.ledge_gaps q2)))
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Params.ledge q2
   let q7 := Tropic.Step.one q5
   have q8 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v (Params.basic q2)) q6 q7) (@Iff.refl _) q3
   let q9 := Tropic.Step.two q5
   let q10 := q2.toSettings
   have q11 := @Iff.mp _ (¬Tropic.Cmp q5 q9 (Scale.v q10.G) q7) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
   have q12 := Tropic.Step.cmp_link q5 (Scale.v q10.sharp) (Scale.v q10.G) q7 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q11)
   let q14 := Tropic.Op.sub q5 q6 q7
   let q15 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => q6) (Tropic.fork q5 2 (fun h => x) (Tropic.fork q5 3 (fun h => q14) fun h => Tropic.Op.sub q5 x q6)) }
   have q16 := Tropic.spot_intro q5 q15 4 (Tropic.Op.sub q5 x q6) 11 rfl rfl
   have q17 := Tropic.Lin.radd _ _ _ _ q16 _ _ (Tropic.spot_intro q5 q15 1 q6 11 rfl rfl) _ _ (Tropic.spot_intro q5 q15 2 x 11 rfl rfl) (Tropic.Op.subRow q5 x q6)
   have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q15 3 q14 11 rfl rfl) _ _ (Tropic.spot_intro q5 q15 0 q7 11 rfl rfl) _ _ (Tropic.spot_intro q5 q15 1 q6 11 rfl rfl) (Tropic.Op.subRow q5 q6 q7)
   have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q17) _ (Tropic.Lin.rzNeg _ _ _ q18)
   have q28 := fun (q26 : ¬Tropic.Good q5 true false q14) => @Iff.mp (1 < q6) _ (Tropic.Op.ltNot q5 q7 q6) (@And.left _ _ (@Params.ledge_gaps q2)) (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q6 q7) (@Tropic.Step.sign_cover q5 q14 q26))
   have q29 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q5 q15 3 q14 11 rfl rfl) (Classical.byContradiction q28)
   have q34 := Tropic.Mag.rootMark q5 (Scale.v (Params.basic q2))
   have q39 := fun (q37 : Tropic.Cmp q5 q9 q6 q7) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q5 q15 _ _ q7 _ (Tropic.spot_intro q5 q15 0 q7 11 rfl rfl) q6 _ (Tropic.spot_intro q5 q15 1 q6 11 rfl rfl) q8 q12 _
     (@Tropic.Mag.weak q5 q15 _ q9 q6 _ (Tropic.spot_intro q5 q15 1 q6 11 rfl rfl) q7 _ (Tropic.spot_intro q5 q15 0 q7 11 rfl rfl) q37 (@Tropic.Step.cmp_z q5 _ q6 q7 q8) (@Tropic.Mag.twoMark q5 _)) (@Tropic.checked q5 q15 _ 11 rfl rfl))
   have q40 := Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q15 0 q7 11 rfl rfl) q39
   have q45 := fun (q36 : ¬Tropic.Cmp q5 q9 q6 q14) => have q41 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q15 3 q14 11 rfl rfl) q36 :); have q42 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 0))) q40 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q41 :); have q43 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q15 _ q6 _ q18) _ q42 :);
     (Tropic.Lin.finish q5 q15 false q6 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q5 q15 1 q6 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot
        (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) q43 0
        (@Tropic.checked q5 q15 _ 11 rfl rfl) (@Tropic.Step.cmp_z q5 _ q6 q7 q8) :)
   have q46 := Tropic.Mag.twoMark q5 (Scale.v (Params.basic q2))
   have q47 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 1 q6 11 rfl rfl) _ _ (Tropic.spot_intro q5 q15 3 q14 11 rfl rfl) (Classical.byContradiction q45) (Tropic.Step.cmp_z _ _ _ _ q8) q46
   have q51 := fun (q49 : ¬Tropic.Good q5 true false q7) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q49)
   have q52 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q5 q15 0 q7 11 rfl rfl) (Classical.byContradiction q51)
   have q53 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q15 _ q14 _ q19) (Tropic.Pack.spot (Nat.pow 11 0)) q52
   have q58 := fun (q56 : Tropic.Good q5 true true q14) => @Iff.mp (1 < q6) _ (Tropic.Op.ltNot q5 q7 q6) (@And.left _ _ (@Params.ledge_gaps q2)) (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q6 q7) q56)
   have q64 := fun (q61 : Tropic.Good q5 false false q14) => have q62 := (@Iff.mpr _ (Tropic.Good q5 true true q14) (Tropic.Op.leSub q5 q6 q7) (Tropic.Step.of_zero _ _ true q61) :);
     (@Iff.mp (1 < q6) _ (Tropic.Op.ltNot q5 q7 q6) (And.left (Params.ledge_gaps q2)) q62 :)
   have q68 := fun (q1 : ¬Params.Slim q2 x) => have q24 := (fun (q22 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 x q6)) => q1 (@And.intro _ _ (@And.left _ _ h) (@Iff.mpr _ _ (@Tropic.Op.leSub q5 x q6)
     (@Tropic.Step.sign_cover q5 _ q22))) :); have q25 := (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q16 (Classical.byContradiction q24) :); have q30 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 4)) q25 (Tropic.Pack.spot
     (Nat.pow 11 3)) q29 :); have q32 := (fun (q13 : ¬Tropic.Cmp q5 q9 q7 x) => have q20 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q15 2 x 11 rfl rfl) q13 :); have q21 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q7 _ q19) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q20 :); (Tropic.Lin.finish q5 q15 true q7 true (Tropic.Pack.spot (Nat.pow 11 0)) (@Tropic.spot_intro q5 _ 0 q7 11 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Lin.plus _ _ _ _ _ q21 _ q30) 0 (@Tropic.checked q5 q15 _ 11 rfl rfl) (Tropic.Step.pos_one q5) :) :); have q33 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q32) q12 :); have q35 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 2 x 11 rfl rfl) _ _ (Tropic.spot_intro q5 q15 0 q7 11 rfl rfl) (And.right h) q33 q34 :); have q60 := (fun
     (q48 : ¬Tropic.Cmp q5 q9 q14 x) => have q54 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q15 2 x 11 rfl rfl) q48 :); have q55 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q54
     (Tropic.Pack.spot (Nat.pow 11 4)) (@Tropic.Lin.ofGood q5 q15 _ q14 _ _ _ q16 (Classical.byContradiction q24)) :); (Tropic.Lin.finish q5 q15 true q14 true (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.spot_intro q5 q15 3 q14 11 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))) (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Lin.plus _ _ _ _ _ q53 _ q55) 0 (@Tropic.checked q5 q15 _ 11 rfl rfl) q58 :) :); have q65 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q5 q15 3 q14 11 rfl rfl) _ _ (Tropic.spot_intro q5 q15 2 x 11 rfl rfl) (Classical.byContradiction q60) q64 q46 :); have q66 := (Tropic.Mag.plus _ _ _ _ q35 _ (Tropic.Mag.plus _ _ _ _ q47 _ q65) :);
     have q67 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 11 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) q8 q12 _ q66 (@Tropic.checked q5 q15 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q67 :)
   exact Classical.byContradiction q68)
theorem width {x} (h : b.sheets.Width x) : z.Width x := z.slim_width (b.slim h)
theorem wide {x} (h : b.sheets.Wide x) : z.Wide x := ⟨b.width h.width,h.2⟩

theorem near {x y} (h : x ≤ₐ[b.sheets.sharp.v] y) : Params.Near x y := by
  change x ≤ₐ[(EjS 54).v] y at h
  (set_option backward.isDefEq.respectTransparency false in
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := (Ej 30)⁻¹
   let q6 := Tropic.Op.sub q4 x (y + q5)
   let q7 := Q 510000000
   let q8 : (Tropic.Basis q4) := { base := 17, env := Tropic.fork q4 7 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => max (x - y) 0) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => Ej 30) fun h => q5))
                                     (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 (Ej 30)) fun h => Ej 54) (Tropic.fork q4 6 (fun h => y) fun h => y + q5))) (Tropic.fork q4 11 (Tropic.fork q4 9 (Tropic.fork q4 8
     (fun h => q6) fun h => x) (Tropic.fork q4 10 (fun h => x - y) fun h => Tropic.Op.sub q4 (max (x - y) 0) (x - y))) (Tropic.fork q4 13 (Tropic.fork q4 12 (fun h => Tropic.Op.sub q4 (Ej 0) (Ej 30)) fun h => Ej 0) (Tropic.fork q4 14
     (fun h => Tropic.Op.sub q4 (Ej 0) q7) fun h => q7))) }
   have q9 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q8 6 y 17 rfl rfl) _ _ (Tropic.spot_intro q4 q8 3 q5 17 rfl rfl) _ _ (Tropic.spot_intro q4 q8 7 (y + q5) 17 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) (y + q5))
   have q10 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q8 8 q6 17 rfl rfl) _ _ (Tropic.spot_intro q4 q8 7 (y + q5) 17 rfl rfl) _ _ (Tropic.spot_intro q4 q8 9 x 17 rfl rfl) (Tropic.Op.subRow q4 x (y + q5))
   have q11 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q9) _ (Tropic.Lin.rzNeg _ _ _ q10)
   have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q8 10 (x - y) 17 rfl rfl) _ _ (Tropic.spot_intro q4 q8 6 y 17 rfl rfl) _ _ (Tropic.spot_intro q4 q8 9 x 17 rfl rfl) (Tropic.Op.subRow q4 x y)
   have q13 := Tropic.Lin.rzPlus _ _ _ q12 _ (@Tropic.Lin.rzNeg q4 q8 _ (@Tropic.Lin.radd q4 q8 _ _ (@Tropic.spot_intro q4 q8 11 _ 17 rfl rfl) _ _ (Tropic.spot_intro q4 q8 10 (x - y) 17 rfl rfl) _ _ (@Tropic.spot_intro q4 q8 0 _ 17 rfl rfl)
     (@Tropic.Op.subRow q4 _ _)))
   have q14 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzPlus _ _ _ q11 _ q13)
   have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q8 _ _ (@Tropic.spot_intro q4 q8 12 _ 17 rfl rfl) _ _ (@Tropic.spot_intro q4 q8 2 _ 17 rfl rfl) _ _ (@Tropic.spot_intro q4 q8 13 _ 17 rfl rfl) (@Tropic.Op.subRow q4 _ _)) _
     (@Tropic.Lin.rzNeg q4 q8 _ (@Tropic.Lin.radd q4 q8 _ _ (@Tropic.spot_intro q4 q8 14 _ 17 rfl rfl) q7 _ (Tropic.spot_intro q4 q8 15 q7 17 rfl rfl) _ _ (@Tropic.spot_intro q4 q8 13 _ 17 rfl rfl) (@Tropic.Op.subRow q4 _ q7)))
   have q20 := Tropic.spot_intro q4 q8 12 (Tropic.Op.sub q4 (Ej 0) (Ej 30)) 17 rfl rfl
   have q21 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (Ej 0) (Ej 30))) (Tropic.Op.leSub q4 (Ej 0) (Ej 30)) (@And.left _ _ (@Ej_trigger _))
   have q22 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 (Ej 0) q7)) (Tropic.Op.eqSub q4 (Ej 0) q7) (And.left (And.right (Ej_trigger 54)))
   have q23 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (@Tropic.spot_intro q4 q8 14 _ 17 rfl rfl) (Tropic.Step.of_zero _ _ false q22)
   have q24 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 12))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q20 q21) (Tropic.Pack.spot (Nat.pow 17 14)) q23
   have q26 := fun (q16 : ¬Tropic.Promo q4 true q7 (Ej 30)) => have q18 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q8 2 (Ej 30) 17 rfl rfl) q16 :); have q19 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q7 _ q17) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))) q18 :);
     (Tropic.Lin.finish q4 q8 true q7 true (Tropic.Pack.spot (Nat.pow 17 15)) (Tropic.spot_intro q4 q8 15 q7 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 17 12)) (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 13)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 14)) (Tropic.Pack.spot (Nat.pow 17 15)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 13)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 12))) (Tropic.Pack.spot (Nat.pow 17 14))))
        (Tropic.Lin.plus _ _ _ _ _ q19 _ q24) 0 (@Tropic.checked q4 q8 _ 17 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ q7) (@And.left _ _ (@Q_large _))) :)
   have q28 := fun (q15 : ¬Tropic.Good q4 true false q5) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q26) (@Iff.mp _ _ (@Tropic.Step.inv_good q4 _ q5 rfl _ _) (@Tropic.Step.sign_cover q4 q5 q15))
   have q29 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (Tropic.spot_intro q4 q8 3 q5 17 rfl rfl) (Classical.byContradiction q28)
   have q30 := Tropic.Lin.plus _ _ _ _ _ q14 (Tropic.Pack.spot (Nat.pow 17 3)) q29
   have q31 := Tropic.spot_intro q4 q8 0 (max (x - y) 0) 17 rfl rfl
   have q32 := Tropic.Lin.ofGood _ _ true q6 false _ _ (@Tropic.spot_intro q4 q8 11 _ 17 rfl rfl) (Tropic.Op.maxX q4 (x - y) (Tropic.Step.zero q4))
   let q42 := Tropic.Step.two q4
   have q43 := Tropic.spot_intro q4 q8 1 (Tropic.Step.one q4) 17 rfl rfl
   have q44 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q43)
   let q45 := Tropic.Mag.join q4 (Scale.v (EjS 54)) (Ej 30)
   have q46 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 30 rfl)
   have q47 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 0) (Ej 30) (Tropic.Step.one q4)) (@Iff.refl _) q46
   have q48 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q4 q8 2 (Ej 30) 17 rfl rfl) _ _ (Tropic.spot_intro q4 q8 3 q5 17 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q47)
   have q49 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q45 _ q44) _ (Tropic.Mag.ofUnit _ _ q45 _ q48)
   have q50 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q4 q45)
   have q51 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q4 q8 4 _ 17 rfl rfl) q50
   have q58 := Tropic.Lin.ofGood _ _ true q5 false _ _ (@Tropic.spot_intro q4 q8 11 _ 17 rfl rfl) (Tropic.Op.maxX q4 (x - y) (Tropic.Step.zero q4))
   have q62 := fun (q60 : Tropic.Good q4 true true q5) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q26) (@Iff.mp _ _ (@Tropic.Step.inv_good q4 _ q5 rfl _ _) q60)
   have q67 := fun (q65 : Tropic.Good q4 false false q5) => Tropic.Step.cmp_z _ _ _ _ q47 (@Iff.mp _ _ (@Tropic.Step.inv_good q4 _ q5 rfl _ _) q65)
   have q71 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v (EjS 54)) (Tropic.Step.one q4) (max (x - y) 0)) (@Iff.refl _) h
   have q72 := Tropic.checked q4 q8 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 1))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.spot (Nat.pow 17 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 17 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3)))))))) 17 rfl rfl
   have q74 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 30) 54 rfl)
   have q75 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 30) (Ej 54) (Tropic.Step.one q4)) (@Iff.refl _) q74
   have q76 := Tropic.Step.cmp_link q4 (Scale.v (EjS 54)) (Ej 54) (Tropic.Step.one q4) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q75)
   have q77 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q4 q45)
   have q78 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q8 5 (Ej 54) 17 rfl rfl) _ _ q43 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q75) q77
   have q79 := Tropic.checked q4 q8 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 17 5))))) 17 rfl rfl
   have q80 := Tropic.Mag.forceOut _ _ _ _ _ _ q43 _ _ (Tropic.spot_intro q4 q8 5 (Ej 54) 17 rfl rfl) q75 q76 _ q78 q79
   have q82 := fun (q1 : ¬Params.Near x y) => have q35 := (fun (q34 : Tropic.Good q4 true true q6) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 x _) q34) :); have q37 := (fun (q2 : ¬Tropic.Promo q4 true q6 (max (x - y) 0)) =>
     have q33 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q31 q2) (Tropic.Pack.spot (Nat.pow 17 11)) q32 :); (Tropic.Lin.finish q4 q8 true q6 true (Tropic.Pack.spot
     (Nat.pow 17 8)) (@Tropic.spot_intro q4 _ 8 q6 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot
     (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 9)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 10)) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 9)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 11)) (Tropic.Pack.spot (Nat.pow 17 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))))))) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 0))) (Tropic.Pack.spot (Nat.pow 17 11)))) (Tropic.Lin.plus _ _ _ _ _ q30 _ q33) 0 (@Tropic.checked q4 q8 _ 17 rfl rfl) q35 :) :); have q38 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q37) :);
     have q41 := (fun (q39 : Tropic.Good q4 false false q6) => have q40 := (@Iff.mpr _ (Tropic.Good q4 true true q6) (Tropic.Op.leSub q4 x (y + q5)) (Tropic.Step.of_zero _ _ true q39) :); (q1 q40 :) :); have q55 := (fun
     (q53 : ¬Tropic.Good q4 true false q6) => q1 (@Iff.mpr _ _ (Tropic.Op.leSub q4 x (y + q5)) (@Tropic.Step.sign_cover q4 q6 q53)) :); have q56 := (Tropic.Lin.ofGood _ _ _ q5 _ _ _ (Tropic.spot_intro q4 q8 8 q6 17 rfl rfl)
     (Classical.byContradiction q55) :); have q57 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q8 _ q5 _ (Tropic.Lin.rzPlus _ _ _ q11 _ q13)) (Tropic.Pack.spot (Nat.pow 17 8)) q56 :); have q64 := (fun (q52 : ¬Tropic.Cmp q4 q42 q5
     (max (x - y) 0)) => have q59 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q31 q52) (Tropic.Pack.spot (Nat.pow 17 11)) q58 :);
     (Tropic.Lin.finish q4 q8 true q5 true (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.spot_intro q4 q8 3 q5 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8))
     (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 9)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 10)) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 17 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 11)) (Tropic.Pack.spot (Nat.pow 17 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))))))) (Tropic.Pack.spot
     (Nat.pow 17 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))) (Tropic.Pack.spot (Nat.pow 17 11)))) (Tropic.Lin.plus _ _ _ _ _ q57 _ q59) 0 (@Tropic.checked q4 q8 _ 17 rfl rfl) q62 :) :);
     have q68 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q8 3 q5 17 rfl rfl) _ _ q31 (Classical.byContradiction q64) q67 (Tropic.Mag.twoMark q4 q45) :); have q69 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 q8 q45 q42 _ _
     (Tropic.spot_intro q4 q8 2 (Ej 30) 17 rfl rfl) _ _ (@Tropic.spot_intro q4 q8 4 _ 17 rfl rfl) (@Tropic.Step.cost_lb q4 _) (Tropic.Step.cmp_z _ _ _ _ q47) (@Tropic.Mag.twoMark q4 q45)) _ q68 :); have q70 := (Tropic.Mag.plus _ _ _ _ q49 _
     (Tropic.Mag.plus _ _ _ _ q51 _ q69) :); have q73 := (Tropic.Mag.forceOut _ _ _ _ _ _ q31 _ _ q43 q71 (Tropic.Step.cmp_link _ q42 _ _ q38 q41) _ q70 q72 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q73 q80) :)
   exact Classical.byContradiction q82)
theorem near_le {x y} (h : x ≤ₐ[b.sheets.sharp.v] y) : x ≤ₐ[z.sharp.v] y :=
  z.near (b.near h)
theorem near_eq {x y} (h : x =ₐ[b.sheets.sharp.v] y) : x =ₐ[z.sharp.v] y := by
  have := b.near_le (show x ≤ₐ[b.sheets.sharp.v] y by (set_option backward.isDefEq.respectTransparency false in
                                                       rename_i qi1
                                                       let q2 := Scale.v (sheets b).sharp
                                                       let q3 := max (x - y) 0
                                                       have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                       let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                       let q6 := Tropic.Step.one q5
                                                       have q7 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 q3 (Tropic.Step.zero q5)) (Tropic.fork q5 1 (fun h =>
                                                                                            Tropic.Step.zero q5) fun h => q3)) (Tropic.fork q5 3 (fun h => Tropic.Op.sub q5 q3 (x - y)) (Tropic.fork q5 4 (fun h => x - y) fun h => q6)) }) 0
                                                         (Tropic.Op.sub q5 q3 (Tropic.Step.zero q5)) 7 rfl rfl
                                                       have q8 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 q3 (Tropic.Step.zero q5)) (Tropic.fork q5 1 (fun h =>
                                                                                            Tropic.Step.zero q5) fun h => q3)) (Tropic.fork q5 3 (fun h => Tropic.Op.sub q5 q3 (x - y)) (Tropic.fork q5 4 (fun h => x - y) fun h => q6)) }) 1
                                                         (Tropic.Step.zero q5) 7 rfl rfl
                                                       have q9 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 q3 (Tropic.Step.zero q5)) (Tropic.fork q5 1 (fun h =>
                                                                                            Tropic.Step.zero q5) fun h => q3)) (Tropic.fork q5 3 (fun h => Tropic.Op.sub q5 q3 (x - y)) (Tropic.fork q5 4 (fun h => x - y) fun h =>
                                                         q6)) }) 2 q3 7 rfl rfl
                                                       have q10 := Tropic.Lin.radd _ _ _ _ q7 _ _ q8 _ _ q9 (Tropic.Op.subRow q5 q3 (Tropic.Step.zero q5))
                                                       have q11 := Tropic.Lin.ofZero _ _ false q3 _ (Tropic.Lin.rzNeg _ _ _ q10)
                                                       let q13 := Tropic.Step.two q5
                                                       have q14 := Tropic.Lin.ofZero _ _ false q3 _ (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 3 _ 7 rfl rfl) _ _
                                                         (@Tropic.spot_intro q5 _ 4 _ 7 rfl rfl) q3 _ q9 (@Tropic.Op.subRow q5 q3 _)))
                                                       have q18 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v (sheets b).h) (Scale.v (sheets b).G) q6) (@Iff.refl _) (@And.left _ _ (@Settings.on_h _))
                                                       have q19 := Tropic.Step.cmp_link q5 q2 (Scale.v (sheets b).G) q6 (@And.right _ _ (@And.right _ _ (@Settings.on_G _))) (Tropic.Step.cmp_z _ _ _ _ q18)
                                                       have q21 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 q3 (Tropic.Step.zero q5)) (Tropic.fork q5 1 (fun h =>
                                                                                             Tropic.Step.zero q5) fun h => q3)) (Tropic.fork q5 3 (fun h => Tropic.Op.sub q5 q3 (x - y)) (Tropic.fork q5 4 (fun h => x - y) fun h => q6)) }) 4
                                                         (x - y) 7 rfl rfl
                                                       have q22 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 q3 (Tropic.Step.zero q5)) (Tropic.fork q5 1 (fun h =>
                                                                                             Tropic.Step.zero q5) fun h => q3)) (Tropic.fork q5 3 (fun h => Tropic.Op.sub q5 q3 (x - y)) (Tropic.fork q5 4 (fun h => x - y) fun h =>
                                                         q6)) }) 5 q6 7 rfl rfl
                                                       have q23 := @Iff.mp _ (¬Tropic.Cmp q5 q2 q6 (x - y)) (@Iff.refl _) h
                                                       have q25 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 q3 (Tropic.Step.zero q5)) (Tropic.fork q5 1 (fun h =>
                                                                                          Tropic.Step.zero q5) fun h => q3)) (Tropic.fork q5 3 (fun h => Tropic.Op.sub q5 q3 (x - y)) (Tropic.fork q5 4 (fun h => x - y) fun h => q6)) })
                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                         (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
                                                       have q28 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 q3 (Tropic.Step.zero q5)) (Tropic.fork q5 1 (fun h =>
                                                                                             Tropic.Step.zero q5) fun h => q3)) (Tropic.fork q5 3 (fun h => Tropic.Op.sub q5 q3 (x - y)) (Tropic.fork q5 4 (fun h => x - y) fun h => q6)) }) 3
                                                         (Tropic.Op.sub q5 q3 (x - y)) 7 rfl rfl
                                                       have q36 := fun (q1 : ¬AlmostLE q2 x y) => have q17 := (fun (q16 : ¬Tropic.Cmp q5 q2 q6 q3) => q1 (@Iff.mpr _ _ (@Iff.refl _) q16) :); have q20 := (Tropic.Step.cmp_link _ _ _ _
                                                         (Classical.byContradiction q17) q19 :); have q27 := (fun (q15 : Tropic.Cmp q5 q13 q3 (x - y)) => have q24 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 _ q2 q2 q6 _ q22 q3 _ q9
                                                         (Classical.byContradiction q17) q19 (@Tropic.Mag.rootMark q5 q2)) _ (@Tropic.Mag.weak q5 _ q2 q13 q3 _ q9 _ _ q21 q15 q20 (@Tropic.Mag.twoMark q5 q2)) :);
                                                         have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ q21 _ _ q22 q23 (Tropic.Step.cmp_link _ _ _ _ q15 q20) _ q24 q25 :); (Tropic.Mag.finish _ _ q26 :) :); have q31 := (fun
                                                         (q12 : ¬Tropic.Cmp q5 q13 q3 (Tropic.Op.sub q5 q3 (x - y))) => have q29 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 4)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q21 q27)
                                                         (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q28 q12) :); (Tropic.Lin.finish q5
                                                         ({ base := 7, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 q3 (Tropic.Step.zero q5)) (Tropic.fork q5 1 (fun h => Tropic.Step.zero q5) fun h => q3))
                                                              (Tropic.fork q5 3 (fun h => Tropic.Op.sub q5 q3 (x - y)) (Tropic.fork q5 4 (fun h => x - y) fun h => q6)) }) false q3 false (Tropic.Pack.spot (Nat.pow 7 2)) q9 (Tropic.Pack.plus
                                                         (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))
                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 4)) (Tropic.Pack.spot (Nat.pow 7 3)))) (Tropic.Lin.plus _ _ _ _ _ q14 _ q29) 0 (@Tropic.checked q5 _ _ 7 rfl rfl) q20 :) :);
                                                         have q32 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q31) q20 :); have q33 := (Tropic.Op.maxComp q5 (x - y) (Tropic.Step.zero q5) q32 :);
                                                         have q34 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Lin.ofGood _ _ false q3 false _ _ q8 rfl) (Tropic.Pack.spot (Nat.pow 7 0))
                                                         (Tropic.Lin.ofGood _ _ false q3 false _ _ q7 q33) :); (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q11 _ q34) 0
                                                                                                                  (@Tropic.checked q5 _ _ 7 rfl rfl) q20 :)
                                                       exact Classical.byContradiction q36))
  have := b.near_le (show y ≤ₐ[b.sheets.sharp.v] x by (set_option backward.isDefEq.respectTransparency false in
                                                       rename_i qi1
                                                       let q2 := Scale.v (sheets b).sharp
                                                       have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                       let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                       let q6 := Tropic.Step.two q5
                                                       let q7 := max (y - x) 0
                                                       let q8 := Tropic.Step.one q5
                                                       let q9 := Tropic.Op.sub q5 q7 (y - x)
                                                       let q10 : (Tropic.Basis q5) := { base := 13, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => x - y) fun h => q8) (Tropic.fork q5 2 (fun h => q7) fun h => y - x))
                                                                                          (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => x) fun h => y) (Tropic.fork q5 6 (fun h => q9) (Tropic.fork q5 7 (fun h => Tropic.Op.sub q5 q7
                                                         (Tropic.Step.zero q5)) fun h => Tropic.Step.zero q5))) }
                                                       have q11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q10 6 q9 13 rfl rfl) _ _ (Tropic.spot_intro q5 q10 3 (y - x) 13 rfl rfl) _ _ (Tropic.spot_intro q5 q10 2 q7 13 rfl rfl)
                                                         (Tropic.Op.subRow q5 q7 (y - x))
                                                       have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q10 0 (x - y) 13 rfl rfl) _ _ (Tropic.spot_intro q5 q10 5 y 13 rfl rfl) _ _ (Tropic.spot_intro q5 q10 4 x 13 rfl rfl)
                                                         (Tropic.Op.subRow q5 x y)
                                                       have q13 := Tropic.Lin.rzPlus _ _ _ q11 _ (Tropic.Lin.rzNeg _ _ _ q12)
                                                       have q14 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 3 _ 13 rfl rfl) x _ (@Tropic.spot_intro q5 _ 4 x 13 rfl rfl) y _
                                                         (@Tropic.spot_intro q5 _ 5 y 13 rfl rfl) (@Tropic.Op.subRow q5 y x))) _ q13
                                                       let q18 := z.toSettings
                                                       have q19 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q18.h) (Scale.v q18.G) q8) (@Iff.refl _) (@And.left _ _ (@Settings.on_h _))
                                                       have q20 := Tropic.Step.cmp_link q5 (Scale.v q18.sharp) (Scale.v q18.G) q8 (@And.right _ _ (@And.right _ _ (@Settings.on_G _))) (Tropic.Step.cmp_z _ _ _ _ q19)
                                                       have q23 := Tropic.spot_intro q5 q10 8 (Tropic.Step.zero q5) 13 rfl rfl
                                                       have q39 := @Iff.mp _ (¬Tropic.Cmp q5 q2 q8 (x - y)) (@Iff.refl _) h
                                                       have q42 := Tropic.checked q5 q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap
                                                         (Tropic.Pack.spot (Nat.pow 13 2)))))) 13 rfl rfl
                                                       have q44 := fun (q1 : ¬AlmostLE q2 y x) => have q17 := (fun (q16 : ¬Tropic.Cmp q5 q2 q8 q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q16) :); have q21 := (Tropic.Step.cmp_link _ _ _ _
                                                         (Classical.byContradiction q17) q20 :); have q29 := (fun (q22 : ¬Tropic.Good q5 false false q9) => have q24 := (Tropic.Op.maxComp q5 (y - x) (Tropic.Step.zero q5) q22 :);
                                                         have q25 := (Tropic.Lin.ofGood _ _ false q7 true _ _ (@Tropic.spot_intro q5 q10 7 _ 13 rfl rfl) q24 :); have q26 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 13 8))) (Tropic.Lin.ofGood _ _ false q7 true _ _ q23 rfl) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7))) q25 :); have q27 := (Tropic.Lin.plus _ _ _ _ _
                                                         (@Tropic.Lin.ofZero q5 q10 _ q7 _ (@Tropic.Lin.radd q5 q10 _ _ (@Tropic.spot_intro q5 q10 7 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q5 q10 8 _ 13 rfl rfl) q7 _
                                                         (Tropic.spot_intro q5 q10 2 q7 13 rfl rfl) (@Tropic.Op.subRow q5 q7 _))) _ q26 :); (Tropic.Lin.finish q5 q10 false q7 true (Tropic.Pack.spot (Nat.pow 13 2))
                                                         (Tropic.spot_intro q5 q10 2 q7 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 7)) (Tropic.Pack.spot (Nat.pow 13 8))) (Tropic.Pack.swap
                                                         (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7))))) q27 0
                                                         (@Tropic.checked q5 q10 _ 13 rfl rfl) q21 :) :); have q31 := (fun (q15 : Tropic.Cmp q5 q6 q7 q9) => Tropic.Step.cmp_link _ _ _ _ q15 q21 (Classical.byContradiction q29) :);
                                                         have q32 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q10 6 q9 13 rfl rfl) q31 :); have q37 := (fun (q3 : ¬Tropic.Cmp q5 q6 q7 (x - y)) =>
                                                         have q33 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q10 0 (x - y) 13 rfl rfl) q3 :); have q34 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 13 6))) q32 (Tropic.Pack.spot (Nat.pow 13 0)) q33 :); have q35 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q7 _ q14) _ q34 :);
                                                         (Tropic.Lin.finish q5 q10 false q7 true (Tropic.Pack.spot (Nat.pow 13 2)) (@Tropic.spot_intro q5 _ 2 q7 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.swap
                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))))) (Tropic.Pack.plus
                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.spot (Nat.pow 13 0)))) q35 0 (@Tropic.checked q5 q10 _ 13 rfl rfl) q21 :) :);
                                                         have q38 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q37) q21 :); have q40 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q10 1 q8 13 rfl rfl) _ _
                                                         (Tropic.spot_intro q5 q10 2 q7 13 rfl rfl) (Classical.byContradiction q17) q20 (Tropic.Mag.rootMark q5 q2) :); have q41 := (Tropic.Mag.weak _ _ _ _ _ _
                                                         (Tropic.spot_intro q5 q10 2 q7 13 rfl rfl) _ _ (Tropic.spot_intro q5 q10 0 (x - y) 13 rfl rfl) (Classical.byContradiction q37) q21 (Tropic.Mag.twoMark q5 q2) :);
                                                         have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q10 0 (x - y) 13 rfl rfl) _ _ (Tropic.spot_intro q5 q10 1 q8 13 rfl rfl) q39 q38 _
                                                         (Tropic.Mag.plus _ _ _ _ q40 _ q41) q42 :); (Tropic.Mag.finish _ _ q43 :)
                                                       exact Classical.byContradiction q44))
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 := Scale.v z.sharp
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := x - y
   let q7 := Tropic.Step.one q5
   let q8 := max q6 0
   let q9 := Tropic.Op.sub q5 q8 q6
   let q10 := Tropic.Step.zero q5
   let q11 : (Tropic.Basis q5) := { base := 13, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => max (y - x) 0) fun h => q7) (Tropic.fork q5 2 (fun h => q6) (Tropic.fork q5 3 (fun h => y) fun h => x))) (Tropic.fork q5 7
     (Tropic.fork q5 5 (fun h => y - x) (Tropic.fork q5 6 (fun h => Tropic.Op.sub q5 (max (y - x) 0) (y - x)) fun h => q9)) (Tropic.fork q5 8 (fun h => q8) (Tropic.fork q5 9 (fun h => Tropic.Op.sub q5 q8 q10) fun h => q10))) }
   have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q11 5 (y - x) 13 rfl rfl) _ _ (Tropic.spot_intro q5 q11 4 x 13 rfl rfl) _ _ (Tropic.spot_intro q5 q11 3 y 13 rfl rfl) (Tropic.Op.subRow q5 y x)
   have q13 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q5 q11 _ _ (@Tropic.spot_intro q5 q11 6 _ 13 rfl rfl) _ _ (Tropic.spot_intro q5 q11 5 (y - x) 13 rfl rfl) _ _ (@Tropic.spot_intro q5 q11 0 _ 13 rfl rfl) (@Tropic.Op.subRow q5 _ _))
   have q14 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 _ q6 _ (@Tropic.spot_intro q5 _ 2 q6 13 rfl rfl) y _ (@Tropic.spot_intro q5 _ 3 y 13 rfl rfl) x _ (@Tropic.spot_intro q5 _ 4 x 13 rfl rfl) (@Tropic.Op.subRow q5 x y)) _
     (Tropic.Lin.rzPlus _ _ _ q12 _ q13)
   have q15 := Tropic.spot_intro q5 q11 0 (max (y - x) 0) 13 rfl rfl
   have q16 := Tropic.Lin.ofGood _ _ true q6 false _ _ (@Tropic.spot_intro q5 q11 6 _ 13 rfl rfl) (Tropic.Op.maxX q5 (y - x) q10)
   have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q11 _ (@Tropic.Lin.radd q5 q11 q9 _ (Tropic.spot_intro q5 q11 7 q9 13 rfl rfl) q6 _ (@Tropic.spot_intro q5 q11 2 q6 13 rfl rfl) q8 _ (@Tropic.spot_intro q5 q11 8 q8 13 rfl rfl)
     (@Tropic.Op.subRow q5 q8 q6))) _ (@Tropic.Lin.radd q5 q11 _ _ (@Tropic.spot_intro q5 q11 9 _ 13 rfl rfl) q10 _ (@Tropic.spot_intro q5 q11 10 q10 13 rfl rfl) q8 _ (@Tropic.spot_intro q5 q11 8 q8 13 rfl rfl)
     (@Tropic.Op.subRow q5 q8 q10))
   have q21 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q10)
   have q22 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q5 q11 10 q10 13 rfl rfl) q21
   have q23 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q20) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 10))) q22
   let q26 := Tropic.Step.two q5
   have q30 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v (sheets b).h) (Scale.v (sheets b).G) q7) (@Iff.refl _) (@And.left _ _ (@Settings.on_h _))
   have q31 := Tropic.Step.cmp_link q5 (Scale.v (sheets b).sharp) (Scale.v (sheets b).G) q7 (@And.right _ _ (@And.right _ _ (@Settings.on_G _))) (Tropic.Step.cmp_z _ _ _ _ q30)
   have q55 := @Iff.mp _ (¬Tropic.Cmp q5 q2 q7 (max (y - x) 0)) (@Iff.refl _) this
   have q58 := Tropic.checked q5 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))) 13 rfl rfl
   have q60 := fun (q1 : ¬AlmostEq q2 x y) => have q29 := (fun (q28 : ¬Tropic.Cmp q5 q2 q7 q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q28) :); have q32 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q29) q31 :); have q34 := (fun
     (q27 : Tropic.Cmp q5 q26 q6 q8) => have q33 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q11 8 q8 13 rfl rfl) _ _ (Tropic.spot_intro q5 q11 1 q7 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) qi2)
     (Tropic.Step.cmp_link _ _ _ _ q27 q32) _ (@Tropic.Mag.plus q5 q11 q2 _ (@Tropic.Mag.weak q5 q11 q2 q2 q7 _ (Tropic.spot_intro q5 q11 1 q7 13 rfl rfl) q6 _ (Tropic.spot_intro q5 q11 2 q6 13 rfl rfl) (Classical.byContradiction q29) q31
     (@Tropic.Mag.rootMark q5 q2)) _ (@Tropic.Mag.weak q5 q11 q2 q26 q6 _ (Tropic.spot_intro q5 q11 2 q6 13 rfl rfl) q8 _ (Tropic.spot_intro q5 q11 8 q8 13 rfl rfl) q27 q32 (@Tropic.Mag.twoMark q5 q2)))
     (@Tropic.checked q5 q11 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q33 :) :); have q35 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q11 8 q8 13 rfl rfl) q34 :); have q40 := (fun (q25 : ¬Tropic.Cmp q5 q26 q6 q9) =>
     have q36 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q11 7 q9 13 rfl rfl) q25 :); have q37 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 8)) q35 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 13 7))) q36 :); have q38 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q11 _ q6 _ (@Tropic.Lin.radd q5 q11 q9 _ (Tropic.spot_intro q5 q11 7 q9 13 rfl rfl) q6 _ (Tropic.spot_intro q5 q11 2 q6 13 rfl rfl) q8 _
     (@Tropic.spot_intro q5 q11 8 q8 13 rfl rfl) (@Tropic.Op.subRow q5 q8 q6))) _ q37 :); (Tropic.Lin.finish q5 q11 false q6 false (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.spot_intro q5 q11 2 q6 13 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 7)) (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 8)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 13 7))))) q38 0 (@Tropic.checked q5 q11 _ 13 rfl rfl) q32 :) :); have q41 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q40) q32 :); have q42 := (Tropic.Step.of_zero _
     (Tropic.Op.sub q5 q8 q10) true (Tropic.Op.maxComp q5 q6 q10 q41) :); have q43 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ (@Tropic.spot_intro q5 q11 9 _ 13 rfl rfl) q42 :); have q48 := (fun (q45 : Tropic.Good q5 true true q9) =>
     have q46 := (Tropic.Step.sign_zero _ q9 (Tropic.Op.maxX q5 q6 q10) q45 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q40) q32 q46 :) :); have q50 := (fun (q19 : ¬Tropic.Promo q5 false q9 q6) =>
     have q24 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q11 2 q6 13 rfl rfl) q19 :); have q44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 2)) q24 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 9))) q43 :);
     (Tropic.Lin.finish q5 q11 true q9 true (Tropic.Pack.spot (Nat.pow 13 7)) (Tropic.spot_intro q5 q11 7 q9 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 13 7)) (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 9)) (Tropic.Pack.spot (Nat.pow 13 10)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 10)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 9)))))
     (Tropic.Lin.plus _ _ _ _ _ q23 _ q44) 0 (@Tropic.checked q5 q11 _ 13 rfl rfl) q48 :) :); have q51 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q50) :); have q53 := (fun (q3 : ¬Tropic.Promo q5 true q6 (max
     (y - x) 0)) => have q17 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q15 q3) (Tropic.Pack.spot (Nat.pow 13 6)) q16 :); have q18 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q6 _ q14) _ q17 :); (Tropic.Lin.finish q5 q11 true q6 false (Tropic.Pack.spot (Nat.pow 13 2)) (@Tropic.spot_intro q5 _ 2 q6 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot
     (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 13 0))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.spot (Nat.pow 13 6)))) q18 0 (@Tropic.checked q5 q11 _ 13 rfl rfl) q51 :) :); have q54 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q53) :); have q56 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q11 1 q7 13 rfl rfl) _ _ (Tropic.spot_intro q5 q11 2 q6 13 rfl rfl) (Classical.byContradiction q29) q31 (Tropic.Mag.rootMark q5 q2) :);
     have q57 := (Tropic.Mag.weak _ _ _ q26 _ _ (Tropic.spot_intro q5 q11 2 q6 13 rfl rfl) _ _ q15 q54 q32 (Tropic.Mag.twoMark q5 q2) :); have q59 := (Tropic.Mag.forceOut _ _ _ _ _ _ q15 _ _ (Tropic.spot_intro q5 q11 1 q7 13 rfl rfl) q55
     (Tropic.Step.cmp_link _ q26 _ _ q54 q32) _ (Tropic.Mag.plus _ _ _ _ q56 _ q57) q58 :); (Tropic.Mag.finish _ _ q59 :)
   exact Classical.byContradiction q60)

theorem hatch {x y A} (h : b.sheets.Pass x y A) : z.Hatch x y A :=
  ⟨b.slim h.left,b.slim h.right,h.ok,b.near h.covers⟩
theorem pass {x y A} (h : b.sheets.Pass x y A) : z.Pass x y A :=
  z.hatch_pass (b.hatch h)

theorem listB {A} (h : b.sheets.CheapB A) : z.ListB A := by
  change z.basic.Mod (z.priceB A) at h
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := z.toParams
   have q3 := And.left (@And.right _ _ (@And.right _ _ (@Params.ledge_gaps q2)))
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Params.ledge q2
   let q7 := Tropic.Step.one q5
   have q8 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v (Params.basic q2)) q6 q7) (@Iff.refl _) q3
   let q9 := Tropic.Step.two q5
   let q10 := q2.toSettings
   have q11 := @Iff.mp _ (¬Tropic.Cmp q5 q9 (Scale.v q10.G) q7) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
   have q12 := Tropic.Step.cmp_link q5 (Scale.v q10.sharp) (Scale.v q10.G) q7 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q11)
   let q14 := Params.priceB q2 A
   let q15 := Tropic.Op.sub q5 q6 q7
   let q16 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => q6) (Tropic.fork q5 2 (fun h => q14) (Tropic.fork q5 3 (fun h => q15) fun h => Tropic.Op.sub q5 q14 q6)) }
   have q17 := Tropic.spot_intro q5 q16 4 (Tropic.Op.sub q5 q14 q6) 11 rfl rfl
   have q18 := Tropic.Lin.radd _ _ _ _ q17 _ _ (Tropic.spot_intro q5 q16 1 q6 11 rfl rfl) _ _ (Tropic.spot_intro q5 q16 2 q14 11 rfl rfl) (Tropic.Op.subRow q5 q14 q6)
   have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q16 3 q15 11 rfl rfl) _ _ (Tropic.spot_intro q5 q16 0 q7 11 rfl rfl) _ _ (Tropic.spot_intro q5 q16 1 q6 11 rfl rfl) (Tropic.Op.subRow q5 q6 q7)
   have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q18) _ (Tropic.Lin.rzNeg _ _ _ q19)
   have q29 := fun (q27 : ¬Tropic.Good q5 true false q15) => @Iff.mp (1 < q6) _ (Tropic.Op.ltNot q5 q7 q6) (@And.left _ _ (@Params.ledge_gaps q2)) (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q6 q7) (@Tropic.Step.sign_cover q5 q15 q27))
   have q30 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q5 q16 3 q15 11 rfl rfl) (Classical.byContradiction q29)
   have q35 := Tropic.Mag.rootMark q5 (Scale.v (Params.basic q2))
   have q40 := fun (q38 : Tropic.Cmp q5 q9 q6 q7) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q5 q16 _ _ q7 _ (Tropic.spot_intro q5 q16 0 q7 11 rfl rfl) q6 _ (Tropic.spot_intro q5 q16 1 q6 11 rfl rfl) q8 q12 _
     (@Tropic.Mag.weak q5 q16 _ q9 q6 _ (Tropic.spot_intro q5 q16 1 q6 11 rfl rfl) q7 _ (Tropic.spot_intro q5 q16 0 q7 11 rfl rfl) q38 (@Tropic.Step.cmp_z q5 _ q6 q7 q8) (@Tropic.Mag.twoMark q5 _)) (@Tropic.checked q5 q16 _ 11 rfl rfl))
   have q41 := Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q16 0 q7 11 rfl rfl) q40
   have q46 := fun (q37 : ¬Tropic.Cmp q5 q9 q6 q15) => have q42 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q16 3 q15 11 rfl rfl) q37 :); have q43 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 0))) q41 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q42 :); have q44 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q16 _ q6 _ q19) _ q43 :);
     (Tropic.Lin.finish q5 q16 false q6 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q5 q16 1 q6 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot
        (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) q44 0
        (@Tropic.checked q5 q16 _ 11 rfl rfl) (@Tropic.Step.cmp_z q5 _ q6 q7 q8) :)
   have q47 := Tropic.Mag.twoMark q5 (Scale.v (Params.basic q2))
   have q48 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 1 q6 11 rfl rfl) _ _ (Tropic.spot_intro q5 q16 3 q15 11 rfl rfl) (Classical.byContradiction q46) (Tropic.Step.cmp_z _ _ _ _ q8) q47
   have q52 := fun (q50 : ¬Tropic.Good q5 true false q7) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q50)
   have q53 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q5 q16 0 q7 11 rfl rfl) (Classical.byContradiction q52)
   have q54 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q16 _ q15 _ q20) (Tropic.Pack.spot (Nat.pow 11 0)) q53
   have q59 := fun (q57 : Tropic.Good q5 true true q15) => @Iff.mp (1 < q6) _ (Tropic.Op.ltNot q5 q7 q6) (@And.left _ _ (@Params.ledge_gaps q2)) (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q6 q7) q57)
   have q65 := fun (q62 : Tropic.Good q5 false false q15) => have q63 := (@Iff.mpr _ (Tropic.Good q5 true true q15) (Tropic.Op.leSub q5 q6 q7) (Tropic.Step.of_zero _ _ true q62) :);
     (@Iff.mp (1 < q6) _ (Tropic.Op.ltNot q5 q7 q6) (And.left (Params.ledge_gaps q2)) q63 :)
   have q69 := fun (q1 : ¬Params.ListB q2 A) => have q25 := (fun (q23 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 q14 q6)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q14 q6) (@Tropic.Step.sign_cover q5 _ q23)) :);
     have q26 := (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q17 (Classical.byContradiction q25) :); have q31 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 4)) q26 (Tropic.Pack.spot (Nat.pow 11 3)) q30 :); have q33 := (fun
     (q13 : ¬Tropic.Cmp q5 q9 q7 q14) => have q21 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q16 2 q14 11 rfl rfl) q13 :); have q22 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q20) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 11 2))) q21 :); (Tropic.Lin.finish q5 q16 true q7 true (Tropic.Pack.spot (Nat.pow 11 0)) (@Tropic.spot_intro q5 _ 0 q7 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot
     (Nat.pow 11 3)))) (Tropic.Lin.plus _ _ _ _ _ q22 _ q31) 0 (@Tropic.checked q5 q16 _ 11 rfl rfl) (Tropic.Step.pos_one q5) :) :); have q34 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) q12 :);
     have q36 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 2 q14 11 rfl rfl) _ _ (Tropic.spot_intro q5 q16 0 q7 11 rfl rfl) h q34 q35 :); have q61 := (fun (q49 : ¬Tropic.Cmp q5 q9 q15 q14) =>
     have q55 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q16 2 q14 11 rfl rfl) q49 :); have q56 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q55 (Tropic.Pack.spot (Nat.pow 11 4))
     (@Tropic.Lin.ofGood q5 q16 _ q15 _ _ _ q17 (Classical.byContradiction q25)) :); (Tropic.Lin.finish q5 q16 true q15 true (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.spot_intro q5 q16 3 q15 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))) (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 2))) (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Lin.plus _ _ _ _ _ q54 _ q56) 0 (@Tropic.checked q5 q16 _ 11 rfl rfl) q59 :) :); have q66 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 3 q15 11 rfl rfl) _ _
     (Tropic.spot_intro q5 q16 2 q14 11 rfl rfl) (Classical.byContradiction q61) q65 q47 :); have q67 := (Tropic.Mag.plus _ _ _ _ q36 _ (Tropic.Mag.plus _ _ _ _ q48 _ q66) :); have q68 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro _ _ 0 _ 11 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) q8 q12 _ q67 (@Tropic.checked q5 q16 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q68 :)
   exact Classical.byContradiction q69)
theorem cheapB {A} (h : b.sheets.CheapB A) : z.CheapB A := z.listed (b.listB h)
theorem board {m} (h : b.sheets.Valid m) : z.Board m := by
  change z.basic.Mod (z.load m.shift) at h
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := z.toParams
   have q3 := And.left (@And.right _ _ (@And.right _ _ (@Params.ledge_gaps q2)))
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Params.ledge q2
   let q7 := Tropic.Step.one q5
   have q8 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v (Params.basic q2)) q6 q7) (@Iff.refl _) q3
   let q9 := q2.toSettings
   have q10 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v (Params.bigger q2)) q9.bar q7) (@Iff.refl _) (@And.right _ _ (@Params.gaps_bigger q2))
   have q11 := Tropic.Step.cmp_link q5 (Scale.v q9.r) q9.bar q7 (@And.right _ _ (@Settings.on_r _)) (Tropic.Step.cmp_z _ _ _ _ q10)
   let q13 := |Params.load q2 (Mode.shift m)|
   let q14 : (Hy ℝ) := hintCast (Mode.shift m) / hnatCast q9.n
   let q15 := Tropic.Op.sub q5 q13 q14
   let q16 := Tropic.Op.sub q5 q6 q7
   let q17 := Tropic.Op.neg q5 q14
   let q18 : (Tropic.Basis q5) := { base := 15, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => q6) (Tropic.fork q5 2 (fun h => q14) (Tropic.fork q5 3 (fun h => q16) fun h => q15))) (Tropic.fork q5 6
     (Tropic.fork q5 5 (fun h => q17) fun h => Tropic.Step.zero q5) (Tropic.fork q5 7 (fun h => q13) (Tropic.fork q5 8 (fun h => Tropic.Op.sub q5 q13 q17) fun h => Tropic.Op.sub q5 q13 q6))) }
   have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q18 4 q15 15 rfl rfl) _ _ (Tropic.spot_intro q5 q18 2 q14 15 rfl rfl) _ _ (Tropic.spot_intro q5 q18 7 q13 15 rfl rfl) (Tropic.Op.subRow q5 q13 q14)
   have q20 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q5 q18 8 _ 15 rfl rfl) _ _ (Tropic.spot_intro q5 q18 5 q17 15 rfl rfl) _ _ (Tropic.spot_intro q5 q18 7 q13 15 rfl rfl) (Tropic.Op.subRow q5 q13 q17)
   have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q19) _ q20
   have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 5 _ 15 rfl rfl) q14 _ (@Tropic.spot_intro q5 _ 2 q14 15 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 6 _ 15 rfl rfl)
     (@Tropic.Op.negRow q5 q14))) _ q21
   have q23 := Tropic.spot_intro q5 q18 6 (Tropic.Step.zero q5) 15 rfl rfl
   have q24 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q5)
   have q25 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ q23 (Tropic.Step.of_zero _ _ true q24)
   have q26 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q15 _ q22) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) q25
   let q30 := Tropic.Step.two q5
   have q31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q18 _ (@Tropic.Lin.radd q5 q18 _ _ (@Tropic.spot_intro q5 q18 9 _ 15 rfl rfl) q6 _ (@Tropic.spot_intro q5 q18 1 q6 15 rfl rfl) q13 _ (Tropic.spot_intro q5 q18 7 q13 15 rfl rfl)
     (@Tropic.Op.subRow q5 q13 q6))) _ (@Tropic.Lin.rzNeg q5 q18 _ (@Tropic.Lin.radd q5 q18 q16 _ (Tropic.spot_intro q5 q18 3 q16 15 rfl rfl) q7 _ (@Tropic.spot_intro q5 q18 0 q7 15 rfl rfl) q6 _ (@Tropic.spot_intro q5 q18 1 q6 15 rfl rfl)
     (@Tropic.Op.subRow q5 q6 q7)))
   have q32 := Tropic.Lin.ofZero _ _ true q16 _ (Tropic.Lin.rzPlus _ _ _ q19 _ q31)
   have q35 := fun (q33 : ¬Tropic.Good q5 true false q7) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q33)
   have q36 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q5 q18 0 q7 15 rfl rfl) (Classical.byContradiction q35)
   have q37 := Tropic.Lin.plus _ _ _ _ _ q32 (Tropic.Pack.spot (Nat.pow 15 0)) q36
   have q42 := fun (q39 : Tropic.Good q5 false false q16) => have q40 := (@Iff.mpr _ (Tropic.Good q5 true true q16) (Tropic.Op.leSub q5 q6 q7) (Tropic.Step.of_zero _ _ true q39) :);
     (@Iff.mp (1 < q6) _ (Tropic.Op.ltNot q5 q7 q6) (And.left (Params.ledge_gaps q2)) q40 :)
   have q46 := Tropic.Lin.ofZero _ _ false q6 _ (@Tropic.Lin.rzNeg q5 q18 _ (@Tropic.Lin.radd q5 q18 q16 _ (Tropic.spot_intro q5 q18 3 q16 15 rfl rfl) q7 _ (Tropic.spot_intro q5 q18 0 q7 15 rfl rfl) q6 _
     (Tropic.spot_intro q5 q18 1 q6 15 rfl rfl) (@Tropic.Op.subRow q5 q6 q7)))
   have q49 := fun (q47 : Tropic.Cmp q5 q30 q6 q7) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q5 q18 _ _ q7 _ (Tropic.spot_intro q5 q18 0 q7 15 rfl rfl) q6 _ (Tropic.spot_intro q5 q18 1 q6 15 rfl rfl) q8 q11 _
     (@Tropic.Mag.weak q5 q18 _ q30 q6 _ (Tropic.spot_intro q5 q18 1 q6 15 rfl rfl) q7 _ (Tropic.spot_intro q5 q18 0 q7 15 rfl rfl) q47 (@Tropic.Step.cmp_z q5 _ q6 q7 q8) (@Tropic.Mag.twoMark q5 _)) (@Tropic.checked q5 q18 _ 15 rfl rfl))
   have q50 := Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q18 0 q7 15 rfl rfl) q49
   have q54 := fun (q45 : ¬Tropic.Cmp q5 q30 q6 q16) => have q51 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q18 3 q16 15 rfl rfl) q45 :); have q52 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 0)) q50
     (Tropic.Pack.spot (Nat.pow 15 3)) q51 :); (Tropic.Lin.finish q5 q18 false q6 false (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q5 q18 1 q6 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                  (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0))
                                                  (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Lin.plus _ _ _ _ _ q46 _ q52) 0 (@Tropic.checked q5 q18 _ 15 rfl rfl) (@Tropic.Step.cmp_z q5 _ q6 q7 q8) :)
   have q55 := Tropic.Mag.twoMark q5 (Scale.v (Params.basic q2))
   have q56 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q18 1 q6 15 rfl rfl) _ _ (Tropic.spot_intro q5 q18 3 q16 15 rfl rfl) (Classical.byContradiction q54) (Tropic.Step.cmp_z _ _ _ _ q8) q55
   have q59 := fun (q38 : Tropic.Promo q5 true q16 q14) => have q43 := (Tropic.Step.cmp_link _ q30 _ _ (Tropic.Step.promo_cmp _ _ _ _ q38) q42 :); have q44 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q18 2 q14 15 rfl rfl) _ _
     (Tropic.spot_intro q5 q18 0 q7 15 rfl rfl) h q43 (@Tropic.Mag.rootMark q5 _) :); have q57 := (Tropic.Mag.plus _ _ _ _ q56 _ (@Tropic.Mag.weak q5 q18 _ q30 q16 _ (Tropic.spot_intro q5 q18 3 q16 15 rfl rfl) q14 _
     (Tropic.spot_intro q5 q18 2 q14 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q38) q42 q55) :); have q58 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 0 q7 15 rfl rfl) _ _
     (Tropic.spot_intro q5 q18 1 q6 15 rfl rfl) q8 q11 _ (Tropic.Mag.plus _ _ _ _ q44 _ q57) (@Tropic.checked q5 q18 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q58 :)
   have q60 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q18 2 q14 15 rfl rfl) q59
   have q70 := fun (q68 : Tropic.Good q5 true true q16) => @Iff.mp (1 < q6) _ (Tropic.Op.ltNot q5 q7 q6) (And.left (Params.ledge_gaps q2)) (@Iff.mpr _ _ (Tropic.Op.leSub q5 q6 q7) q68)
   have q84 := Tropic.Mag.rootMark q5 (Scale.v (Params.basic q2))
   have q88 := fun (q1 : ¬Params.Board q2 m) => have q64 := (fun (q62 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 q13 q6)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q13 q6) (@Tropic.Step.sign_cover q5 _ q62)) :);
     have q65 := (Tropic.Lin.ofGood _ _ _ q16 _ _ _ (@Tropic.spot_intro q5 q18 9 _ 15 rfl rfl) (Classical.byContradiction q64) :); have q72 := (fun (q29 : ¬Tropic.Cmp q5 q30 q16 q15) => have q61 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q5 q18 4 q15 15 rfl rfl) q29 :); have q66 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) q61 (Tropic.Pack.spot (Nat.pow 15 9)) q65 :); have q67 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) q60 _ q66 :); (Tropic.Lin.finish q5 q18 true q16 true (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.spot_intro q5 q18 3 q16 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 9)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3))
     (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))))) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.spot (Nat.pow 15 9))))) (Tropic.Lin.plus _ _ _ _ _ q37 _ q67) 0 (@Tropic.checked q5 q18 _ 15 rfl rfl) q70 :) :); have q73 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q72) q42 :); have q74 := (Tropic.Step.of_zero _ (Tropic.Op.sub q5 q13 q17) true (Tropic.Op.maxComp q5 q14 q17 q73) :); have q75 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _
     (@Tropic.spot_intro q5 q18 8 _ 15 rfl rfl) q74 :); have q80 := (fun (q77 : Tropic.Good q5 true true q15) => have q78 := (Tropic.Step.sign_zero _ q15 (Tropic.Op.maxX q5 q14 q17) q77 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q72) q42 q78 :) :); have q82 := (fun (q12 : ¬Tropic.Promo q5 false q15 q14) => have q27 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q18 2 q14 15 rfl rfl) q12 :);
     have q28 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 2)) q27 2 :); have q76 := (Tropic.Lin.plus _ _ _ _ _ q28 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))) q75 :); (Tropic.Lin.finish q5 q18 true q15 true
     (Tropic.Pack.spot (Nat.pow 15 4)) (@Tropic.spot_intro q5 _ 4 q15 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5))
     (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 2)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 15 6)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 2)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))))) (Tropic.Lin.plus _ _ _ _ _ q26 _ q76) 0
     (@Tropic.checked q5 q18 _ 15 rfl rfl) q80 :) :); have q83 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q82) :); have q85 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q18 2 q14 15 rfl rfl) _ _
     (Tropic.spot_intro q5 q18 0 q7 15 rfl rfl) h (Tropic.Step.cmp_link _ q30 _ _ q83 q73) q84 :); have q86 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q85 _ q56) _ (@Tropic.Mag.plus q5 q18 _ _ (@Tropic.Mag.weak q5 q18 _ q30 q16 _
     (Tropic.spot_intro q5 q18 3 q16 15 rfl rfl) q15 _ (Tropic.spot_intro q5 q18 4 q15 15 rfl rfl) (Classical.byContradiction q72) q42 q55) _ (@Tropic.Mag.weak q5 q18 _ q30 q15 _ (Tropic.spot_intro q5 q18 4 q15 15 rfl rfl) q14 _
     (Tropic.spot_intro q5 q18 2 q14 15 rfl rfl) q83 q73 q55)) :); have q87 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 15 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 15 rfl rfl) q8 q11 _ q86
     (@Tropic.checked q5 q18 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q87 :)
   exact Classical.byContradiction q88)
theorem valid {m} (h : b.sheets.Valid m) : z.Valid m := z.valid (b.board h)
theorem sit {q} (h : b.sheets.Seat q) : z.Sit q := by
  change z.basic.Mod (z.load q) at h
  (set_option backward.isDefEq.respectTransparency false in
   let qq2 := z.toParams
   have qq3 := And.left (@And.right _ _ (@And.right _ _ (@Params.ledge_gaps qq2)))
   have qq4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let qq5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq4 }
   let qq6 := Params.ledge qq2
   let qq7 := Tropic.Step.one qq5
   have qq8 := @Iff.mp _ (¬Tropic.Cmp qq5 (Scale.v (Params.basic qq2)) qq6 qq7) (@Iff.refl _) qq3
   let qq9 := qq2.toSettings
   have qq10 := @Iff.mp _ (¬Tropic.Cmp qq5 (Scale.v (Params.bigger qq2)) qq9.bar qq7) (@Iff.refl _) (@And.right _ _ (@Params.gaps_bigger qq2))
   have qq11 := Tropic.Step.cmp_link qq5 (Scale.v qq9.r) qq9.bar qq7 (@And.right _ _ (@Settings.on_r _)) (Tropic.Step.cmp_z _ _ _ _ qq10)
   let qq13 := |Params.load qq2 (hnatCast q)|
   let qq14 : (Hy ℝ) := hintCast (hnatCast q) / hnatCast qq9.n
   let qq15 := Tropic.Op.sub qq5 qq13 qq14
   let qq16 := Tropic.Op.sub qq5 qq6 qq7
   let qq17 := Tropic.Op.neg qq5 qq14
   let qq18 : (Tropic.Basis qq5) := { base := 15, env := Tropic.fork qq5 4 (Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => qq7) fun h => qq6) (Tropic.fork qq5 2 (fun h => qq14) (Tropic.fork qq5 3 (fun h => qq16) fun h => qq15)))
                                        (Tropic.fork qq5 6 (Tropic.fork qq5 5 (fun h => qq17) fun h => Tropic.Step.zero qq5) (Tropic.fork qq5 7 (fun h => qq13) (Tropic.fork qq5 8 (fun h => Tropic.Op.sub qq5 qq13 qq17) fun h =>
     Tropic.Op.sub qq5 qq13 qq6))) }
   have qq19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq5 qq18 4 qq15 15 rfl rfl) _ _ (Tropic.spot_intro qq5 qq18 2 qq14 15 rfl rfl) _ _ (Tropic.spot_intro qq5 qq18 7 qq13 15 rfl rfl) (Tropic.Op.subRow qq5 qq13 qq14)
   have qq20 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro qq5 qq18 8 _ 15 rfl rfl) _ _ (Tropic.spot_intro qq5 qq18 5 qq17 15 rfl rfl) _ _ (Tropic.spot_intro qq5 qq18 7 qq13 15 rfl rfl) (Tropic.Op.subRow qq5 qq13 qq17)
   have qq21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq19) _ qq20
   have qq22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq5 _ _ (@Tropic.Lin.radd qq5 _ _ _ (@Tropic.spot_intro qq5 _ 5 _ 15 rfl rfl) qq14 _ (@Tropic.spot_intro qq5 _ 2 qq14 15 rfl rfl) _ _ (@Tropic.spot_intro qq5 _ 6 _ 15 rfl rfl)
     (@Tropic.Op.negRow qq5 qq14))) _ qq21
   have qq23 := Tropic.spot_intro qq5 qq18 6 (Tropic.Step.zero qq5) 15 rfl rfl
   have qq24 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero qq5)
   have qq25 := Tropic.Lin.ofGood _ _ _ qq15 _ _ _ qq23 (Tropic.Step.of_zero _ _ true qq24)
   have qq26 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq15 _ qq22) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) qq25
   let qq30 := Tropic.Step.two qq5
   have qq31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq5 qq18 _ (@Tropic.Lin.radd qq5 qq18 _ _ (@Tropic.spot_intro qq5 qq18 9 _ 15 rfl rfl) qq6 _ (@Tropic.spot_intro qq5 qq18 1 qq6 15 rfl rfl) qq13 _
     (Tropic.spot_intro qq5 qq18 7 qq13 15 rfl rfl) (@Tropic.Op.subRow qq5 qq13 qq6))) _ (@Tropic.Lin.rzNeg qq5 qq18 _ (@Tropic.Lin.radd qq5 qq18 qq16 _ (Tropic.spot_intro qq5 qq18 3 qq16 15 rfl rfl) qq7 _
     (@Tropic.spot_intro qq5 qq18 0 qq7 15 rfl rfl) qq6 _ (@Tropic.spot_intro qq5 qq18 1 qq6 15 rfl rfl) (@Tropic.Op.subRow qq5 qq6 qq7)))
   have qq32 := Tropic.Lin.ofZero _ _ true qq16 _ (Tropic.Lin.rzPlus _ _ _ qq19 _ qq31)
   have qq35 := fun (qq33 : ¬Tropic.Good qq5 true false qq7) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ qq33)
   have qq36 := Tropic.Lin.ofGood _ _ _ qq16 _ _ _ (Tropic.spot_intro qq5 qq18 0 qq7 15 rfl rfl) (Classical.byContradiction qq35)
   have qq37 := Tropic.Lin.plus _ _ _ _ _ qq32 (Tropic.Pack.spot (Nat.pow 15 0)) qq36
   have qq42 := fun (qq39 : Tropic.Good qq5 false false qq16) => have qq40 := (@Iff.mpr _ (Tropic.Good qq5 true true qq16) (Tropic.Op.leSub qq5 qq6 qq7) (Tropic.Step.of_zero _ _ true qq39) :);
     (@Iff.mp (1 < qq6) _ (Tropic.Op.ltNot qq5 qq7 qq6) (And.left (Params.ledge_gaps qq2)) qq40 :)
   have qq46 := Tropic.Lin.ofZero _ _ false qq6 _ (@Tropic.Lin.rzNeg qq5 qq18 _ (@Tropic.Lin.radd qq5 qq18 qq16 _ (Tropic.spot_intro qq5 qq18 3 qq16 15 rfl rfl) qq7 _ (Tropic.spot_intro qq5 qq18 0 qq7 15 rfl rfl) qq6 _
     (Tropic.spot_intro qq5 qq18 1 qq6 15 rfl rfl) (@Tropic.Op.subRow qq5 qq6 qq7)))
   have qq49 := fun (qq47 : Tropic.Cmp qq5 qq30 qq6 qq7) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut qq5 qq18 _ _ qq7 _ (Tropic.spot_intro qq5 qq18 0 qq7 15 rfl rfl) qq6 _ (Tropic.spot_intro qq5 qq18 1 qq6 15 rfl rfl) qq8 qq11 _
     (@Tropic.Mag.weak qq5 qq18 _ qq30 qq6 _ (Tropic.spot_intro qq5 qq18 1 qq6 15 rfl rfl) qq7 _ (Tropic.spot_intro qq5 qq18 0 qq7 15 rfl rfl) qq47 (@Tropic.Step.cmp_z qq5 _ qq6 qq7 qq8) (@Tropic.Mag.twoMark qq5 _))
     (@Tropic.checked qq5 qq18 _ 15 rfl rfl))
   have qq50 := Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq5 qq18 0 qq7 15 rfl rfl) qq49
   have qq54 := fun (qq45 : ¬Tropic.Cmp qq5 qq30 qq6 qq16) => have qq51 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq5 qq18 3 qq16 15 rfl rfl) qq45 :); have qq52 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 15 0)) qq50 (Tropic.Pack.spot (Nat.pow 15 3)) qq51 :); (Tropic.Lin.finish qq5 qq18 false qq6 false (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro qq5 qq18 1 qq6 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))))
                                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Lin.plus _ _ _ _ _ qq46 _ qq52) 0
                                                                        (@Tropic.checked qq5 qq18 _ 15 rfl rfl) (@Tropic.Step.cmp_z qq5 _ qq6 qq7 qq8) :)
   have qq55 := Tropic.Mag.twoMark qq5 (Scale.v (Params.basic qq2))
   have qq56 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq5 qq18 1 qq6 15 rfl rfl) _ _ (Tropic.spot_intro qq5 qq18 3 qq16 15 rfl rfl) (Classical.byContradiction qq54) (Tropic.Step.cmp_z _ _ _ _ qq8) qq55
   have qq59 := fun (qq38 : Tropic.Promo qq5 true qq16 qq14) => have qq43 := (Tropic.Step.cmp_link _ qq30 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq38) qq42 :); have qq44 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro qq5 qq18 2 qq14 15 rfl rfl) _ _ (Tropic.spot_intro qq5 qq18 0 qq7 15 rfl rfl) h qq43 (@Tropic.Mag.rootMark qq5 _) :); have qq57 := (Tropic.Mag.plus _ _ _ _ qq56 _ (@Tropic.Mag.weak qq5 qq18 _ qq30 qq16 _
     (Tropic.spot_intro qq5 qq18 3 qq16 15 rfl rfl) qq14 _ (Tropic.spot_intro qq5 qq18 2 qq14 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq38) qq42 qq55) :); have qq58 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro qq5 qq18 0 qq7 15 rfl rfl) _ _ (Tropic.spot_intro qq5 qq18 1 qq6 15 rfl rfl) qq8 qq11 _ (Tropic.Mag.plus _ _ _ _ qq44 _ qq57) (@Tropic.checked qq5 qq18 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ qq58 :)
   have qq60 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq5 qq18 2 qq14 15 rfl rfl) qq59
   have qq70 := fun (qq68 : Tropic.Good qq5 true true qq16) => @Iff.mp (1 < qq6) _ (Tropic.Op.ltNot qq5 qq7 qq6) (And.left (Params.ledge_gaps qq2)) (@Iff.mpr _ _ (Tropic.Op.leSub qq5 qq6 qq7) qq68)
   have qq84 := Tropic.Mag.rootMark qq5 (Scale.v (Params.basic qq2))
   have qq88 := fun (qq1 : ¬Params.Sit qq2 q) => have qq64 := (fun (qq62 : ¬Tropic.Good qq5 true false (Tropic.Op.sub qq5 qq13 qq6)) => qq1 (@Iff.mpr _ _ (@Tropic.Op.leSub qq5 qq13 qq6) (@Tropic.Step.sign_cover qq5 _ qq62)) :);
     have qq65 := (Tropic.Lin.ofGood _ _ _ qq16 _ _ _ (@Tropic.spot_intro qq5 qq18 9 _ 15 rfl rfl) (Classical.byContradiction qq64) :); have qq72 := (fun (qq29 : ¬Tropic.Cmp qq5 qq30 qq16 qq15) =>
     have qq61 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq5 qq18 4 qq15 15 rfl rfl) qq29 :); have qq66 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) qq61 (Tropic.Pack.spot
     (Nat.pow 15 9)) qq65 :); have qq67 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) qq60 _ qq66 :); (Tropic.Lin.finish qq5 qq18 true qq16 true (Tropic.Pack.spot (Nat.pow 15 3))
     (Tropic.spot_intro qq5 qq18 3 qq16 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 15 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 9)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))))) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.spot (Nat.pow 15 9))))) (Tropic.Lin.plus _ _ _ _ _ qq37 _ qq67) 0
     (@Tropic.checked qq5 qq18 _ 15 rfl rfl) qq70 :) :); have qq73 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq72) qq42 :); have qq74 := (Tropic.Step.of_zero _ (Tropic.Op.sub qq5 qq13 qq17) true
     (Tropic.Op.maxComp qq5 qq14 qq17 qq73) :); have qq75 := (Tropic.Lin.ofGood _ _ _ qq15 _ _ _ (@Tropic.spot_intro qq5 qq18 8 _ 15 rfl rfl) qq74 :); have qq80 := (fun (qq77 : Tropic.Good qq5 true true qq15) =>
     have qq78 := (Tropic.Step.sign_zero _ qq15 (Tropic.Op.maxX qq5 qq14 qq17) qq77 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq72) qq42 qq78 :) :); have qq82 := (fun (qq12 : ¬Tropic.Promo qq5 false qq15 qq14) =>
     have qq27 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq5 qq18 2 qq14 15 rfl rfl) qq12 :); have qq28 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 2)) qq27 2 :); have qq76 := (Tropic.Lin.plus _ _ _ _ _ qq28
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))) qq75 :); (Tropic.Lin.finish qq5 qq18 true qq15 true (Tropic.Pack.spot (Nat.pow 15 4)) (@Tropic.spot_intro qq5 _ 4 qq15 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 8))
     (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 2)) 2)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))))) (Tropic.Lin.plus _ _ _ _ _ qq26 _ qq76) 0 (@Tropic.checked qq5 qq18 _ 15 rfl rfl) qq80 :) :); have qq83 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq82) :);
     have qq85 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq5 qq18 2 qq14 15 rfl rfl) _ _ (Tropic.spot_intro qq5 qq18 0 qq7 15 rfl rfl) h (Tropic.Step.cmp_link _ qq30 _ _ qq83 qq73) qq84 :); have qq86 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ qq85 _ qq56) _ (@Tropic.Mag.plus qq5 qq18 _ _ (@Tropic.Mag.weak qq5 qq18 _ qq30 qq16 _ (Tropic.spot_intro qq5 qq18 3 qq16 15 rfl rfl) qq15 _ (Tropic.spot_intro qq5 qq18 4 qq15 15 rfl rfl)
     (Classical.byContradiction qq72) qq42 qq55) _ (@Tropic.Mag.weak qq5 qq18 _ qq30 qq15 _ (Tropic.spot_intro qq5 qq18 4 qq15 15 rfl rfl) qq14 _ (Tropic.spot_intro qq5 qq18 2 qq14 15 rfl rfl) qq83 qq73 qq55)) :);
     have qq87 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 15 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 15 rfl rfl) qq8 qq11 _ qq86 (@Tropic.checked qq5 qq18 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ qq87 :)
   exact Classical.byContradiction qq88)
theorem seat {q} (h : b.sheets.Seat q) : z.Seat q := z.seat (b.sit h)

end Span

end OAI.NumberTheory.RankCircuits.Square
