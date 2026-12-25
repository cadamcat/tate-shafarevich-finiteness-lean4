-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.SF.Assembly.Identity
public import OAI.NumberTheory.ShaAV.SF.Terminal.Tail

/- Modified from ShaFiniteness.Assembly.Detection; see also credits in ShaFiniteness. -/

/-!
# Detection and the contradiction

Use readiness, i.e., simultaneous availability of the witnesses
in the *same* model used in the collision.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

namespace Assembly
open OAI.NumberTheory.HeckeWeil.AR Ops Terminal
open Set hiding pair_comm

variable {u : ParamV} {n k : ℕ}
variable [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}

namespace CodeV
variable {s : Site w B} (c : CodeV u k) (T : TensorModel s)
  {bill : ℚ → (B → ℝ) → ℝ} {q : V → Fin u.d → u.Γ}

theorem gain_bound (approx : T.Approx bill)
    (ready : ReadyV s q bill) (b : BatchV u n k) (dim : DimensionsV u n k)
    {e} (he : IsEdgeV e) :
    (u.Y : ℝ) ^ 30 ≤ (c.schedule s b.l).gain (T.phi (testRV s q b.l e)) := by
  obtain ⟨tree,close,many⟩ := approx (testRV s q b.l e) 1 one_pos
  have hb := fun v => b.balanced (q v) e
  have sw := (c.schedule s b.l).switching_of_tail (c.moving_tail s b.l) _ _
    (invariant_leafV s hb c.τ) (orthogonal_leafV hb T) (invariant_phiV hb T c.τ)
    tree close many (show 0 < targetV u by (set_option backward.isDefEq.respectTransparency false in
                                            have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                            have qq3 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                              (@HeckeWeil.Money.NormLemma.qp_nat 9) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                              (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                            have qq4 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq3
                                            have qq5 := HeckeWeil.Money.NormLemma.tr _ _ _ qq4 (@HeckeWeil.Money.NormLemma.ti1' _)
                                            have qq6 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) qq5
                                            let qq7 : ℝ := Nat.cast u.Y
                                            have qq8 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ qq6) (HeckeWeil.Money.NormLemma.rr qq7)
                                            have qq9 := HeckeWeil.Money.Translate.yes _ _ qq8 (ParamV.y_big u)
                                            have qq10 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) qq9
                                            have qq15 := fun (qq11 : (qq7 ^ 31 ≤ 0 :)) => have qq14 := (fun (qq12 : 0 < qq7) => have qq13 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.oddSame qq7 15) qq12 :);
                                              (HeckeWeil.Money.absurdLt _ _ qq13 qq11 :) :); (HeckeWeil.Money.refuteLt _ _ qq14 :)
                                            have qq16 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq7) (HeckeWeil.Money.NormLemma.qp_nat 30)
                                            have qq17 := HeckeWeil.Money.NormLemma.tr _ _ _ qq16 (HeckeWeil.Money.NormLemma.rpnat qq7 30)
                                            have qq18 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN qq7 31) qq17
                                            have qq19 := HeckeWeil.Money.Translate.r_lt _ (targetV u) _ _ (HeckeWeil.Money.NormLemma.rr 0) qq18
                                            have qq22 := fun (qq1 : ¬0 < targetV u) => have qq20 := (HeckeWeil.Money.refuteLt _ _ (HeckeWeil.Money.Translate.no _ _ qq19 qq1) :);
                                              (HeckeWeil.Money.badPair _ _ qq10 (HeckeWeil.Money.protectCut _ qq15 qq20) :)
                                            exact Classical.byContradiction qq22)) (ready _ _ dim _ _ _ he hb)
  have gap : (u.Y : ℝ) ^ 30 + n * k * (6 * tailV u) + 3 * √n ≤ 0.8 * targetV u := by
    (set_option backward.isDefEq.respectTransparency false in
     let qq2 : ℝ := Nat.cast u.Y
     have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 4)
     have qq4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
     let qq5 := √(Nat.cast n)
     let qq6 := qq2 ^ 30 + Nat.cast n * Nat.cast k * (6 * tailV u) + 3 * qq5
     let qq7 := Real.log qq2
     let qq8 := Real.log (qq2 ^ 31)
     let qq9 := HeckeWeil.Money.scale 40960000 qq8
     have qq10 := HeckeWeil.Money.payRight _ _ _ qq9 _ (HeckeWeil.Money.payLeaf 0 1269760000 qq7)
     have qq11 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log 1)) _ qq10
     have qq12 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2839347199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999543037423388 1 + (HeckeWeil.Money.scale 40960000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999340874510000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq11
     let qq13 := HeckeWeil.Money.NormLemma.qp 3 4 * qq2 ^ 31
     let qq14 := Real.log qq13
     let qq15 := HeckeWeil.Money.scale 40960000 qq14
     let qq16 := qq2 ^ 30
     let qq17 := Real.log qq16
     let qq18 := qq15 + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 4)) + HeckeWeil.Money.scale 40960000 qq17)
     let qq19 := qq18 + (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))
     let qq20 := HeckeWeil.Money.scale 0 qq7
     let qq21 := HeckeWeil.Money.scale 40960000 (Real.log 1) + (qq9 + HeckeWeil.Money.scale 1269760000 qq7)
     let qq22 := HeckeWeil.Money.scale 2839347199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999543037423388 1 + (HeckeWeil.Money.scale 40960000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999340874510000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq21 + qq19
     have qq23 := HeckeWeil.Money.payScale 40960000 31 (HeckeWeil.Money.scale 2839347199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999543037423388 1 + (HeckeWeil.Money.scale 40960000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999340874510000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 40960000 (Real.log 1) + (qq9 + qq20)) + qq19) qq22 qq7 (HeckeWeil.Money.payLeft _ _ _ qq19 _ qq12)
     have qq24 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log 1)) _ (@HeckeWeil.Money.payLeft 40960000 qq9 _ qq20 qq8 (@HeckeWeil.Money.payLeaf 40960000 40960000 qq8))
     have qq25 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2839347199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999543037423388 1 + (HeckeWeil.Money.scale 40960000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999340874510000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq24
     have qq26 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog qq2 31)
     have qq27 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq23 (HeckeWeil.Money.payLeft _ _ _ qq19 _ qq25) qq26
     have qq28 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 4))) _ (HeckeWeil.Money.payLeaf 0 40960000 qq17)
     have qq29 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))) _ (HeckeWeil.Money.payRight _ _ _ qq15 _ qq28)
     let qq30 := HeckeWeil.Money.scale 2839347199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999543037423388 1 + (HeckeWeil.Money.scale 40960000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999340874510000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 40960000 (Real.log 1) + (HeckeWeil.Money.scale 81920000 qq8 + qq20))
     have qq31 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 qq8) _ (HeckeWeil.Money.payLeaf 0 1228800000 qq7)
     have qq32 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log 1)) _ qq31
     have qq33 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2839347199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999543037423388 1 + (HeckeWeil.Money.scale 40960000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999340874510000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq32
     let qq34 := HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 4)) + HeckeWeil.Money.scale 0 qq17
     let qq35 := qq15 + qq34
     let qq36 := qq35 + (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))
     let qq37 := HeckeWeil.Money.scale 81920000 qq8 + HeckeWeil.Money.scale 1228800000 qq7
     let qq38 := HeckeWeil.Money.scale 40960000 (Real.log 1) + qq37
     let qq39 := HeckeWeil.Money.scale 2839347199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999543037423388 1 + (HeckeWeil.Money.scale 40960000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999340874510000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq38 + qq36
     have qq40 := HeckeWeil.Money.payScale 40960000 30 (qq30 + qq36) qq39 qq7 (HeckeWeil.Money.payLeft _ _ _ qq36 _ qq33)
     have qq41 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.powLog qq2 30)
     have qq42 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq30 _ qq29) qq40 qq41
     have qq43 := HeckeWeil.Money.payLeaf 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999543037423388 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
     have qq44 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999340874510000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq43
     have qq45 := HeckeWeil.Money.payLeft _ _ _ qq36 _ (HeckeWeil.Money.payLeft _ _ _ qq38 _ qq44)
     let qq46 := HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999543037423388 1 + (HeckeWeil.Money.scale 40960000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999340874510000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq38
     let qq47 := qq46 + qq36
     have qq48 := HeckeWeil.Money.payScale 40960000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 qq47 qq39 1 qq45
     have qq49 := HeckeWeil.Money.payLeaf 40960000 40960000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     have qq50 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999340874510000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq49
     have qq51 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999543037423388 1) _ qq50
     have qq52 := HeckeWeil.Money.payLeft _ _ _ qq36 _ (HeckeWeil.Money.payLeft _ _ _ qq38 _ qq51)
     have qq53 := HeckeWeil.Money.payScale 40960000 1 qq47 (HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999543037423388 1 + (HeckeWeil.Money.scale 81920000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999340874510000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq38 + qq36) (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) qq52
     have qq54 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq48 qq53 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
     have qq55 := HeckeWeil.Money.stepLL _ _ _ qq27 (HeckeWeil.Money.stepLL _ _ _ qq42 qq54)
     have qq56 := HeckeWeil.Money.payLeaf 40960000 40960000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
     have qq57 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ qq56
     have qq58 := HeckeWeil.Money.payRight _ _ _ qq46 _ (HeckeWeil.Money.payRight _ _ _ qq35 _ qq57)
     have qq59 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq52 qq58 (@HeckeWeil.Money.flipEq _ _ (@Real.log_exp _))
     have qq60 := HeckeWeil.Money.payLeaf 40960000 40960000 (Real.log 1)
     have qq61 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999543037423388 1 + (HeckeWeil.Money.scale 40960000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999340874510000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ qq37 _ qq60)
     have qq62 := HeckeWeil.Money.payLeft _ _ _ (qq35 + (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))) _ qq61
     have qq63 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 40960000 _) qq62 (HeckeWeil.Money.flipEq _ _ Real.log_one)
     have qq64 := HeckeWeil.Money.payLeaf 0 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
     have qq65 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ qq64
     have qq66 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq65
     let qq67 := HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999543037423388 1 + (HeckeWeil.Money.scale 40960000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999340874510000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 81920000 (Real.log 1) + qq37)
     have qq68 := HeckeWeil.Money.payRight _ _ _ qq67 _ (HeckeWeil.Money.payRight _ _ _ qq35 _ qq66)
     have qq69 := HeckeWeil.Money.payLeaf 40960000 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
     have qq70 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq69
     have qq71 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq70
     have qq72 := HeckeWeil.Money.payRight _ _ _ qq67 _ (HeckeWeil.Money.payRight _ _ _ qq35 _ qq71)
     have qq73 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq68 (HeckeWeil.Money.payNeg _ _ _ _ qq72)
     have qq74 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))) _ (@HeckeWeil.Money.payRight 40960000 qq34 _ qq15 _ (@HeckeWeil.Money.payLeft 40960000 _ _ _ _
       (@HeckeWeil.Money.payLeaf 40960000 40960000 _)))
     have qq75 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq73 (HeckeWeil.Money.payRight _ _ _ qq67 _ qq74) (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.LogConst.ratLog 3 4))
     have qq76 := HeckeWeil.Money.stepLL _ _ _ qq59 (HeckeWeil.Money.stepLL _ _ _ qq63 qq75)
     have qq77 := HeckeWeil.Money.payLeaf 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999340792590000 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq78 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq77
     have qq79 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999543037423388 1) _ qq78
     let qq80 := qq15 + (HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 4)) + HeckeWeil.Money.scale 0 qq17)
     let qq81 := qq80 + (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0
       (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))
     have qq82 := HeckeWeil.Money.payLeft _ _ _ qq81 _ (HeckeWeil.Money.payLeft _ _ _ qq38 _ qq79)
     let qq83 := HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999543037423388 1 + (HeckeWeil.Money.scale 40960000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999340792590000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq38
     have qq84 := HeckeWeil.Money.payScale 40960000 2 (qq83 + qq81) (qq46 + qq81) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq82
     have qq85 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq84 (HeckeWeil.Money.payLeft _ _ _ qq81 _ qq61)
     have qq86 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq85 (@HeckeWeil.Money.payRight 40960000 qq81 _ qq83 _ (@HeckeWeil.Money.payRight 40960000 _ _ qq80 _ qq66)) (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl))
     have qq87 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))) _ (@HeckeWeil.Money.payRight 40960000 qq34 _ qq15 _ (@HeckeWeil.Money.payLeft 40960000 _ _ _ _
       (@HeckeWeil.Money.payLeaf 40960000 40960000 _)))
     let qq88 := HeckeWeil.Money.scale 40960000 (Real.log 1) + (qq9 + HeckeWeil.Money.scale 1228800000 qq7)
     let qq89 := HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999543037423388 1 + (HeckeWeil.Money.scale 40960000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999340792590000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq88
     have qq90 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1228800000 qq7) _ (HeckeWeil.Money.payLeaf 40960000 40960000 qq8)
     have qq91 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log 1)) _ qq90
     have qq92 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999543037423388 1 + (HeckeWeil.Money.scale 40960000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999340792590000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq91
     have qq93 := HeckeWeil.Money.payLeft _ _ _ (qq80 + (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))) _ qq92
     have qq94 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq89 _ qq87) qq93
     have qq95 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))) _ (@HeckeWeil.Money.payLeft 40960000 qq15 _ qq34 qq14 (@HeckeWeil.Money.payLeaf 40960000 40960000 qq14))
     have qq96 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
     have qq97 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
       (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
       (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
     have qq98 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq97
     have qq99 := HeckeWeil.Money.NormLemma.tr _ _ _ qq98 (@HeckeWeil.Money.NormLemma.ti1' _)
     have qq100 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) qq99
     have qq101 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ qq100) (HeckeWeil.Money.NormLemma.rr qq2)
     have qq102 := HeckeWeil.Money.Translate.yes _ _ qq101 (ParamV.y_big u)
     have qq103 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) qq102
     have qq104 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.oddSame qq2 15) qq103
     have qq105 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 3 4 (qq2 ^ 31 :)) qq104
     have qq106 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ qq105)
     have qq107 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq94 (HeckeWeil.Money.payRight _ _ _ qq89 _ qq95) qq106
     let qq108 := HeckeWeil.Money.scale 81920000 qq14 + qq34
     let qq109 := qq108 + (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))
     have qq110 := HeckeWeil.Money.payLeaf 0 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999543037423388 1
     have qq111 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999340792590000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq110
     have qq112 := HeckeWeil.Money.payLeft _ _ _ qq109 _ (HeckeWeil.Money.payLeft _ _ _ qq88 _ qq111)
     let qq113 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 40960000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999340792590000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq88 + qq109
     have qq114 := HeckeWeil.Money.payScale 409599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999934069748 6931 qq113 (qq89 + qq109) 1 qq112
     have qq115 := HeckeWeil.Money.payLeaf 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999340792590000 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999340697480000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq116 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq115
     have qq117 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ qq116
     have qq118 := HeckeWeil.Money.payLeft _ _ _ qq109 _ (HeckeWeil.Money.payLeft _ _ _ qq88 _ qq117)
     let qq119 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 40960000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8191999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998681490070000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq88 + qq109
     have qq120 := HeckeWeil.Money.payScale 409599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999934069748 10000 qq113 qq119 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq118
     have qq121 := HeckeWeil.Money.payLt _ _ _ _ _ _ qq114 qq120 HeckeWeil.Money.LogConst.lower
     have qq122 := HeckeWeil.Money.stepLT _ _ _ qq86 (HeckeWeil.Money.stepLT _ _ _ qq107 qq121)
     have qq123 := HeckeWeil.Money.payLeaf 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999340697480000 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999340792590000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq124 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq123
     have qq125 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ qq124
     have qq126 := HeckeWeil.Money.payLeft _ _ _ qq109 _ (HeckeWeil.Money.payLeft _ _ _ qq88 _ qq125)
     let qq127 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 40960000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999340697480000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq88 + qq109
     have qq128 := HeckeWeil.Money.payScale 409599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999934079259 10000 qq127 qq119 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq126
     have qq129 := HeckeWeil.Money.payLeaf 0 2839347199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999543037423388 1
     have qq130 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999340697480000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq129
     have qq131 := HeckeWeil.Money.payLeft _ _ _ qq109 _ (HeckeWeil.Money.payLeft _ _ _ qq88 _ qq130)
     let qq132 := HeckeWeil.Money.scale 2839347199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999543037423388 1 + (HeckeWeil.Money.scale 40960000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999340697480000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq88
     have qq133 := HeckeWeil.Money.payScale 409599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999934079259 6932 qq127 (qq132 + qq109) 1 qq131
     have qq134 := HeckeWeil.Money.payLt _ _ _ _ _ _ qq128 qq133 HeckeWeil.Money.LogConst.upper
     have qq135 := HeckeWeil.Money.payRight _ _ _ qq9 _ (HeckeWeil.Money.payLeaf 1228800000 40960000 qq7)
     have qq136 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log 1)) _ qq135
     have qq137 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2839347199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999543037423388 1 + (HeckeWeil.Money.scale 40960000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999340697480000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq136
     have qq138 := HeckeWeil.Money.payLeft _ _ _ (qq108 + (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))) _ qq137
     have qq139 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 40960000 _ qq109 qq132 _ (@HeckeWeil.Money.payRight 40960000 _ _ qq108 _ (@HeckeWeil.Money.payLeft 40960000 _ _ _ _ qq56))) qq138
       (@HeckeWeil.Money.DB.logPosLe _ qq2 (@Real.exp_pos _) qq102)
     let qq140 := HeckeWeil.Money.scale 2839347199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999543037423388 1 + (HeckeWeil.Money.scale 40960000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999340697480000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq21
     have qq141 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))) _ (@HeckeWeil.Money.payLeft 40960000 qq15 _ qq34 qq14 (@HeckeWeil.Money.payLeaf 40960000 40960000 qq14))
     have qq142 := HeckeWeil.Money.payLeaf 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999340697480000 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq143 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq142
     have qq144 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2839347199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999543037423388 1) _ qq143
     let qq145 := qq35 + (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))
     have qq146 := HeckeWeil.Money.payLeft _ _ _ qq145 _ (HeckeWeil.Money.payLeft _ _ _ qq21 _ qq144)
     let qq147 := HeckeWeil.Money.scale 2839347199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999543037423388 1 + (HeckeWeil.Money.scale 40960000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999340779400000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq21
     have qq148 := HeckeWeil.Money.payScale 40960000 2 (qq140 + qq145) (qq147 + qq145) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq146
     have qq149 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq148 (@HeckeWeil.Money.payRight 40960000 qq145 _ qq147 qq17 (@HeckeWeil.Money.payLeft 40960000 qq35 qq18 _ qq17 (HeckeWeil.Money.payRight _ _ _ qq15 _ qq28)))
     have qq150 := HeckeWeil.Money.Bridge.dyadic _ _ _ (HeckeWeil.Money.Bridge.right qq16) 2
     let qq152 := qq2 ^ 15
     let qq153 := qq152⁻¹
     let qq154 := qq153 * (Nat.cast k * Nat.cast n)
     let qq155 := HeckeWeil.Money.NormLemma.qp 5 0 * qq154
     let qq156 := qq16 + qq155
     let qq158 := HeckeWeil.Money.NormLemma.qp 2 0 * qq5
     let qq159 := qq156 + qq158
     let qq162 := HeckeWeil.Money.scale 4 qq158
     let qq164 := HeckeWeil.Money.scale 2 qq155
     let qq166 := HeckeWeil.Money.scale 4 qq16
     let qq167 := HeckeWeil.Money.scale 4 qq159
     let qq168 := HeckeWeil.Money.scale 4 qq13
     let qq169 := qq162 + (qq167 + qq168)
     have qq170 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 qq155) _ (HeckeWeil.Money.payLeaf 0 4 qq156)
     have qq171 := HeckeWeil.Money.payLeft _ _ _ qq169 _ (HeckeWeil.Money.payRight _ _ _ qq166 _ qq170)
     let qq172 := HeckeWeil.Money.scale 8 qq16
     have qq173 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq156) _ (HeckeWeil.Money.payLeaf 4 4 qq155)
     have qq174 := HeckeWeil.Money.payLeft _ _ _ qq169 _ (HeckeWeil.Money.payRight _ _ _ qq172 _ qq173)
     have qq175 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 4 _ _ qq169 qq16 (@HeckeWeil.Money.payLeft 4 qq166 _ _ qq16 (@HeckeWeil.Money.payLeaf 4 4 qq16))) qq174
     let qq177 := HeckeWeil.Money.scale 8 qq155
     have qq178 := HeckeWeil.Money.payRight _ _ _ (qq172 + (qq177 + HeckeWeil.Money.scale 0 qq156)) _ (@HeckeWeil.Money.payRight 4 _ _ qq162 qq159 (@HeckeWeil.Money.payLeft 4 _ qq167 qq168 qq159 (@HeckeWeil.Money.payLeaf 0 4 qq159)))
     have qq179 := HeckeWeil.Money.payLeft _ _ _ (qq162 + (HeckeWeil.Money.scale 0 qq159 + qq168)) _ (@HeckeWeil.Money.payRight 4 _ _ qq172 qq156 (@HeckeWeil.Money.payRight 4 _ _ qq177 qq156 (HeckeWeil.Money.payLeaf 0 4 qq156)))
     let qq180 := HeckeWeil.Money.scale 4 qq156
     let qq181 := qq172 + (qq177 + qq180)
     have qq182 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq159 + qq168) _ (HeckeWeil.Money.payLeaf 4 4 qq158)
     have qq183 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq179 (HeckeWeil.Money.payRight _ _ _ qq181 _ qq182)
     have qq185 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq159) _ (HeckeWeil.Money.payLeaf 0 4 qq13)
     have qq186 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8 qq158) _ qq185
     have qq187 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq13) _ (HeckeWeil.Money.payLeaf 0 4 qq159)
     have qq188 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8 qq158) _ qq187
     have qq191 := HeckeWeil.Money.payRight _ _ _ qq181 _ (@HeckeWeil.Money.payRight 1 _ _ qq162 qq13 (@HeckeWeil.Money.payRight 1 _ _ qq167 qq13 (@HeckeWeil.Money.payLeaf 0 1 qq13)))
     let qq193 := HeckeWeil.Money.scale 4 qq155 + qq180
     let qq194 := qq172 + qq193
     let qq195 := qq162 + (qq167 + HeckeWeil.Money.scale 1 qq13)
     have qq196 := HeckeWeil.Money.payScale 2 2 (qq194 + qq195) (qq181 + qq195) qq155 (@HeckeWeil.Money.payLeft 4 _ qq181 _ qq155 (@HeckeWeil.Money.payRight 4 _ _ qq172 qq155 (@HeckeWeil.Money.payLeft 4 _ qq177 qq180 qq155
       (HeckeWeil.Money.payLeaf 4 4 qq155))))
     have qq197 := HeckeWeil.Money.payRight _ _ _ qq194 _ (@HeckeWeil.Money.payRight 2 _ _ qq162 qq13 (@HeckeWeil.Money.payRight 2 _ _ qq167 qq13 (@HeckeWeil.Money.payLeaf 1 2 qq13)))
     let qq199 := qq166 + qq193
     let qq200 := qq162 + (qq167 + HeckeWeil.Money.scale 3 qq13)
     have qq201 := HeckeWeil.Money.payScale 1 4 (qq199 + qq200) (qq194 + qq200) qq16 (@HeckeWeil.Money.payLeft 4 _ qq194 _ qq16 (@HeckeWeil.Money.payLeft 4 qq166 qq172 qq193 qq16 (@HeckeWeil.Money.payLeaf 4 4 qq16)))
     have qq202 := HeckeWeil.Money.payRight _ _ _ qq199 _ (@HeckeWeil.Money.payRight 1 _ _ qq162 qq13 (@HeckeWeil.Money.payRight 1 _ qq168 qq167 qq13 (@HeckeWeil.Money.payLeaf 3 1 qq13)))
     have qq207 := fun (qq151 : qq156 = qq156) (qq157 : qq159 = qq159) (qq160 : qq13 < qq159) (qq161 : qq162 < qq13) (qq163 : qq164 ≤ qq13) => have qq176 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq171 qq175
       (HeckeWeil.Money.weakenEq _ _ qq151) :); have qq184 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq178 qq183 (HeckeWeil.Money.weakenEq _ _ qq157) :); have qq189 := (HeckeWeil.Money.payLt _ _ _ _ _ _
       (HeckeWeil.Money.payRight _ _ _ qq181 _ qq186) (HeckeWeil.Money.payRight _ _ _ qq181 _ qq188) qq160 :); have qq190 := (HeckeWeil.Money.stepLT _ _ _ qq176 (HeckeWeil.Money.stepLT _ _ _ qq184 qq189) :);
       have qq192 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 4 _ _ qq158 (@HeckeWeil.Money.payRight 4 _ _ qq181 qq158 (@HeckeWeil.Money.payLeft 4 qq162 _ _ qq158 (HeckeWeil.Money.payLeaf 4 4 qq158)))) qq191 qq161 :);
       have qq198 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq196 qq197 qq163 :); have qq206 := (fun (qq165 : qq166 < qq13) => have qq203 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq201 qq202 qq165 :);
       have qq204 := (HeckeWeil.Money.stepTT _ _ _ qq192 (HeckeWeil.Money.stepLT _ _ _ qq198 qq203) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ qq190 qq204) :) :); (HeckeWeil.Money.refuteLt _ _ qq206 :)
     have qq208 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq2) (HeckeWeil.Money.NormLemma.qp_nat 29)
     have qq209 := HeckeWeil.Money.NormLemma.tr _ _ _ qq208 (HeckeWeil.Money.NormLemma.rpnat qq2 29)
     have qq210 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN qq2 30) qq209
     have qq211 := HeckeWeil.Money.NormLemma.ticomm (Nat.cast n) (Nat.cast k)
     have qq212 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq2) (HeckeWeil.Money.NormLemma.qp_nat 14)
     have qq213 := HeckeWeil.Money.NormLemma.tr _ _ _ qq212 (HeckeWeil.Money.NormLemma.rpnat qq2 14)
     have qq214 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN qq2 15) qq213
     have qq215 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq214)
     have qq216 := HeckeWeil.Money.NormLemma.tr _ _ _ qq215 (HeckeWeil.Money.NormLemma.ti1' qq153)
     have qq217 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 1 (qq2 ^ 15 :)) qq216
     have qq218 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 5) qq217
     have qq219 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq211 qq218
     have qq220 := HeckeWeil.Money.NormLemma.tr _ _ _ qq219 (@HeckeWeil.Money.NormLemma.tr _ _ qq155 (@HeckeWeil.Money.NormLemma.ticomm _ _) (@HeckeWeil.Money.NormLemma.tiass _ qq153 _))
     have qq221 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ qq210 qq220
     have qq222 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 2) (HeckeWeil.Money.NormLemma.rr qq5)
     have qq223 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ qq221 qq222
     have qq224 := HeckeWeil.Money.Translate.rdiv (Nat.cast 8) ((10 ^ 1 : ℝ) :)
     have qq225 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ 1 (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 0)
     have qq226 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 0
     have qq227 := HeckeWeil.Money.NormLemma.po1 (HeckeWeil.Money.NormLemma.qp 9 0)
     have qq228 := HeckeWeil.Money.NormLemma.tr (@HPow.hPow ℝ ℝ ℝ _ (HeckeWeil.Money.NormLemma.qp 9 0) 1) _ _ qq226 qq227
     have qq229 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 1) (HeckeWeil.Money.NormLemma.tr _ _ _ qq225 qq228)
     have qq230 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq229) (HeckeWeil.Money.NormLemma.qp_inv 9 0)
     have qq231 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 7) qq230
     have qq232 := HeckeWeil.Money.NormLemma.tr _ _ _ qq231 (HeckeWeil.Money.NormLemma.qp_mul 7 0 0 9 3 4 rfl)
     have qq233 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 8 1) (HeckeWeil.Money.NormLemma.tr _ _ _ qq224 qq232)
     have qq234 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq2) (HeckeWeil.Money.NormLemma.qp_nat 30)
     have qq235 := HeckeWeil.Money.NormLemma.tr _ _ _ qq234 (HeckeWeil.Money.NormLemma.rpnat qq2 30)
     have qq236 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN qq2 31) qq235
     have qq237 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq233 qq236
     have qq238 := HeckeWeil.Money.Translate.r_le qq6 (0.8 * targetV u) _ _ qq223 qq237
     let qq241 := Real.log qq158
     let qq242 := HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq241
     have qq247 := fun (qq240 : qq242 < qq14) (qq243 : 0 < qq13) => have qq246 := (fun (qq244 : qq13 ≤ qq162) => HeckeWeil.Money.absurdLe _ _ (@HeckeWeil.Money.Bridge.cmpLe _ qq13 qq14 (HeckeWeil.Money.Bridge.right qq13) _ qq162 qq242
       (@HeckeWeil.Money.Bridge.dyadic _ qq158 qq241 (@HeckeWeil.Money.Bridge.right qq158) 2) qq243 qq244) qq240 :); (HeckeWeil.Money.refuteLe _ _ qq246 :)
     let qq249 := Real.log qq5
     let qq251 := Real.log (HeckeWeil.Money.NormLemma.qp 3 4) + qq8
     let qq253 := Real.log (Nat.cast n)
     let qq254 := Real.log (qq2 ^ 40)
     let qq269 := HeckeWeil.Money.scale 10240000 qq14
     let qq270 := qq269 + HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 4))
     let qq271 := HeckeWeil.Money.scale 10240000 qq8
     have qq272 := HeckeWeil.Money.payRight _ _ _ qq271 _ (HeckeWeil.Money.payLeaf 0 317440000 qq7)
     have qq273 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 7808204799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999807769186308 1 + HeckeWeil.Money.scale 112640000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 11263999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999722711170000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 10240000 (Real.log 1))) _ (HeckeWeil.Money.payLeft _ _ _ qq270 _ qq272)
     let qq274 := HeckeWeil.Money.scale 5120000 qq253 + HeckeWeil.Money.scale 10240000 qq249
     let qq275 := HeckeWeil.Money.scale 10240000 qq241 + HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))
     let qq276 := qq274 + qq275
     let qq277 := HeckeWeil.Money.scale 5120000 qq254 + HeckeWeil.Money.scale 112640000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
     let qq278 := qq276 + (qq277 + (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))
     let qq279 := qq271 + HeckeWeil.Money.scale 317440000 qq7
     let qq280 := qq279 + qq270
     let qq281 := HeckeWeil.Money.scale 7808204799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999807769186308 1 + HeckeWeil.Money.scale 112640000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 11263999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999722711170000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 10240000 (Real.log 1)) + qq280 + qq278
     have qq282 := HeckeWeil.Money.payScale 10240000 31 (HeckeWeil.Money.scale 7808204799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999807769186308 1 + HeckeWeil.Money.scale 112640000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 11263999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999722711170000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 10240000 (Real.log 1)) + (qq271 + qq20 + qq270) + qq278) qq281 qq7 (HeckeWeil.Money.payLeft _ _ _ qq278 _ qq273)
     have qq283 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 7808204799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999807769186308 1 + HeckeWeil.Money.scale 112640000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 11263999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999722711170000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 10240000 (Real.log 1))) _ (@HeckeWeil.Money.payLeft 10240000 _ _ qq270 qq8 (@HeckeWeil.Money.payLeft 10240000 qq271 _ qq20 qq8
       (@HeckeWeil.Money.payLeaf 10240000 10240000 qq8)))
     have qq285 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 112640000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _
       (HeckeWeil.Money.payLeaf 0 5120000 qq254)
     have qq286 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ qq285
     let qq287 := HeckeWeil.Money.scale 20480000 qq8
     let qq288 := HeckeWeil.Money.scale 7808204799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999807769186308 1 + HeckeWeil.Money.scale 112640000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 11263999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999722711170000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 10240000 (Real.log 1)) + (qq287 + qq20 + qq270)
     have qq289 := HeckeWeil.Money.payRight _ _ _ qq288 _ (HeckeWeil.Money.payRight _ _ _ qq276 _ qq286)
     have qq290 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 7808204799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999807769186308 1 + HeckeWeil.Money.scale 112640000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 11263999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999722711170000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 10240000 (Real.log 1))) _ (@HeckeWeil.Money.payLeft 204800000 _ _ qq270 qq7 (@HeckeWeil.Money.payRight 204800000 qq20 _ qq287 qq7
       (@HeckeWeil.Money.payLeaf 0 204800000 qq7)))
     let qq291 := HeckeWeil.Money.scale 0 qq254
     let qq292 := qq291 + HeckeWeil.Money.scale 112640000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
     let qq293 := qq276 + (qq292 + (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))
     let qq294 := qq287 + HeckeWeil.Money.scale 204800000 qq7
     let qq295 := qq294 + qq270
     let qq296 := HeckeWeil.Money.scale 7808204799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999807769186308 1 + HeckeWeil.Money.scale 112640000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 11263999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999722711170000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 10240000 (Real.log 1)) + qq295 + qq293
     have qq297 := HeckeWeil.Money.payScale 5120000 40 (qq288 + qq293) qq296 qq7 (HeckeWeil.Money.payLeft _ _ _ qq293 _ qq290)
     have qq299 := HeckeWeil.Money.payLeaf 7807078399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999807769186308 1126400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
     have qq300 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 112640000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq299
     have qq301 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 11263999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999722711170000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 10240000 (Real.log 1)) _ qq300
     have qq302 := HeckeWeil.Money.payLeft _ _ _ qq293 _ (HeckeWeil.Money.payLeft _ _ _ qq295 _ qq301)
     let qq303 := HeckeWeil.Money.scale 7807078399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999807769186308 1 + HeckeWeil.Money.scale 112640000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 11263999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999722711170000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 10240000 (Real.log 1)) + qq295
     let qq304 := qq303 + qq293
     have qq305 := HeckeWeil.Money.payScale 112640000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 qq304 qq296 1 qq302
     have qq306 := HeckeWeil.Money.payLeaf 112640000 112640000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     have qq307 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 7807078399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999807769186308 1) _ qq306
     have qq308 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 11263999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999722711170000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 10240000 (Real.log 1)) _ qq307
     have qq309 := HeckeWeil.Money.payLeft _ _ _ qq293 _ (HeckeWeil.Money.payLeft _ _ _ qq295 _ qq308)
     have qq310 := HeckeWeil.Money.payScale 112640000 1 qq304 (HeckeWeil.Money.scale 7807078399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999807769186308 1 + HeckeWeil.Money.scale 225280000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 11263999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999722711170000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 10240000 (Real.log 1)) + qq295 + qq293)
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) qq309
     have qq312 := HeckeWeil.Money.payLeaf 112640000 112640000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
     have qq313 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _
       (HeckeWeil.Money.payRight _ _ _ qq291 _ qq312)
     have qq314 := HeckeWeil.Money.payRight _ _ _ qq303 _ (HeckeWeil.Money.payRight _ _ _ qq276 _ qq313)
     have qq317 := HeckeWeil.Money.payLeaf 10240000 10240000 (Real.log 1)
     have qq318 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 11263999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999722711170000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq317
     have qq319 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 7807078399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999807769186308 1 + HeckeWeil.Money.scale 112640000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq318
     let qq320 := qq291 + HeckeWeil.Money.scale 225280000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
     have qq321 := HeckeWeil.Money.payLeft _ _ _ (qq276 + (qq320 + (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))) _
       (HeckeWeil.Money.payLeft _ _ _ qq295 _ qq319)
     have qq323 := HeckeWeil.Money.payLeaf 0 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
     have qq324 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ qq323
     have qq325 := HeckeWeil.Money.payRight _ _ _ qq276 _ (HeckeWeil.Money.payRight _ _ _ qq320 _ qq324)
     let qq326 := HeckeWeil.Money.scale 7807078399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999807769186308 1 + HeckeWeil.Money.scale 112640000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 11263999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999722711170000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 20480000 (Real.log 1)) + qq295
     have qq327 := HeckeWeil.Money.payLeaf 10240000 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
     have qq328 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq327
     have qq329 := HeckeWeil.Money.payRight _ _ _ qq276 _ (HeckeWeil.Money.payRight _ _ _ qq320 _ qq328)
     have qq330 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq326 _ qq329)
     have qq331 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq326 _ qq325) qq330
     have qq332 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 7807078399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999807769186308 1 + HeckeWeil.Money.scale 112640000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 11263999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999722711170000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 20480000 (Real.log 1))) _ (@HeckeWeil.Money.payRight 10240000 qq270 _ qq294 _ (@HeckeWeil.Money.payRight 10240000 _ _ qq269 _
       (@HeckeWeil.Money.payLeaf 10240000 10240000 _)))
     let qq333 := qq276 + (qq320 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))
     let qq335 := qq294 + (qq269 + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 4)))
     have qq336 := HeckeWeil.Money.payLeaf 11263999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999722690690000 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq337 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10240000 (Real.log 1)) _ qq336
     have qq338 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 7807078399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999807769186308 1 + HeckeWeil.Money.scale 112640000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq337
     have qq339 := HeckeWeil.Money.payLeft _ _ _ qq333 _ (HeckeWeil.Money.payLeft _ _ _ qq335 _ qq338)
     let qq340 := HeckeWeil.Money.scale 7807078399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999807769186308 1 + HeckeWeil.Money.scale 112640000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 11263999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999722690690000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 10240000 (Real.log 1)) + qq335
     have qq341 := HeckeWeil.Money.payScale 10240000 2 (qq340 + qq333)
       (HeckeWeil.Money.scale 7807078399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999807769186308 1 + HeckeWeil.Money.scale 112640000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 11263999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999722711170000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 10240000 (Real.log 1)) + qq335 + qq333) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq339
     have qq342 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq341 (@HeckeWeil.Money.payLeft 10240000 _ _ qq333 _ (@HeckeWeil.Money.payLeft 10240000 _ _ qq335 _ qq319))
     let qq344 := qq320 + (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))
     have qq345 := HeckeWeil.Money.payLeft _ _ _ qq344 _ (@HeckeWeil.Money.payLeft 10240000 _ qq274 qq275 qq249 (@HeckeWeil.Money.payRight 10240000 _ _ _ qq249 (@HeckeWeil.Money.payLeaf 0 10240000 qq249)))
     have qq346 := HeckeWeil.Money.payScale 5120000 2 (qq340 + (HeckeWeil.Money.scale 5120000 qq253 + HeckeWeil.Money.scale 0 qq249 + qq275 + qq344)) (qq340 + (qq276 + qq344)) qq249 (HeckeWeil.Money.payRight _ _ _ qq340 _ qq345)
     have qq347 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq249) _ (HeckeWeil.Money.payLeaf 5120000 5120000 qq253)
     have qq348 := HeckeWeil.Money.payLeft _ _ _ qq344 _ (HeckeWeil.Money.payLeft _ _ _ qq275 _ qq347)
     have qq351 := HeckeWeil.Money.payLeaf 10240000 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 4))
     have qq352 := HeckeWeil.Money.payRight _ _ _ (qq271 + HeckeWeil.Money.scale 204800000 qq7) _ (HeckeWeil.Money.payRight _ _ _ qq269 _ qq351)
     have qq353 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 7807078399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999807769186308 1 + HeckeWeil.Money.scale 112640000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 11263999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999722690690000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 10240000 (Real.log 1))) _ qq352
     let qq354 := HeckeWeil.Money.scale 10240000 qq253
     let qq355 := qq354 + HeckeWeil.Money.scale 0 qq249 + qq275 + qq344
     have qq356 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 204800000 qq7) _ (HeckeWeil.Money.payLeaf 10240000 10240000 qq8)
     have qq357 := HeckeWeil.Money.payLeft _ _ _ (qq269 + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 4))) _ qq356
     have qq358 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 7807078399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999807769186308 1 + HeckeWeil.Money.scale 112640000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 11263999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999722690690000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 10240000 (Real.log 1))) _ qq357
     have qq359 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq355 _ qq353) (HeckeWeil.Money.payLeft _ _ _ qq355 _ qq358)
     have qq360 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 4))) _ (HeckeWeil.Money.payLeaf 10240000 10240000 qq14)
     have qq361 := HeckeWeil.Money.payRight _ _ _ (qq271 + HeckeWeil.Money.scale 204800000 qq7) _ qq360
     have qq362 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 7807078399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999807769186308 1 + HeckeWeil.Money.scale 112640000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 11263999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999722690690000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 10240000 (Real.log 1))) _ qq361
     have qq364 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))) _ (HeckeWeil.Money.payLeaf 0 10240000 qq241)
     have qq365 := HeckeWeil.Money.payRight _ _ _ (qq354 + HeckeWeil.Money.scale 0 qq249) _ qq364
     let qq366 := HeckeWeil.Money.scale 20480000 qq14
     let qq367 := qq366 + HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 4))
     let qq368 := qq271 + HeckeWeil.Money.scale 204800000 qq7 + qq367
     let qq369 := HeckeWeil.Money.scale 7807078399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999807769186308 1 + HeckeWeil.Money.scale 112640000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 11263999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999722690690000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 10240000 (Real.log 1)) + qq368
     have qq370 := HeckeWeil.Money.payRight _ _ _ qq369 _ (HeckeWeil.Money.payLeft _ _ _ qq344 _ qq365)
     have qq371 := HeckeWeil.Money.payLeaf 10240000 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))
     let qq372 := HeckeWeil.Money.scale 0 qq241
     have qq373 := HeckeWeil.Money.payRight _ _ _ (qq354 + HeckeWeil.Money.scale 0 qq249) _ (HeckeWeil.Money.payRight _ _ _ qq372 _ qq371)
     have qq374 := HeckeWeil.Money.payRight _ _ _ qq369 _ (HeckeWeil.Money.payLeft _ _ _ qq344 _ qq373)
     have qq375 := HeckeWeil.Money.payRight _ _ _ qq354 _ (HeckeWeil.Money.payLeaf 0 10240000 qq249)
     have qq376 := HeckeWeil.Money.payLeft _ _ _ (qq372 + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))) _ qq375
     have qq377 := HeckeWeil.Money.payRight _ _ _ qq369 _ (HeckeWeil.Money.payLeft _ _ _ qq344 _ qq376)
     have qq379 := HeckeWeil.Money.payLeaf 0 7807078399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999807769186308 1
     have qq380 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 112640000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq379
     have qq381 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 11263999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999722690690000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 10240000 (Real.log 1)) _ qq380
     let qq382 := qq354 + HeckeWeil.Money.scale 10240000 qq249
     let qq383 := qq382 + (qq372 + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))) + qq344
     have qq384 := HeckeWeil.Money.payLeft _ _ _ qq383 _ (HeckeWeil.Money.payLeft _ _ _ qq368 _ qq381)
     let qq385 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 112640000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 11263999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999722690690000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 10240000 (Real.log 1)) + qq368 + qq383
     have qq386 := HeckeWeil.Money.payScale 1126399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999972265068 6931 qq385 (qq369 + qq383) 1 qq384
     have qq387 := HeckeWeil.Money.payLeaf 11263999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999722690690000 11263999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999722650680000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq388 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10240000 (Real.log 1)) _ qq387
     have qq389 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 112640000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq388
     have qq390 := HeckeWeil.Money.payLeft _ _ _ qq383 _ (HeckeWeil.Money.payLeft _ _ _ qq368 _ qq389)
     let qq391 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 112640000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 22527999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999445341370000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 10240000 (Real.log 1)) + qq368 + qq383
     have qq392 := HeckeWeil.Money.payScale 1126399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999972265068 10000 qq385 qq391 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq390
     have qq394 := HeckeWeil.Money.payLeaf 11263999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999722650680000 11263999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999722690690000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq395 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10240000 (Real.log 1)) _ qq394
     have qq396 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 112640000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq395
     have qq397 := HeckeWeil.Money.payLeft _ _ _ qq383 _ (HeckeWeil.Money.payLeft _ _ _ qq368 _ qq396)
     let qq398 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 112640000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 11263999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999722650680000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 10240000 (Real.log 1)) + qq368 + qq383
     have qq399 := HeckeWeil.Money.payScale 1126399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999972269069 10000 qq398 qq391 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq397
     have qq400 := HeckeWeil.Money.payLeaf 0 7808204799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999807769186308 1
     have qq401 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 112640000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq400
     have qq402 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 11263999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999722650680000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 10240000 (Real.log 1)) _ qq401
     have qq403 := HeckeWeil.Money.payLeft _ _ _ qq383 _ (HeckeWeil.Money.payLeft _ _ _ qq368 _ qq402)
     let qq404 := HeckeWeil.Money.scale 7808204799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999807769186308 1 + HeckeWeil.Money.scale 112640000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 11263999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999722650680000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 10240000 (Real.log 1)) + qq368
     let qq405 := qq404 + qq383
     have qq406 := HeckeWeil.Money.payScale 1126399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999972269069 6932 qq398 qq405 1 qq403
     let qq409 := qq372 + HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))
     let qq410 := qq382 + qq409
     let qq411 := qq410 + qq344
     let qq412 := qq404 + qq411
     have qq413 := HeckeWeil.Money.payScale 2500 4096 qq412 qq405 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) (@HeckeWeil.Money.payRight 10240000 _ qq383 qq404 _ (@HeckeWeil.Money.payLeft 10240000 _ _ qq344 _
       (@HeckeWeil.Money.payRight 10240000 _ _ qq382 _ (HeckeWeil.Money.payRight _ _ _ qq372 _ qq371))))
     have qq414 := HeckeWeil.Money.payLeaf 11263999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999722650680000 16232500 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq415 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10240000 (Real.log 1)) _ qq414
     have qq416 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 7808204799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999807769186308 1 + HeckeWeil.Money.scale 112640000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq415
     have qq417 := HeckeWeil.Money.payLeft _ _ _ qq411 _ (HeckeWeil.Money.payLeft _ _ _ qq368 _ qq416)
     let qq418 := HeckeWeil.Money.scale 7808204799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999807769186308 1 + HeckeWeil.Money.scale 112640000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 11263999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999722666912500
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 10240000 (Real.log 1)) + qq368
     have qq419 := HeckeWeil.Money.payScale 2500 6493 qq412 (qq418 + qq411) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq417
     have qq421 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 7808204799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999807769186308 1 + HeckeWeil.Money.scale 112640000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 11263999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999722666912500
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 10240000 (Real.log 1))) _ (@HeckeWeil.Money.payLeft 112640000 _ qq279 qq367 qq7 (@HeckeWeil.Money.payRight 112640000 _ _ qq271 qq7
       (@HeckeWeil.Money.payLeaf 204800000 112640000 qq7)))
     let qq422 := qq292 + (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))
     have qq423 := HeckeWeil.Money.payLeft _ _ _ (qq410 + qq422) _ qq421
     let qq425 := HeckeWeil.Money.scale 7808204799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999807769186308 1 + HeckeWeil.Money.scale 112640000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 11263999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999722666912500
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 10240000 (Real.log 1)) + (qq279 + qq367)
     have qq426 := HeckeWeil.Money.payRight _ _ _ qq425 _ (@HeckeWeil.Money.payLeft 5120000 _ qq410 qq422 qq253 (@HeckeWeil.Money.payLeft 5120000 qq274 qq382 qq409 qq253 (@HeckeWeil.Money.payLeft 5120000 _ qq354 _ qq253
       (HeckeWeil.Money.payLeaf 5120000 5120000 qq253))))
     have qq428 := HeckeWeil.Money.payLeaf 11263999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999722666912500 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq429 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10240000 (Real.log 1)) _ qq428
     have qq430 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 7808204799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999807769186308 1 + HeckeWeil.Money.scale 112640000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq429
     let qq431 := qq274 + qq409
     let qq432 := qq277 + (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))
     let qq433 := qq431 + qq432
     have qq434 := HeckeWeil.Money.payLeft _ _ _ qq433 _ (HeckeWeil.Money.payLeft _ _ _ qq280 _ qq430)
     let qq435 := HeckeWeil.Money.scale 7808204799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999807769186308 1 + HeckeWeil.Money.scale 112640000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 11263999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999722687392500
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 10240000 (Real.log 1)) + qq280
     have qq436 := HeckeWeil.Money.payScale 10240000 2 (HeckeWeil.Money.scale 7808204799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999807769186308 1 + HeckeWeil.Money.scale 112640000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 11263999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999722666912500
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 10240000 (Real.log 1)) + qq280 + qq433) (qq435 + qq433) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq434
     have qq437 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq436 (@HeckeWeil.Money.payRight 10240000 qq433 _ qq435 qq241 (@HeckeWeil.Money.payLeft 10240000 qq431 qq276 qq432 qq241
       (@HeckeWeil.Money.payRight 10240000 qq409 qq275 qq274 qq241 qq364)))
     let qq439 := qq435 + qq278
     have qq440 := HeckeWeil.Money.payScale 2500 4096 qq439 (qq435 + (qq276 + qq432)) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) (@HeckeWeil.Money.payRight 10240000 qq278 _ qq435 _ (@HeckeWeil.Money.payRight 10240000 _ qq432 qq276 _
       (@HeckeWeil.Money.payRight 10240000 _ _ qq277 _ qq328)))
     have qq441 := HeckeWeil.Money.payLeaf 11263999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999722687392500 23777500 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq442 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10240000 (Real.log 1)) _ qq441
     have qq443 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 7808204799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999807769186308 1 + HeckeWeil.Money.scale 112640000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq442
     have qq444 := HeckeWeil.Money.payLeft _ _ _ qq278 _ (HeckeWeil.Money.payLeft _ _ _ qq280 _ qq443)
     have qq445 := HeckeWeil.Money.payScale 2500 9511 qq439 qq281 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq444
     have qq451 := fun (qq248 : qq241 = Real.log (HeckeWeil.Money.NormLemma.qp 2 0) + qq249) (qq250 : qq14 = qq251) (qq252 : qq253 ≤ qq254) (qq255 : HeckeWeil.Money.scale 2 qq249 = qq253) (qq256 : Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ qq7) (qq257 : HeckeWeil.Money.scale 4096 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2 0)) ≤ HeckeWeil.Money.scale 6493 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq258 : HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) ≤ HeckeWeil.Money.scale 9511 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0))) (qq259 : Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (qq260 : Real.log
       (HeckeWeil.Money.NormLemma.qp 3 4) = Real.log (HeckeWeil.Money.NormLemma.qp 3 0) + -Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) (qq261 : HeckeWeil.Money.scale 10000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (qq262 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq263 : Real.log 1 = 0) (qq264 : Real.log
       (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
       (qq265 : HeckeWeil.Money.scale 1
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
       (qq266 : qq254 = HeckeWeil.Money.scale 40 qq7) (qq267 : qq8 = HeckeWeil.Money.scale 31 qq7) => have qq284 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq282 (HeckeWeil.Money.payLeft _ _ _ qq278 _ qq283)
       (HeckeWeil.Money.flipEq _ _ qq267) :); have qq298 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq289 qq297 (HeckeWeil.Money.weakenEq _ _ qq266) :); have qq311 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq305 qq310
       (@HeckeWeil.Money.flipEq _ _ qq265) :); have qq315 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq309 qq314 (@HeckeWeil.Money.flipEq _ _ qq264) :); have qq316 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq284 qq298)
       (HeckeWeil.Money.stepLL _ _ _ qq311 qq315) :); have qq322 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 10240000 _) qq321 (HeckeWeil.Money.flipEq _ _ qq263) :); have qq334 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq331
       (HeckeWeil.Money.payLeft _ _ _ qq333 _ qq332) (@HeckeWeil.Money.flipEq _ _ qq260) :); have qq343 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq342 (@HeckeWeil.Money.payRight 10240000 qq333 _ qq340 _ qq325)
       (@HeckeWeil.Money.flipEq _ _ qq259) :); have qq349 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq346 (HeckeWeil.Money.payRight _ _ _ qq340 _ qq348) (HeckeWeil.Money.weakenEq _ _ qq255) :); have qq350 := (HeckeWeil.Money.stepLL _ _ _
       (HeckeWeil.Money.stepLL _ _ _ qq322 qq334) (HeckeWeil.Money.stepLL _ _ _ qq343 qq349) :); have qq363 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq359 (HeckeWeil.Money.payLeft _ _ _ qq355 _ qq362) (HeckeWeil.Money.flipEq _ _ qq250) :);
       have qq378 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq370 (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq374 qq377) (@HeckeWeil.Money.weakenEq qq241 _ qq248) :); have qq393 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq386 qq392 qq262 :);
       have qq407 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq399 qq406 qq261 :); have qq408 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq363 qq378) (HeckeWeil.Money.stepTT _ _ _ qq393 qq407) :);
       have qq420 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq413 qq419 qq257 :); have qq424 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 112640000 _ qq411 qq418 _ (@HeckeWeil.Money.payRight 112640000 _ qq344 qq410 _
       (@HeckeWeil.Money.payLeft 112640000 qq292 qq320 _ _ (HeckeWeil.Money.payRight _ _ _ qq291 _ qq312)))) qq423 qq256 :); have qq427 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq426 (@HeckeWeil.Money.payRight 5120000 _ _ qq425 qq254
       (@HeckeWeil.Money.payRight 5120000 qq422 _ _ qq254 (@HeckeWeil.Money.payLeft 5120000 qq292 qq277 _ qq254 qq285))) qq252 :); have qq446 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq440 qq445 qq258 :); have qq450 := (fun
       (qq268 : qq14 ≤ qq242) => have qq438 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 10240000 _ qq425 _ qq14 (@HeckeWeil.Money.payRight 10240000 qq280 _ _ qq14
       (@HeckeWeil.Money.payRight 10240000 qq270 qq367 qq279 qq14 qq360))) qq437 qq268 :); have qq447 := (HeckeWeil.Money.stepLL _ _ _ qq427 (HeckeWeil.Money.stepLL _ _ _ qq438 qq446) :); have qq448 := (HeckeWeil.Money.stepLL _ _ _
       (HeckeWeil.Money.stepLL _ _ _ qq420 qq424) qq447 :); have qq449 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq316 qq350) (HeckeWeil.Money.stepTL _ _ _ qq408 qq448) :); (HeckeWeil.Money.crash _ qq449 :) :);
       (HeckeWeil.Money.refuteLe _ _ qq450 :)
     have qq452 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq2) (HeckeWeil.Money.NormLemma.qp_nat 39)
     have qq453 := HeckeWeil.Money.NormLemma.tr _ _ _ qq452 (HeckeWeil.Money.NormLemma.rpnat qq2 39)
     have qq454 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN qq2 40) qq453
     have qq455 := HeckeWeil.Money.Translate.r_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast n)) qq454
     have qq456 := HeckeWeil.Money.Translate.yes _ _ qq455 (DimensionsV.blocks dim)
     have qq457 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 40 qq103) (HeckeWeil.Money.flipEq _ _ qq456)
     have qq458 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 2 0 qq5) (HeckeWeil.Money.DB.sqrtP _ qq457)
     have qq459 := HeckeWeil.Money.DB.logPosLe _ _ qq457 (HeckeWeil.Money.weakenEq _ _ qq456)
     have qq460 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast n))
     have qq461 := HeckeWeil.Money.LogConst.powBound 2 1 4096 6493 rfl
     have qq462 := HeckeWeil.Money.LogConst.powBound 4 1 4096 9511 rfl
     have qq463 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
     have qq464 := HeckeWeil.Money.protectCut _ qq451 (HeckeWeil.Money.DB.mulLogP _ _ qq458) (HeckeWeil.Money.DB.mulLogP _ _ qq105) qq459 (HeckeWeil.Money.DB.sqrtLog _ qq460) (@HeckeWeil.Money.DB.logPosLe _ qq2
       (@Real.exp_pos _) qq102) qq461 qq462 (HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl) (HeckeWeil.Money.LogConst.ratLog 3 4) HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower Real.log_one (@Real.log_exp _) qq463
       (HeckeWeil.Money.DB.powLog qq2 40) (HeckeWeil.Money.DB.powLog qq2 31)
     let qq466 := Real.log qq155
     let qq467 := HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq466
     have qq472 := fun (qq465 : qq467 ≤ qq14) (qq468 : 0 < qq13) => have qq471 := (fun (qq469 : qq13 < qq164) => HeckeWeil.Money.absurdLt _ _ (@HeckeWeil.Money.Bridge.cmpLt _ qq13 qq14 (HeckeWeil.Money.Bridge.right qq13) _ qq164 qq467
       (@HeckeWeil.Money.Bridge.dyadic _ qq155 qq466 (@HeckeWeil.Money.Bridge.right qq155) 1) qq468 qq469) qq465 :); (HeckeWeil.Money.refuteLt _ _ qq471 :)
     let qq474 := Real.log (Nat.cast k)
     let qq476 := Real.log qq154
     let qq478 := Real.log qq153
     let qq479 := Real.log (Nat.cast k * Nat.cast n)
     let qq496 := Real.log qq152
     let qq500 := HeckeWeil.Money.scale 10240000 (Real.log 1) + qq271
     let qq501 := HeckeWeil.Money.scale 3549183999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999807769186308 1 + HeckeWeil.Money.scale 51200000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 5119999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999722711170000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq500)
     have qq502 := HeckeWeil.Money.payLeft _ _ _ qq269 _ (HeckeWeil.Money.payLeaf 153600000 317440000 qq7)
     let qq503 := HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 4)) + (HeckeWeil.Money.scale 10240000 qq496 + HeckeWeil.Money.scale 10240000 qq478)
     have qq504 := HeckeWeil.Money.payRight _ _ _ qq501 _ (HeckeWeil.Money.payLeft _ _ _ qq503 _ qq502)
     let qq505 := HeckeWeil.Money.scale 10240000 qq476
     let qq506 := HeckeWeil.Money.scale 10240000 qq466
     let qq507 := qq505 + qq506
     let qq508 := HeckeWeil.Money.scale 10240000 qq479 + HeckeWeil.Money.scale 10240000 qq474 + (qq354 + qq507)
     let qq509 := HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 5 0)) + (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) + HeckeWeil.Money.scale 10240000 qq254)
     let qq510 := qq508 + (qq509 + (HeckeWeil.Money.scale 51200000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 10240000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))))
     let qq511 := HeckeWeil.Money.scale 153600000 qq7 + qq269 + qq503
     let qq512 := HeckeWeil.Money.scale 471040000 qq7 + qq269 + qq503
     let qq513 := qq501 + qq512 + qq510
     have qq514 := HeckeWeil.Money.payScale 10240000 31 (qq501 + qq511 + qq510) qq513 qq7 (HeckeWeil.Money.payLeft _ _ _ qq510 _ qq504)
     have qq515 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10240000 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 10240000 10240000 qq8)
     have qq516 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5119999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999722711170000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq515
     have qq517 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3549183999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999807769186308 1 + HeckeWeil.Money.scale 51200000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq516
     have qq518 := HeckeWeil.Money.payLeft _ _ _ qq510 _ (HeckeWeil.Money.payLeft _ _ _ qq511 _ qq517)
     let qq520 := HeckeWeil.Money.scale 10240000 (Real.log 1) + qq287
     let qq521 := HeckeWeil.Money.scale 5119999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999722711170000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq520
     let qq522 := HeckeWeil.Money.scale 3549183999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999807769186308 1 + HeckeWeil.Money.scale 51200000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq521
     have qq523 := HeckeWeil.Money.payRight _ _ _ qq522 _ (@HeckeWeil.Money.payLeft 153600000 _ _ qq503 qq7 (@HeckeWeil.Money.payLeft 153600000 qq20 _ qq269 qq7 (@HeckeWeil.Money.payLeaf 0 153600000 qq7)))
     let qq524 := qq20 + qq269
     have qq525 := HeckeWeil.Money.payScale 10240000 15 (qq522 + (qq524 + qq503) + qq510) (qq522 + qq511 + qq510) qq7 (HeckeWeil.Money.payLeft _ _ _ qq510 _ qq523)
     have qq526 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10240000 qq478) _ (HeckeWeil.Money.payLeaf 10240000 10240000 qq496)
     have qq527 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 4))) _ qq526
     have qq528 := HeckeWeil.Money.payRight _ _ _ qq522 _ (HeckeWeil.Money.payRight _ _ _ qq524 _ qq527)
     have qq530 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 qq496) _ (HeckeWeil.Money.payLeaf 0 10240000 qq478)
     have qq531 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 4))) _ qq530
     have qq532 := HeckeWeil.Money.payRight _ _ _ qq522 _ (HeckeWeil.Money.payRight _ _ _ qq524 _ qq531)
     have qq533 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq478) _ (HeckeWeil.Money.payLeaf 10240000 10240000 qq496)
     have qq534 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 4))) _ qq533
     have qq535 := HeckeWeil.Money.payRight _ _ _ qq522 _ (HeckeWeil.Money.payRight _ _ _ qq524 _ qq534)
     have qq536 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq510 _ qq535)
     have qq538 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))) _ (HeckeWeil.Money.payLeaf 0 10240000 qq254)
     have qq539 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 5 0))) _ qq538
     have qq540 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 51200000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 10240000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))) _ qq539
     let qq541 := HeckeWeil.Money.scale 10240000 qq496 + HeckeWeil.Money.scale 0 qq478
     let qq542 := HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 4)) + qq541
     let qq543 := qq522 + (qq524 + qq542)
     have qq544 := HeckeWeil.Money.payRight _ _ _ qq543 _ (HeckeWeil.Money.payRight _ _ _ qq508 _ qq540)
     have qq545 := HeckeWeil.Money.payRight _ _ _ qq522 _ (@HeckeWeil.Money.payLeft 409600000 qq524 _ qq542 qq7 (@HeckeWeil.Money.payLeft 409600000 qq20 _ qq269 qq7 (@HeckeWeil.Money.payLeaf 0 409600000 qq7)))
     let qq546 := HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) + qq291
     let qq547 := HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 5 0)) + qq546
     let qq548 := qq508 + (qq547 + (HeckeWeil.Money.scale 51200000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 10240000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))))
     let qq549 := HeckeWeil.Money.scale 409600000 qq7 + qq269
     let qq550 := qq549 + qq542
     let qq551 := qq522 + qq550 + qq548
     have qq552 := HeckeWeil.Money.payScale 10240000 40 (qq543 + qq548) qq551 qq7 (HeckeWeil.Money.payLeft _ _ _ qq548 _ qq545)
     have qq554 := HeckeWeil.Money.payLeaf 3548671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999807769186308 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
     have qq555 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 51200000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq554
     have qq556 := HeckeWeil.Money.payLeft _ _ _ qq550 _ (HeckeWeil.Money.payLeft _ _ _ qq521 _ qq555)
     let qq557 := HeckeWeil.Money.scale 3548671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999807769186308 1 + HeckeWeil.Money.scale 51200000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq521 + qq550
     let qq558 := qq557 + qq548
     have qq559 := HeckeWeil.Money.payScale 51200000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 qq558 qq551 1 (HeckeWeil.Money.payLeft _ _ _ qq548 _ qq556)
     have qq560 := HeckeWeil.Money.payLeaf 51200000 51200000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     have qq561 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3548671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999807769186308 1) _ qq560
     have qq562 := HeckeWeil.Money.payLeft _ _ _ qq550 _ (HeckeWeil.Money.payLeft _ _ _ qq521 _ qq561)
     have qq563 := HeckeWeil.Money.payScale 51200000 1 qq558 (HeckeWeil.Money.scale 3548671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999807769186308 1 + HeckeWeil.Money.scale 102400000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq521 + qq550 + qq548)
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ qq548 _ qq562)
     have qq567 := HeckeWeil.Money.payLeaf 51200000 51200000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
     have qq568 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ qq567
     have qq569 := HeckeWeil.Money.payRight _ _ _ qq508 _ (HeckeWeil.Money.payRight _ _ _ qq547 _ qq568)
     have qq571 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5119999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999722711170000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
       (HeckeWeil.Money.payLeft _ _ _ qq287 _ qq317)
     have qq572 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3548671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999807769186308 1 + HeckeWeil.Money.scale 51200000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq571
     have qq573 := HeckeWeil.Money.payLeft _ _ _ (qq508 + (qq547 + (HeckeWeil.Money.scale 102400000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 10240000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))))) _ (HeckeWeil.Money.payLeft _ _ _ qq550 _ qq572)
     let qq575 := HeckeWeil.Money.scale 3548671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999807769186308 1 + HeckeWeil.Money.scale 51200000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 5119999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999722711170000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 20480000 (Real.log 1) + qq287))
     let qq576 := qq575 + qq550
     have qq577 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 102400000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq324
     have qq578 := HeckeWeil.Money.payRight _ _ _ qq508 _ (HeckeWeil.Money.payRight _ _ _ qq547 _ qq577)
     have qq579 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 102400000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq328
     have qq580 := HeckeWeil.Money.payRight _ _ _ qq508 _ (HeckeWeil.Money.payRight _ _ _ qq547 _ qq579)
     have qq581 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq576 _ qq580)
     have qq582 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq576 _ qq578) qq581
     have qq583 := HeckeWeil.Money.payLeft _ _ _ (qq508 + (qq547 + (HeckeWeil.Money.scale 102400000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))))) _ (@HeckeWeil.Money.payRight 10240000 qq550 _ qq575 _ (@HeckeWeil.Money.payRight 10240000 qq542 _ qq549 _
       (@HeckeWeil.Money.payLeft 10240000 _ _ qq541 _ qq351)))
     have qq586 := HeckeWeil.Money.payLeaf 0 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 5 0))
     have qq587 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 102400000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))) _ (HeckeWeil.Money.payLeft _ _ _ qq546 _ qq586)
     let qq588 := qq549 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 4)) + qq541)
     let qq589 := qq575 + qq588
     have qq590 := HeckeWeil.Money.payRight _ _ _ qq589 _ (HeckeWeil.Money.payRight _ _ _ qq508 _ qq587)
     have qq591 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 5 0))) _ (HeckeWeil.Money.payLeft _ _ _ qq291 _ qq371)
     have qq592 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 102400000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))) _ qq591
     have qq593 := HeckeWeil.Money.payRight _ _ _ qq589 _ (HeckeWeil.Money.payRight _ _ _ qq508 _ qq592)
     let qq594 := HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) + qq291
     let qq595 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 5 0)) + qq594
     let qq596 := qq508 + (qq595 + (HeckeWeil.Money.scale 102400000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))))
     have qq597 := HeckeWeil.Money.payScale 10240000 1 (qq589 + (qq508 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 5 0)) + qq546 + (HeckeWeil.Money.scale 102400000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))))) (qq589 + qq596) (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) qq593
     have qq598 := HeckeWeil.Money.payLeaf 5119999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999722711170000 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq599 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log 1) + qq287) _ qq598
     have qq600 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3548671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999807769186308 1 + HeckeWeil.Money.scale 51200000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq599
     have qq601 := HeckeWeil.Money.payLeft _ _ _ qq596 _ (HeckeWeil.Money.payLeft _ _ _ qq588 _ qq600)
     have qq603 := HeckeWeil.Money.payLeaf 5119999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999722700930000 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq604 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3548671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999807769186308 1 + HeckeWeil.Money.scale 51200000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ qq520 _ qq603)
     have qq605 := HeckeWeil.Money.payLeft _ _ _ qq596 _ (HeckeWeil.Money.payLeft _ _ _ qq588 _ qq604)
     let qq606 := HeckeWeil.Money.scale 3548671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999807769186308 1 + HeckeWeil.Money.scale 51200000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 5119999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999722700930000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq520) + qq588
     have qq607 := HeckeWeil.Money.payScale 10240000 2 (qq606 + qq596)
       (HeckeWeil.Money.scale 3548671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999807769186308 1 + HeckeWeil.Money.scale 51200000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 5119999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999722721410000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq520) + qq588 + qq596) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq605
     have qq608 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5119999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999722721410000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
       (HeckeWeil.Money.payLeft _ _ _ qq287 _ qq317)
     have qq609 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3548671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999807769186308 1 + HeckeWeil.Money.scale 51200000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq608
     have qq610 := HeckeWeil.Money.payLeft _ _ _ qq596 _ (HeckeWeil.Money.payLeft _ _ _ qq588 _ qq609)
     let qq612 := qq595 + (HeckeWeil.Money.scale 102400000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 10240000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))
     have qq613 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10240000 qq474) _ (HeckeWeil.Money.payLeaf 0 10240000 qq479)
     have qq614 := HeckeWeil.Money.payLeft _ _ _ (qq354 + qq507) _ qq613
     have qq615 := HeckeWeil.Money.payRight _ _ _ qq606 _ (HeckeWeil.Money.payLeft _ _ _ qq612 _ qq614)
     have qq616 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq479) _ (HeckeWeil.Money.payLeaf 10240000 10240000 qq474)
     have qq617 := HeckeWeil.Money.payLeft _ _ _ (qq354 + qq507) _ qq616
     have qq618 := HeckeWeil.Money.payRight _ _ _ qq606 _ (HeckeWeil.Money.payLeft _ _ _ qq612 _ qq617)
     have qq619 := HeckeWeil.Money.payLeft _ _ _ qq507 _ (HeckeWeil.Money.payLeaf 10240000 10240000 qq253)
     let qq620 := HeckeWeil.Money.scale 0 qq479 + HeckeWeil.Money.scale 20480000 qq474
     have qq621 := HeckeWeil.Money.payLeft _ _ _ qq612 _ (HeckeWeil.Money.payRight _ _ _ qq620 _ qq619)
     have qq622 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq618 (HeckeWeil.Money.payRight _ _ _ qq606 _ qq621)
     let qq626 := HeckeWeil.Money.scale 20480000 qq253
     let qq627 := qq620 + (qq626 + qq507) + qq612
     let qq628 := HeckeWeil.Money.scale 5119999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999722700930000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq500
     let qq629 := HeckeWeil.Money.scale 3548671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999807769186308 1 + HeckeWeil.Money.scale 51200000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq628
     have qq630 := HeckeWeil.Money.payRight _ _ _ qq629 _ (@HeckeWeil.Money.payRight 10240000 qq542 _ qq549 _ (@HeckeWeil.Money.payLeft 10240000 _ _ qq541 _ qq351))
     have qq631 := HeckeWeil.Money.payLeft _ _ _ qq627 _ (@HeckeWeil.Money.payLeft 10240000 qq629 _ qq588 qq8 (@HeckeWeil.Money.payRight 10240000 qq628 _ _ qq8 (@HeckeWeil.Money.payRight 10240000 qq500 qq520 _ qq8 qq515)))
     have qq632 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq627 _ qq630) qq631
     have qq633 := HeckeWeil.Money.payLeft _ _ _ qq627 _ (@HeckeWeil.Money.payRight 10240000 qq550 _ qq629 qq14 (@HeckeWeil.Money.payLeft 10240000 qq549 _ qq542 qq14 (@HeckeWeil.Money.payRight 10240000 qq269 qq366 _ qq14
       (HeckeWeil.Money.payLeaf 10240000 10240000 qq14))))
     have qq635 := HeckeWeil.Money.payRight _ _ _ qq620 _ (@HeckeWeil.Money.payRight 10240000 _ qq507 qq626 qq476 (@HeckeWeil.Money.payLeft 10240000 _ qq505 qq506 qq476 (@HeckeWeil.Money.payLeaf 0 10240000 qq476)))
     let qq636 := HeckeWeil.Money.scale 409600000 qq7 + qq366
     have qq637 := HeckeWeil.Money.payRight _ _ _ (qq629 + (qq636 + qq542)) _ (HeckeWeil.Money.payLeft _ _ _ qq612 _ qq635)
     have qq638 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10240000 qq496) _ (HeckeWeil.Money.payLeaf 0 10240000 qq478)
     have qq639 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 4))) _ qq638
     have qq640 := HeckeWeil.Money.payRight _ _ _ qq629 _ (HeckeWeil.Money.payRight _ _ _ qq636 _ qq639)
     let qq641 := HeckeWeil.Money.scale 0 qq476
     have qq642 := HeckeWeil.Money.payLeft _ _ _ (qq620 + (qq626 + (qq641 + qq506)) + qq612) _ qq640
     let qq643 := qq636 + qq503
     let qq644 := qq629 + qq643
     have qq645 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 qq474) _ (HeckeWeil.Money.payLeaf 0 10240000 qq479)
     have qq646 := HeckeWeil.Money.payLeft _ _ _ (qq626 + (qq641 + qq506)) _ qq645
     have qq647 := HeckeWeil.Money.payRight _ _ _ qq644 _ (HeckeWeil.Money.payLeft _ _ _ qq612 _ qq646)
     let qq649 := HeckeWeil.Money.scale 10240000 qq479 + HeckeWeil.Money.scale 20480000 qq474
     have qq650 := HeckeWeil.Money.payRight _ _ _ qq649 _ (@HeckeWeil.Money.payRight 10240000 _ _ qq626 qq466 (@HeckeWeil.Money.payRight 10240000 _ qq506 qq641 qq466 (@HeckeWeil.Money.payLeaf 0 10240000 qq466)))
     have qq651 := HeckeWeil.Money.payRight _ _ _ qq644 _ (HeckeWeil.Money.payLeft _ _ _ qq612 _ qq650)
     let qq652 := HeckeWeil.Money.scale 0 qq466
     have qq653 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 102400000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 10240000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))) _ (HeckeWeil.Money.payLeft _ _ _ qq594 _ qq586)
     have qq654 := HeckeWeil.Money.payRight _ _ _ (qq649 + (qq626 + (qq641 + qq652))) _ qq653
     have qq655 := HeckeWeil.Money.payRight _ _ _ qq649 _ (@HeckeWeil.Money.payRight 10240000 _ _ qq626 qq476 (@HeckeWeil.Money.payLeft 10240000 qq641 qq505 qq652 qq476 (@HeckeWeil.Money.payLeaf 0 10240000 qq476)))
     let qq656 := HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 5 0)) + qq594 + (HeckeWeil.Money.scale 102400000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 10240000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))
     have qq657 := HeckeWeil.Money.payRight _ _ _ qq644 _ (HeckeWeil.Money.payLeft _ _ _ qq656 _ qq655)
     have qq658 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq644 _ qq654) qq657
     have qq660 := HeckeWeil.Money.payLeaf 0 3548671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999807769186308 1
     have qq661 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 51200000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq660
     have qq662 := HeckeWeil.Money.payLeft _ _ _ qq643 _ (HeckeWeil.Money.payLeft _ _ _ qq628 _ qq661)
     let qq663 := qq505 + qq652
     let qq664 := qq649 + (qq626 + qq663)
     let qq665 := qq664 + qq656
     let qq666 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 51200000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq628 + qq643 + qq665
     have qq667 := HeckeWeil.Money.payScale 511999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999972265068 6931 qq666 (qq644 + qq665) 1 (HeckeWeil.Money.payLeft _ _ _ qq665 _ qq662)
     have qq668 := HeckeWeil.Money.payLeaf 5119999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999722700930000 5119999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999722650680000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq669 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 51200000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ qq500 _ qq668)
     have qq670 := HeckeWeil.Money.payLeft _ _ _ qq665 _ (HeckeWeil.Money.payLeft _ _ _ qq643 _ qq669)
     let qq671 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 51200000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 10239999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999445351610000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq500) + qq643 + qq665
     have qq672 := HeckeWeil.Money.payScale 511999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999972265068 10000 qq666 qq671 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq670
     have qq674 := HeckeWeil.Money.payLeaf 5119999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999722660920000 5119999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999722690690000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq675 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 51200000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ qq500 _ qq674)
     have qq676 := HeckeWeil.Money.payLeft _ _ _ qq665 _ (HeckeWeil.Money.payLeft _ _ _ qq643 _ qq675)
     let qq677 := HeckeWeil.Money.scale 5119999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999722660920000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq500
     let qq678 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 51200000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq677 + qq643 + qq665
     have qq679 := HeckeWeil.Money.payScale 511999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999972269069 10000 qq678 qq671 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq676
     have qq680 := HeckeWeil.Money.payLeaf 0 3549183999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999807769186308 1
     have qq681 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 51200000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq680
     have qq682 := HeckeWeil.Money.payLeft _ _ _ qq643 _ (HeckeWeil.Money.payLeft _ _ _ qq677 _ qq681)
     let qq683 := HeckeWeil.Money.scale 3549183999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999807769186308 1 + HeckeWeil.Money.scale 51200000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq677 + qq643
     let qq684 := qq683 + qq665
     have qq685 := HeckeWeil.Money.payScale 511999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999972269069 6932 qq678 qq684 1 (HeckeWeil.Money.payLeft _ _ _ qq665 _ qq682)
     have qq689 := HeckeWeil.Money.payRight _ _ _ qq683 _ (@HeckeWeil.Money.payRight 10240000 _ qq656 qq664 _ (@HeckeWeil.Money.payLeft 10240000 qq547 _ _ _ (@HeckeWeil.Money.payRight 10240000 qq546 qq594 _ _
       (HeckeWeil.Money.payLeft _ _ _ qq291 _ qq371))))
     let qq690 := qq664 + (qq547 + (HeckeWeil.Money.scale 102400000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 10240000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))))
     let qq691 := qq683 + qq690
     have qq692 := HeckeWeil.Money.payScale 2500 4096 qq691 qq684 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) qq689
     have qq693 := HeckeWeil.Money.payLeaf 5119999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999722660920000 16232500 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq694 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3549183999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999807769186308 1 + HeckeWeil.Money.scale 51200000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ qq500 _ qq693)
     have qq695 := HeckeWeil.Money.payLeft _ _ _ qq690 _ (HeckeWeil.Money.payLeft _ _ _ qq643 _ qq694)
     let qq696 := HeckeWeil.Money.scale 3549183999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999807769186308 1 + HeckeWeil.Money.scale 51200000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 5119999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999722677152500
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq500)
     let qq697 := qq696 + qq643
     have qq698 := HeckeWeil.Money.payScale 2500 6493 qq691 (qq697 + qq690) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq695
     have qq700 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ qq567
     have qq701 := HeckeWeil.Money.payRight _ _ _ qq664 _ (HeckeWeil.Money.payRight _ _ _ qq547 _ qq700)
     have qq702 := HeckeWeil.Money.payRight _ _ _ qq696 _ (@HeckeWeil.Money.payLeft 51200000 qq636 _ qq503 qq7 (@HeckeWeil.Money.payLeft 51200000 _ _ qq366 qq7 (@HeckeWeil.Money.payLeaf 409600000 51200000 qq7)))
     let qq703 := qq547 + (HeckeWeil.Money.scale 51200000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 10240000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))
     have qq704 := HeckeWeil.Money.payLeft _ _ _ (qq664 + qq703) _ qq702
     let qq706 := qq696 + (HeckeWeil.Money.scale 460800000 qq7 + qq366 + qq503)
     have qq707 := HeckeWeil.Money.payRight _ _ _ qq706 _ (@HeckeWeil.Money.payLeft 10240000 _ qq664 qq703 qq253 (@HeckeWeil.Money.payRight 10240000 _ _ qq649 qq253 (@HeckeWeil.Money.payLeft 10240000 qq354 qq626 qq663 qq253
       (HeckeWeil.Money.payLeaf 10240000 10240000 qq253))))
     let qq710 := qq649 + (qq354 + qq663)
     let qq711 := qq509 + (HeckeWeil.Money.scale 51200000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 10240000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))
     let qq712 := qq710 + qq711
     have qq713 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 460800000 qq7) _ (HeckeWeil.Money.payLeaf 10240000 10240000 qq14)
     have qq714 := HeckeWeil.Money.payRight _ _ _ qq696 _ (HeckeWeil.Money.payLeft _ _ _ qq503 _ qq713)
     let qq715 := HeckeWeil.Money.scale 460800000 qq7 + qq269 + qq503
     have qq716 := HeckeWeil.Money.payLeaf 5119999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999722677152500 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq717 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3549183999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999807769186308 1 + HeckeWeil.Money.scale 51200000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ qq500 _ qq716)
     have qq718 := HeckeWeil.Money.payLeft _ _ _ qq712 _ (HeckeWeil.Money.payLeft _ _ _ qq715 _ qq717)
     let qq719 := HeckeWeil.Money.scale 3549183999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999807769186308 1 + HeckeWeil.Money.scale 51200000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 5119999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999722687392500
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq500)
     let qq720 := qq719 + qq715
     have qq721 := HeckeWeil.Money.payScale 10240000 1 (qq696 + qq715 + qq712) (qq720 + qq712) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq718
     have qq722 := HeckeWeil.Money.payRight _ _ _ qq505 _ (HeckeWeil.Money.payLeaf 0 10240000 qq466)
     have qq723 := HeckeWeil.Money.payRight _ _ _ qq649 _ (HeckeWeil.Money.payRight _ _ _ qq354 _ qq722)
     have qq724 := HeckeWeil.Money.payRight _ _ _ qq720 _ (HeckeWeil.Money.payLeft _ _ _ qq711 _ qq723)
     have qq726 := HeckeWeil.Money.payRight _ _ _ qq720 _ (@HeckeWeil.Money.payLeft 10240000 qq508 _ qq711 qq474 (@HeckeWeil.Money.payLeft 10240000 _ qq649 _ qq474 (@HeckeWeil.Money.payRight 10240000 _ _ _ qq474
       (HeckeWeil.Money.payLeaf 10240000 10240000 qq474))))
     have qq727 := HeckeWeil.Money.payRight _ _ _ qq719 _ (@HeckeWeil.Money.payLeft 10240000 _ _ qq503 qq7 (@HeckeWeil.Money.payLeft 10240000 _ _ qq269 qq7 (@HeckeWeil.Money.payLeaf 460800000 10240000 qq7)))
     let qq728 := qq508 + qq711
     let qq730 := qq719 + qq512
     have qq731 := HeckeWeil.Money.payRight _ _ _ qq730 _ (@HeckeWeil.Money.payRight 10240000 _ qq711 qq508 _ (@HeckeWeil.Money.payRight 10240000 _ _ qq509 _ (@HeckeWeil.Money.payRight 10240000 _ _ _ _ qq328)))
     let qq732 := qq730 + qq510
     have qq733 := HeckeWeil.Money.payScale 2500 4096 qq732 (qq730 + qq728) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) qq731
     have qq734 := HeckeWeil.Money.payLeaf 5119999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999722687392500 23777500 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq735 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3549183999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999807769186308 1 + HeckeWeil.Money.scale 51200000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ qq500 _ qq734)
     have qq736 := HeckeWeil.Money.payLeft _ _ _ qq510 _ (HeckeWeil.Money.payLeft _ _ _ qq512 _ qq735)
     have qq737 := HeckeWeil.Money.payScale 2500 9511 qq732 qq513 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq736
     have qq743 := fun (qq473 : qq474 ≤ qq7) (qq475 : qq466 = Real.log (HeckeWeil.Money.NormLemma.qp 5 0) + qq476) (qq477 : qq476 = qq478 + qq479) (qq480 : qq14 = qq251) (qq481 : qq479 = qq474 + qq253) (qq482 : qq253 ≤ qq254)
       (qq483 : Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ qq7) (qq484 : HeckeWeil.Money.scale 4096 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2 0)) ≤ HeckeWeil.Money.scale 6493 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq485 : HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) ≤ HeckeWeil.Money.scale 9511 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0))) (qq486 : Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (qq487 : Real.log
       (HeckeWeil.Money.NormLemma.qp 5 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (qq488 : Real.log (HeckeWeil.Money.NormLemma.qp 3 4) = Real.log
       (HeckeWeil.Money.NormLemma.qp 3 0) + -Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) (qq489 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1)
       (qq490 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq491 : Real.log 1 = 0) (qq492 : Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
       (qq493 : HeckeWeil.Money.scale 1
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
       (qq494 : qq254 = HeckeWeil.Money.scale 40 qq7) (qq495 : qq478 = -qq496) (qq497 : qq496 = HeckeWeil.Money.scale 15 qq7) (qq498 : qq8 = HeckeWeil.Money.scale 31 qq7) => have qq519 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq514 qq518
       (HeckeWeil.Money.flipEq _ _ qq498) :); have qq529 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq525 (HeckeWeil.Money.payLeft _ _ _ qq510 _ qq528) (HeckeWeil.Money.flipEq _ _ qq497) :); have qq537 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (HeckeWeil.Money.payLeft _ _ _ qq510 _ qq532) qq536 (HeckeWeil.Money.weakenEq _ _ qq495) :); have qq553 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq544 qq552 (HeckeWeil.Money.weakenEq _ _ qq494) :);
       have qq564 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq559 qq563 (@HeckeWeil.Money.flipEq _ _ qq493) :); have qq565 := (HeckeWeil.Money.stepLL _ _ _ qq537 (HeckeWeil.Money.stepLL _ _ _ qq553 qq564) :);
       have qq566 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq519 qq529) qq565 :); have qq570 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq548 _ qq562)
       (HeckeWeil.Money.payRight _ _ _ qq557 _ qq569) (@HeckeWeil.Money.flipEq _ _ qq492) :); have qq574 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 10240000 _) qq573 (HeckeWeil.Money.flipEq _ _ qq491) :);
       have qq584 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq582 qq583 (@HeckeWeil.Money.flipEq _ _ qq488) :); have qq585 := (HeckeWeil.Money.stepLL _ _ _ qq570 (HeckeWeil.Money.stepLL _ _ _ qq574 qq584) :);
       have qq602 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq590 (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq597 qq601) (@HeckeWeil.Money.weakenEq _ _ qq487) :); have qq611 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq607 qq610) (@HeckeWeil.Money.payRight 10240000 qq596 _ qq606 _ (@HeckeWeil.Money.payRight 10240000 _ _ qq508 _ (@HeckeWeil.Money.payRight 10240000 _ _ qq595 _ qq577)))
       (@HeckeWeil.Money.flipEq _ _ qq486) :); have qq623 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq615 qq622 (HeckeWeil.Money.weakenEq _ _ qq481) :); have qq624 := (HeckeWeil.Money.stepLL _ _ _ qq602
       (HeckeWeil.Money.stepLL _ _ _ qq611 qq623) :); have qq625 := (HeckeWeil.Money.stepLL _ _ _ qq566 (HeckeWeil.Money.stepLL _ _ _ qq585 qq624) :); have qq634 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq632 qq633
       (HeckeWeil.Money.flipEq _ _ qq480) :); have qq648 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq637 (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq642 qq647) (@HeckeWeil.Money.weakenEq qq476 _ qq477) :);
       have qq659 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq651 qq658 (@HeckeWeil.Money.weakenEq qq466 _ qq475) :); have qq673 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq667 qq672 qq490 :);
       have qq686 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq679 qq685 qq489 :); have qq687 := (HeckeWeil.Money.stepLT _ _ _ qq659 (HeckeWeil.Money.stepTT _ _ _ qq673 qq686) :); have qq688 := (HeckeWeil.Money.stepLT _ _ _
       (HeckeWeil.Money.stepLL _ _ _ qq634 qq648) qq687 :); have qq699 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq692 qq698 qq484 :); have qq705 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (HeckeWeil.Money.payRight _ _ _ qq697 _ qq701) qq704 qq483 :); have qq708 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq707 (@HeckeWeil.Money.payRight 10240000 _ _ qq706 qq254 (@HeckeWeil.Money.payRight 10240000 qq703 _ _ qq254
       (@HeckeWeil.Money.payLeft 10240000 qq547 qq509 _ qq254 qq539))) qq482 :); have qq709 := (HeckeWeil.Money.stepLL _ _ _ qq699 (HeckeWeil.Money.stepLL _ _ _ qq705 qq708) :); have qq729 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq726
       (HeckeWeil.Money.payLeft _ _ _ qq728 _ qq727) qq473 :); have qq738 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq733 qq737 qq485 :); have qq742 := (fun (qq499 : qq14 < qq467) => have qq725 := (HeckeWeil.Money.payLt _ _ _ _ _ _
       (HeckeWeil.Money.payLeft _ _ _ qq712 _ qq714) (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq721 qq724) qq499 :); have qq739 := (HeckeWeil.Money.stepTL _ _ _ qq725 (HeckeWeil.Money.stepLL _ _ _ qq729 qq738) :);
       have qq740 := (HeckeWeil.Money.stepTT _ _ _ qq688 (HeckeWeil.Money.stepLT _ _ _ qq709 qq739) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq625 qq740) :) :); (HeckeWeil.Money.refuteLt _ _ qq742 :)
     have qq744 := HeckeWeil.Money.NormLemma.rr (Nat.cast (ParamV.steps u))
     have qq745 := HeckeWeil.Money.Translate.n_le _ _ 1 _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq744
     have qq746 := HeckeWeil.Money.Translate.yes _ _ qq745 (And.left (ParamV.steps_bounds u))
     have qq747 := HeckeWeil.Money.stepTL _ _ _ HeckeWeil.Money.DB.onePos qq746
     have qq748 := HeckeWeil.Money.flipEq _ _ (DimensionsV.digits dim)
     have qq752 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Nat.cast (ParamV.steps u))) _ (HeckeWeil.Money.payLeaf 0 1 (Nat.cast k))
     have qq753 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq2) _ qq752
     have qq754 := HeckeWeil.Money.payLeaf 1 1 (Nat.cast (ParamV.steps u))
     have qq755 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Nat.cast k)) _ qq754
     have qq756 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq2) _ qq755
     have qq761 := fun (qq749 : Eq (α := ℝ) (Nat.cast k) (Nat.cast (ParamV.steps u))) (qq750 : Nat.cast (ParamV.steps u) ≤ qq2) => have qq757 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq753 qq756 (HeckeWeil.Money.weakenEq _ _ qq749) :);
       have qq760 := (fun (qq751 : qq2 < Nat.cast k) => have qq758 := (HeckeWeil.Money.stepTL _ _ _ (@HeckeWeil.Money.payLt 0 _ _ _ qq2 _ (@HeckeWeil.Money.payLeft 1 _ _ _ qq2 (@HeckeWeil.Money.payLeaf 0 1 qq2))
       (@HeckeWeil.Money.payRight 1 _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ _ _ _ (HeckeWeil.Money.payLeaf 0 1 (Nat.cast k)))) qq751) (@HeckeWeil.Money.payLe 1 _ _ _ _ qq2 (@HeckeWeil.Money.payRight 1 _ _ _ _
       (@HeckeWeil.Money.payRight 1 _ _ _ _ qq754)) (@HeckeWeil.Money.payLeft 1 _ _ _ qq2 (@HeckeWeil.Money.payLeaf 0 1 qq2)) qq750) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq757 qq758) :) :);
       (HeckeWeil.Money.refuteLt _ _ qq760 :)
     have qq762 := HeckeWeil.Money.Translate.n_le _ _ _ _ qq744 (HeckeWeil.Money.NormLemma.rr qq2)
     have qq763 := HeckeWeil.Money.Translate.yes _ _ qq762 (And.right (ParamV.steps_bounds u))
     have qq764 := HeckeWeil.Money.protectCut _ qq761 (DimensionsV.digits dim) qq763
     have qq765 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right (Nat.cast k)) _ _ _ (HeckeWeil.Money.Bridge.right qq2) (HeckeWeil.Money.stepTL _ _ _ qq747 qq748) qq764
     have qq766 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.oddSame qq2 7) qq103
     have qq767 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame qq152) qq766
     have qq768 := HeckeWeil.Money.DB.mulPP _ _ (HeckeWeil.Money.stepTL _ _ _ qq747 qq748) qq457
     have qq769 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 5 0 qq154) (HeckeWeil.Money.DB.mulPP _ _ qq767 qq768)
     have qq770 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ qq767 qq768)
     have qq771 := HeckeWeil.Money.protectCut _ qq743 qq765 (HeckeWeil.Money.DB.mulLogP _ _ qq769) qq770 (HeckeWeil.Money.DB.mulLogP _ _ qq105) (HeckeWeil.Money.DB.mulLogP _ _ qq768) qq459 (@HeckeWeil.Money.DB.logPosLe _ qq2
       (@Real.exp_pos _) qq102) qq461 qq462 (HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl) (HeckeWeil.Money.LogConst.splitLog 5 2 1 1 rfl)
       (HeckeWeil.Money.LogConst.ratLog 3 4) HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower Real.log_one (@Real.log_exp _) qq463 (HeckeWeil.Money.DB.powLog qq2 40) (Real.log_inv qq152) (HeckeWeil.Money.DB.powLog qq2 15)
       (HeckeWeil.Money.DB.powLog qq2 31)
     let qq775 := qq147 + qq19
     have qq776 := HeckeWeil.Money.payScale 10000 4096 qq775 (qq147 + (qq18 + (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))))) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) (@HeckeWeil.Money.payRight 40960000 qq19 _ qq147 _
       (@HeckeWeil.Money.payRight 40960000 _ _ qq18 _ (@HeckeWeil.Money.payRight 40960000 _ _ _ _ qq70)))
     have qq777 := HeckeWeil.Money.payLeaf 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999340779400000 95110000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq778 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq777
     have qq779 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2839347199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999543037423388 1) _ qq778
     have qq780 := HeckeWeil.Money.payLeft _ _ _ qq19 _ (HeckeWeil.Money.payLeft _ _ _ qq21 _ qq779)
     have qq781 := HeckeWeil.Money.payScale 10000 9511 qq775 qq22 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq780
     have qq782 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq776 qq781 qq462
     have qq785 := fun (qq1 : ¬qq6 ≤ 0.8 * targetV u) => have qq239 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ qq238 qq1) :); have qq772 := (HeckeWeil.Money.protectCut _ qq207 (HeckeWeil.Money.NormLemma.rr qq156)
       (HeckeWeil.Money.NormLemma.rr qq159) qq239 (HeckeWeil.Money.protectCut _ qq247 qq464 qq105) (HeckeWeil.Money.protectCut _ qq472 qq771 qq105) :); have qq773 := (HeckeWeil.Money.Bridge.cmpLe _ _ _
       (HeckeWeil.Money.Bridge.right qq13) _ qq166 _ qq150 qq105 qq772 :); have qq774 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq140 _ qq141) qq149 qq773 :); have qq783 := (HeckeWeil.Money.stepTL _ _ _
       (HeckeWeil.Money.stepTL _ _ _ qq134 qq139) (HeckeWeil.Money.stepLL _ _ _ qq774 qq782) :); have qq784 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq55 qq76) (HeckeWeil.Money.stepTT _ _ _ qq122 qq783) :);
       (HeckeWeil.Money.crash _ qq784 :)
     exact Classical.byContradiction qq785)
  linarith only [gap, sw]

end CodeV

variable [EdgeCollisionV] {s : Site w B} {T : TensorModel s}
  {bill : ℚ → (B → ℝ) → ℝ} {q : V → Fin u.d → u.Γ}

theorem detectionV (approx : T.Approx bill) (ready : ReadyV s q bill)
    (p : PacketV u) {e} (he : IsEdgeV e) :
    1 / ((u.Y : ℝ) ^ 20 * u.P) ≤ T.digitV q p e := by
  obtain ⟨n,k,dim,⟨c⟩⟩ := exists_dimensions_codeV u
  obtain ⟨b⟩ := BatchV.exists_batch u n k
  have g := c.gain_bound T approx ready b dim he
  have low : (u.Y : ℝ) ^ 30 ≤
      (multiplierV u * normerV u * (n * k)) * T.digitV q p e := by
    rw [mul_assoc, ← c.identity T q e b p]
    exact g
  rw [dim.blocks, dim.digits] at low
  exact le_of_mul_le_mul_left ((le_trans (by (set_option backward.isDefEq.respectTransparency false in
                                              let qq2 : ℝ := Nat.cast u.Y
                                              let qq3 : ℝ := Nat.cast (ParamV.steps u)
                                              let qq4 := multiplierV u * normerV u * (qq2 ^ 40 * qq3) * (1 / (qq2 ^ 20 * ParamV.P u))
                                              let qq5 := HeckeWeil.Money.scale 20480000 (Real.log (ParamV.P u))
                                              let qq6 := HeckeWeil.Money.scale 19165593599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999346242268956 1 + qq5
                                              let qq7 := qq6 + (HeckeWeil.Money.scale 276480000
                                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 27647999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999056898830000
                                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                              let qq8 := Real.log (qq2 ^ 30)
                                              let qq9 := HeckeWeil.Money.scale 20480000 (Real.log 1) + HeckeWeil.Money.scale 20480000 qq8
                                              let qq10 := Real.log qq2
                                              let qq11 := qq2 ^ 20
                                              let qq12 := HeckeWeil.Money.scale 20480000 (Real.log qq11)
                                              have qq13 := HeckeWeil.Money.payLeft _ _ _ qq12 _ (HeckeWeil.Money.payLeaf 491520000 614400000 qq10)
                                              have qq14 := HeckeWeil.Money.payRight _ _ _ qq7 _ (HeckeWeil.Money.payRight _ _ _ qq9 _ qq13)
                                              let qq15 := qq11 * ParamV.P u
                                              let qq16 := qq15⁻¹
                                              let qq17 := Real.log qq16
                                              let qq18 := HeckeWeil.Money.scale 20480000 qq17
                                              let qq19 := HeckeWeil.Money.scale 20480000 (Real.log qq15) + qq18
                                              let qq20 := qq2 ^ 40
                                              let qq21 := Real.log qq20
                                              let qq22 := √(ParamV.g u)
                                              let qq23 := Real.log qq22
                                              let qq24 := qq19 + (HeckeWeil.Money.scale 20480000 qq21 + HeckeWeil.Money.scale 20480000 qq23)
                                              let qq25 := qq22⁻¹
                                              let qq26 := Real.log qq25
                                              let qq27 := HeckeWeil.Money.scale 10240000 (Real.log (ParamV.g u)) + HeckeWeil.Money.scale 20480000 qq26
                                              let qq28 := qq2 ^ 4
                                              let qq29 := qq28⁻¹
                                              let qq30 := HeckeWeil.Money.scale 20480000 (Real.log qq28) + HeckeWeil.Money.scale 20480000 (Real.log qq29)
                                              let qq31 := qq27 + qq30
                                              let qq32 := qq24 + qq31
                                              let qq33 := Real.log (Nat.cast (Param.r u.base))
                                              let qq34 := Real.log qq33
                                              let qq35 := HeckeWeil.Money.scale 20480000 qq34
                                              let qq36 := √qq33
                                              let qq37 := Real.log qq36
                                              let qq38 := HeckeWeil.Money.scale 20480000 qq37
                                              let qq39 := qq36⁻¹
                                              let qq40 := Real.log qq39
                                              let qq41 := qq33 * ParamV.P u
                                              let qq42 := HeckeWeil.Money.scale 20480000 (Real.log qq41)
                                              let qq43 := HeckeWeil.Money.scale 20480000 qq40 + qq42
                                              let qq44 := qq39 * qq41
                                              let qq45 := HeckeWeil.Money.scale 20480000 (Real.log qq44)
                                              let qq46 := qq29 * qq44
                                              let qq47 := Real.log qq46
                                              let qq48 := qq25 * qq46
                                              let qq49 := qq20 * qq48
                                              let qq50 := HeckeWeil.Money.scale 20480000 (Real.log qq48) + HeckeWeil.Money.scale 20480000 (Real.log qq49)
                                              let qq51 := qq45 + HeckeWeil.Money.scale 20480000 qq47 + qq50
                                              let qq52 := qq35 + qq38 + qq43 + qq51
                                              let qq53 := qq3 * qq49
                                              let qq54 := HeckeWeil.Money.scale 20480000 (Real.log qq53)
                                              let qq55 := qq54 + HeckeWeil.Money.scale 20480000 (Real.log qq3)
                                              let qq56 := qq16 * qq53
                                              let qq57 := HeckeWeil.Money.scale 20480000 (Real.log qq56)
                                              let qq58 := HeckeWeil.Money.NormLemma.qp 99 0 * qq56
                                              let qq59 := Real.log qq58
                                              let qq60 := qq55 + (qq57 + HeckeWeil.Money.scale 20480000 qq59)
                                              let qq61 := Real.log (qq3 * qq33)
                                              let qq62 := HeckeWeil.Money.scale 10240000 qq61
                                              let qq63 := qq62 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))
                                              let qq64 := qq60 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + HeckeWeil.Money.scale 276480000 (Real.log (Real.exp
                                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + qq63)
                                              let qq65 := qq52 + qq64
                                              have qq66 := HeckeWeil.Money.payLeft _ _ _ qq65 _ (HeckeWeil.Money.payLeft _ _ _ qq32 _ qq14)
                                              let qq67 := HeckeWeil.Money.scale 491520000 qq10 + qq12
                                              let qq68 := qq9 + (HeckeWeil.Money.scale 1105920000 qq10 + qq12)
                                              let qq69 := qq7 + qq68 + qq32 + qq65
                                              have qq70 := HeckeWeil.Money.payScale 20480000 30 (qq7 + (qq9 + qq67) + qq32 + qq65) qq69 qq10 qq66
                                              have qq71 := HeckeWeil.Money.payRight _ _ _ qq7 _ (@HeckeWeil.Money.payLeft 20480000 qq9 _ qq67 qq8 (@HeckeWeil.Money.payRight 20480000 _ _ _ qq8
                                                (@HeckeWeil.Money.payLeaf 20480000 20480000 qq8)))
                                              have qq72 := HeckeWeil.Money.payLeft _ _ _ qq65 _ (HeckeWeil.Money.payLeft _ _ _ qq32 _ qq71)
                                              have qq73 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog qq2 30)
                                              have qq74 := HeckeWeil.Money.payLeft _ _ _ qq12 _ (HeckeWeil.Money.payLeaf 81920000 409600000 qq10)
                                              let qq75 := HeckeWeil.Money.scale 20480000 (Real.log 1) + HeckeWeil.Money.scale 40960000 qq8
                                              have qq76 := HeckeWeil.Money.payRight _ _ _ qq7 _ (HeckeWeil.Money.payRight _ _ _ qq75 _ qq74)
                                              have qq77 := HeckeWeil.Money.payLeft _ _ _ qq65 _ (HeckeWeil.Money.payLeft _ _ _ qq32 _ qq76)
                                              have qq78 := HeckeWeil.Money.payScale 20480000 20 (qq7 + (qq75 + (HeckeWeil.Money.scale 81920000 qq10 + qq12)) + qq32 + qq65) (qq7 + (qq75 + qq67) + qq32 + qq65) qq10 qq77
                                              have qq79 := HeckeWeil.Money.payLeaf 20480000 20480000 (Real.log qq11)
                                              have qq80 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 qq10) _ qq79
                                              have qq81 := HeckeWeil.Money.payRight _ _ _ qq7 _ (HeckeWeil.Money.payRight _ _ _ qq75 _ qq80)
                                              have qq82 := HeckeWeil.Money.payLeft _ _ _ qq65 _ (HeckeWeil.Money.payLeft _ _ _ qq32 _ qq81)
                                              have qq83 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog qq2 20)
                                              have qq84 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ qq70 qq72 qq73) (HeckeWeil.Money.payLe _ _ _ _ _ _ qq78 qq82 qq83)
                                              have qq85 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log qq15)) _ (HeckeWeil.Money.payLeaf 0 20480000 qq17)
                                              have qq86 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 qq21 + HeckeWeil.Money.scale 20480000 qq23) _ qq85
                                              let qq87 := HeckeWeil.Money.scale 40960000 (Real.log qq11)
                                              let qq88 := qq7 + (qq75 + (HeckeWeil.Money.scale 81920000 qq10 + qq87))
                                              have qq89 := HeckeWeil.Money.payRight _ _ _ qq88 _ (HeckeWeil.Money.payLeft _ _ _ qq31 _ qq86)
                                              have qq90 := HeckeWeil.Money.payLeaf 0 20480000 (Real.log qq15)
                                              have qq91 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq17) _ qq90
                                              have qq92 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 qq21 + HeckeWeil.Money.scale 20480000 qq23) _ qq91
                                              have qq93 := HeckeWeil.Money.payRight _ _ _ qq88 _ (HeckeWeil.Money.payLeft _ _ _ qq31 _ qq92)
                                              have qq94 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq65 _ qq93)
                                              have qq95 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq65 _ qq89) qq94 (@HeckeWeil.Money.weakenEq qq17 _ (@Real.log_inv qq15))
                                              let qq96 := HeckeWeil.Money.scale 0 (Real.log qq15)
                                              let qq97 := qq96 + HeckeWeil.Money.scale 0 qq17
                                              have qq98 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 qq23) _ (HeckeWeil.Money.payLeaf 0 20480000 qq21)
                                              have qq99 := HeckeWeil.Money.payLeft _ _ _ qq31 _ (HeckeWeil.Money.payRight _ _ _ qq97 _ qq98)
                                              have qq100 := HeckeWeil.Money.payLeft _ _ _ qq65 _ (HeckeWeil.Money.payRight _ _ _ qq88 _ qq99)
                                              have qq101 := HeckeWeil.Money.payRight _ _ _ qq7 _ (@HeckeWeil.Money.payRight 819200000 _ _ qq75 qq10 (@HeckeWeil.Money.payLeft 819200000 _ _ qq87 qq10
                                                (@HeckeWeil.Money.payLeaf 81920000 819200000 qq10)))
                                              let qq102 := qq97 + (HeckeWeil.Money.scale 0 qq21 + HeckeWeil.Money.scale 20480000 qq23)
                                              let qq103 := qq102 + qq31
                                              have qq104 := HeckeWeil.Money.payLeft _ _ _ qq65 _ (HeckeWeil.Money.payLeft _ _ _ qq103 _ qq101)
                                              let qq105 := qq7 + (qq75 + (HeckeWeil.Money.scale 901120000 qq10 + qq87))
                                              have qq106 := HeckeWeil.Money.payScale 20480000 40 (qq88 + qq103 + qq65) (qq105 + qq103 + qq65) qq10 qq104
                                              have qq107 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.powLog qq2 40)
                                              have qq108 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq100 qq106 qq107
                                              have qq109 := HeckeWeil.Money.stepLL _ _ _ qq84 (HeckeWeil.Money.stepLL _ _ _ qq95 qq108)
                                              have qq110 := HeckeWeil.Money.payRight _ _ _ qq102 _ (@HeckeWeil.Money.payLeft 20480000 _ qq27 qq30 qq26 (@HeckeWeil.Money.payRight 20480000 _ _ _ qq26
                                                (@HeckeWeil.Money.payLeaf 0 20480000 qq26)))
                                              have qq111 := HeckeWeil.Money.payLeft _ _ _ qq65 _ (HeckeWeil.Money.payRight _ _ _ qq105 _ qq110)
                                              let qq112 := HeckeWeil.Money.scale 10240000 (Real.log (ParamV.g u)) + HeckeWeil.Money.scale 0 qq26
                                              let qq113 := qq112 + qq30
                                              have qq114 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq21) _ (HeckeWeil.Money.payLeaf 0 20480000 qq23)
                                              have qq115 := HeckeWeil.Money.payLeft _ _ _ qq113 _ (HeckeWeil.Money.payRight _ _ _ qq97 _ qq114)
                                              have qq116 := HeckeWeil.Money.payLeft _ _ _ qq65 _ (HeckeWeil.Money.payRight _ _ _ qq105 _ qq115)
                                              have qq117 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq111 (HeckeWeil.Money.payNeg _ _ _ _ qq116) (HeckeWeil.Money.weakenEq _ _ (Real.log_inv qq22))
                                              have qq118 := HeckeWeil.Money.payRight _ _ _ qq7 _ (@HeckeWeil.Money.payRight 81920000 _ _ qq75 qq10 (@HeckeWeil.Money.payLeft 81920000 _ _ qq87 qq10
                                                (@HeckeWeil.Money.payLeaf 819200000 81920000 qq10)))
                                              let qq119 := HeckeWeil.Money.scale 0 qq21 + HeckeWeil.Money.scale 0 qq23
                                              let qq120 := qq97 + qq119
                                              let qq121 := qq120 + qq113
                                              have qq122 := HeckeWeil.Money.payLeft _ _ _ qq65 _ (HeckeWeil.Money.payLeft _ _ _ qq121 _ qq118)
                                              let qq123 := HeckeWeil.Money.scale 819200000 qq10 + qq87
                                              let qq124 := qq75 + qq123
                                              let qq125 := qq7 + qq124
                                              have qq126 := HeckeWeil.Money.payScale 20480000 4 (qq125 + qq121 + qq65) (qq105 + qq121 + qq65) qq10 qq122
                                              have qq127 := HeckeWeil.Money.payRight _ _ _ qq120 _ (@HeckeWeil.Money.payRight 20480000 qq30 _ qq112 _ (@HeckeWeil.Money.payLeft 20480000 _ _ _ _
                                                (@HeckeWeil.Money.payLeaf 20480000 20480000 _)))
                                              have qq128 := HeckeWeil.Money.payLeft _ _ _ qq65 _ (HeckeWeil.Money.payRight _ _ _ qq125 _ qq127)
                                              have qq129 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog qq2 4)
                                              have qq130 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq126 qq128 qq129
                                              have qq131 := HeckeWeil.Money.payLeaf 0 20480000 (Real.log qq29)
                                              have qq132 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log qq28)) _ qq131
                                              have qq133 := HeckeWeil.Money.payRight _ _ _ qq120 _ (HeckeWeil.Money.payRight _ _ _ qq112 _ qq132)
                                              have qq134 := HeckeWeil.Money.payLeft _ _ _ qq65 _ (HeckeWeil.Money.payRight _ _ _ qq125 _ qq133)
                                              have qq135 := HeckeWeil.Money.payLeaf 20480000 20480000 (Real.log qq28)
                                              have qq136 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log qq29)) _ qq135
                                              have qq137 := HeckeWeil.Money.payRight _ _ _ qq120 _ (HeckeWeil.Money.payRight _ _ _ qq112 _ qq136)
                                              have qq138 := HeckeWeil.Money.payLeft _ _ _ qq65 _ (HeckeWeil.Money.payRight _ _ _ qq125 _ qq137)
                                              have qq139 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq134 (HeckeWeil.Money.payNeg _ _ _ _ qq138) (HeckeWeil.Money.weakenEq _ _ (Real.log_inv qq28))
                                              have qq140 := HeckeWeil.Money.payRight _ _ _ (qq35 + qq38) _ (@HeckeWeil.Money.payLeft 20480000 _ _ qq42 qq40 (@HeckeWeil.Money.payLeaf 0 20480000 qq40))
                                              have qq141 := HeckeWeil.Money.payLeft _ _ _ qq64 _ (HeckeWeil.Money.payLeft _ _ _ qq51 _ qq140)
                                              let qq142 := HeckeWeil.Money.scale 20480000 (Real.log qq28) + HeckeWeil.Money.scale 0 (Real.log qq29)
                                              let qq143 := qq112 + qq142
                                              let qq144 := qq120 + qq143
                                              let qq145 := qq125 + qq144
                                              have qq146 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq40 + qq42) _ (@HeckeWeil.Money.payRight 20480000 _ qq38 qq35 qq37 (@HeckeWeil.Money.payLeaf 0 20480000 qq37))
                                              have qq147 := HeckeWeil.Money.payLeft _ _ _ qq64 _ (HeckeWeil.Money.payLeft _ _ _ qq51 _ qq146)
                                              have qq148 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq145 _ qq147)
                                              have qq149 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq145 _ qq141) qq148 (@HeckeWeil.Money.weakenEq qq40 _ (@Real.log_inv qq36))
                                              have qq150 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq117 qq130) (HeckeWeil.Money.stepLL _ _ _ qq139 qq149)
                                              have qq151 := HeckeWeil.Money.payLeaf 19162828799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999346242268956 2764800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
                                              have qq152 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 276480000
                                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 27647999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999056898830000
                                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ qq5 _ qq151)
                                              have qq153 := HeckeWeil.Money.payLeft _ _ _ qq144 _ (HeckeWeil.Money.payLeft _ _ _ qq124 _ qq152)
                                              let qq154 := HeckeWeil.Money.scale 0 qq37
                                              let qq155 := qq35 + qq154 + (HeckeWeil.Money.scale 0 qq40 + qq42)
                                              let qq156 := qq155 + qq51
                                              let qq157 := qq156 + qq64
                                              let qq158 := HeckeWeil.Money.scale 19162828799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999346242268956 1 + qq5
                                              let qq159 := qq158 + (HeckeWeil.Money.scale 276480000
                                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 27647999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999056898830000
                                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                              let qq160 := qq159 + qq124 + qq144
                                              let qq161 := qq160 + qq157
                                              have qq162 := HeckeWeil.Money.payScale 276480000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 qq161 (qq145 + qq157) 1
                                                (HeckeWeil.Money.payLeft _ _ _ qq157 _ qq153)
                                              have qq163 := HeckeWeil.Money.payLeaf 276480000 276480000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                              have qq164 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 27647999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999056898830000 (Real.log
                                                (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq163
                                              have qq165 := HeckeWeil.Money.payLeft _ _ _ qq124 _ (HeckeWeil.Money.payRight _ _ _ qq158 _ qq164)
                                              have qq166 := HeckeWeil.Money.payLeft _ _ _ qq157 _ (HeckeWeil.Money.payLeft _ _ _ qq144 _ qq165)
                                              have qq167 := HeckeWeil.Money.payScale 276480000 1 qq161 (qq158 + (HeckeWeil.Money.scale 552960000
                                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 27647999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999056898830000
                                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq124 + qq144 + qq157)
                                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) qq166
                                              have qq168 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq162 qq167 (@HeckeWeil.Money.flipEq _ _
                                                (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
                                              have qq169 := HeckeWeil.Money.payLeaf 276480000 276480000 (Real.log (Real.exp
                                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                              have qq170 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ qq169
                                              have qq171 := HeckeWeil.Money.payRight _ _ _ qq60 _ (HeckeWeil.Money.payLeft _ _ _ qq63 _ qq170)
                                              have qq172 := HeckeWeil.Money.payRight _ _ _ qq160 _ (HeckeWeil.Money.payRight _ _ _ qq156 _ qq171)
                                              have qq173 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq166 qq172 (@HeckeWeil.Money.flipEq _ _ (@Real.log_exp _))
                                              have qq174 := HeckeWeil.Money.payRight _ _ _ qq159 _ (@HeckeWeil.Money.payLeft 20480000 _ qq75 qq123 _ (@HeckeWeil.Money.payLeft 20480000 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 20480000 _)))
                                              have qq175 := HeckeWeil.Money.payLeft _ _ _ (qq156 + (qq60 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + HeckeWeil.Money.scale 552960000 (Real.log (Real.exp
                                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + qq63))) _
                                                (HeckeWeil.Money.payLeft _ _ _ qq144 _ qq174)
                                              have qq176 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq175 (@HeckeWeil.Money.payZero 20480000 _) (HeckeWeil.Money.weakenEq _ _ Real.log_one)
                                              have qq177 := HeckeWeil.Money.payLeaf 0 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
                                              have qq178 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 552960000 (Real.log (Real.exp
                                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq177
                                              have qq179 := HeckeWeil.Money.payRight _ _ _ qq60 _ (HeckeWeil.Money.payLeft _ _ _ qq63 _ qq178)
                                              let qq180 := HeckeWeil.Money.scale 0 (Real.log 1) + HeckeWeil.Money.scale 40960000 qq8 + qq123
                                              let qq181 := qq159 + qq180 + qq144
                                              have qq182 := HeckeWeil.Money.payRight _ _ _ qq181 _ (HeckeWeil.Money.payRight _ _ _ qq156 _ qq179)
                                              have qq183 := HeckeWeil.Money.payLeaf 20480000 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                              have qq184 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq183
                                              have qq185 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + HeckeWeil.Money.scale 552960000 (Real.log (Real.exp
                                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ (HeckeWeil.Money.payRight _ _ _ qq62 _ qq184)
                                              have qq186 := HeckeWeil.Money.payRight _ _ _ qq156 _ (HeckeWeil.Money.payRight _ _ _ qq60 _ qq185)
                                              let qq187 := qq62 + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))
                                              let qq188 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + HeckeWeil.Money.scale 552960000 (Real.log (Real.exp
                                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + qq187
                                              let qq189 := qq156 + (qq60 + qq188)
                                              let qq190 := qq181 + qq189
                                              have qq191 := HeckeWeil.Money.payScale 20480000 1 (qq181 + (qq156 + (qq60 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + HeckeWeil.Money.scale 552960000 (Real.log
                                                (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + qq63)))) qq190 (Real.log
                                                (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ qq181 _ qq186)
                                              have qq192 := HeckeWeil.Money.payLeaf 20480000 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                                              have qq193 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ qq192
                                              have qq194 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + HeckeWeil.Money.scale 552960000 (Real.log (Real.exp
                                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ (HeckeWeil.Money.payRight _ _ _ qq62 _ qq193)
                                              have qq195 := HeckeWeil.Money.payRight _ _ _ qq156 _ (HeckeWeil.Money.payRight _ _ _ qq60 _ qq194)
                                              have qq196 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq191 (HeckeWeil.Money.payRight _ _ _ qq181 _ qq195)
                                              have qq197 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq182 qq196 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl))
                                              have qq198 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq168 qq173) (HeckeWeil.Money.stepLL _ _ _ qq176 qq197)
                                              have qq199 := HeckeWeil.Money.payLeaf 27647999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999056898830000 40960000 (Real.log
                                                (HeckeWeil.Money.NormLemma.qp 1 0))
                                              have qq200 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 276480000
                                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq199
                                              have qq201 := HeckeWeil.Money.payLeft _ _ _ qq180 _ (HeckeWeil.Money.payRight _ _ _ qq158 _ qq200)
                                              have qq202 := HeckeWeil.Money.payLeft _ _ _ qq189 _ (HeckeWeil.Money.payLeft _ _ _ qq144 _ qq201)
                                              let qq203 := qq158 + (HeckeWeil.Money.scale 276480000
                                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 27647999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999056939790000
                                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                              have qq204 := HeckeWeil.Money.payScale 20480000 2 qq190 (qq203 + qq180 + qq144 + qq189) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq202
                                              have qq205 := HeckeWeil.Money.payRight _ _ _ qq203 _ (@HeckeWeil.Money.payLeft 20480000 _ qq75 qq123 _ (@HeckeWeil.Money.payLeft 20480000 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 20480000 _)))
                                              have qq206 := HeckeWeil.Money.payLeft _ _ _ qq189 _ (HeckeWeil.Money.payLeft _ _ _ qq144 _ qq205)
                                              have qq207 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq181 _ qq195) (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq204 qq206) (@HeckeWeil.Money.weakenEq _ _
                                                (@HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl))
                                              have qq208 := HeckeWeil.Money.payLeft _ _ _ qq188 _ (@HeckeWeil.Money.payRight 20480000 _ _ qq55 qq59 (@HeckeWeil.Money.payRight 20480000 _ _ qq57 qq59
                                                (@HeckeWeil.Money.payLeaf 0 20480000 qq59)))
                                              let qq209 := qq203 + qq124
                                              let qq210 := qq209 + qq144
                                              have qq211 := HeckeWeil.Money.payRight _ _ _ qq210 _ (HeckeWeil.Money.payRight _ _ _ qq156 _ qq208)
                                              let qq212 := qq57 + HeckeWeil.Money.scale 0 qq59
                                              let qq213 := qq55 + qq212
                                              have qq214 := HeckeWeil.Money.payRight _ _ _ qq213 _ (@HeckeWeil.Money.payLeft 20480000 _ _ qq187 _ qq178)
                                              have qq215 := HeckeWeil.Money.payRight _ _ _ qq210 _ (HeckeWeil.Money.payRight _ _ _ qq156 _ qq214)
                                              let qq216 := HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + HeckeWeil.Money.scale 552960000 (Real.log (Real.exp
                                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + qq187
                                              have qq217 := HeckeWeil.Money.payLeft _ _ _ qq216 _ (@HeckeWeil.Money.payRight 20480000 qq212 _ qq55 _ (@HeckeWeil.Money.payLeft 20480000 qq57 _ _ _
                                                (@HeckeWeil.Money.payLeaf 20480000 20480000 _)))
                                              have qq218 := HeckeWeil.Money.payRight _ _ _ qq210 _ (HeckeWeil.Money.payRight _ _ _ qq156 _ qq217)
                                              have qq219 := HeckeWeil.Money.Translate.rdiv (ParamV.P u * ParamV.L u) (√(ParamV.h u))
                                              have qq220 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr (ParamV.P u)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ qq33 qq33 _ _
                                                (@HeckeWeil.Money.NormLemma.rr qq33) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.ticomm qq33 _))
                                              have qq221 := HeckeWeil.Money.NormLemma.tr _ _ _ qq220 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm _ _) (@HeckeWeil.Money.NormLemma.tiass _ qq33 _))
                                              have qq222 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq221 (HeckeWeil.Money.NormLemma.rr qq39)
                                              have qq223 := HeckeWeil.Money.NormLemma.tr _ _ _ qq222 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass _ qq41 qq39) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ qq44
                                                (@HeckeWeil.Money.NormLemma.rr _) (@HeckeWeil.Money.NormLemma.ticomm qq41 qq39)))
                                              have qq224 := HeckeWeil.Money.NormLemma.tr _ (ParamV.P u * (qq33 * 100) * qq39) _ qq219 qq223
                                              have qq225 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq2) (HeckeWeil.Money.NormLemma.qp_nat 3)
                                              have qq226 := HeckeWeil.Money.NormLemma.tr _ _ _ qq225 (HeckeWeil.Money.NormLemma.rpnat qq2 3)
                                              have qq227 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN qq2 4) qq226
                                              have qq228 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq227)
                                              have qq229 := HeckeWeil.Money.NormLemma.tr _ _ _ qq228 (HeckeWeil.Money.NormLemma.ti1' qq29)
                                              have qq230 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 1 (qq2 ^ 4 :)) qq229
                                              have qq231 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq230 (HeckeWeil.Money.NormLemma.rr qq25)
                                              have qq232 := HeckeWeil.Money.NormLemma.tr _ _ _ qq231 (HeckeWeil.Money.NormLemma.ticomm qq29 qq25)
                                              have qq233 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq224 qq232
                                              have qq234 := HeckeWeil.Money.NormLemma.tiass (HeckeWeil.Money.NormLemma.qp 99 0) qq44 (qq25 * qq29)
                                              have qq235 := HeckeWeil.Money.NormLemma.rr (HeckeWeil.Money.NormLemma.qp 99 0)
                                              have qq236 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq235 (@HeckeWeil.Money.NormLemma.tr _ _ qq48 (@HeckeWeil.Money.NormLemma.ticomm qq44 _)
                                                (@HeckeWeil.Money.NormLemma.tiass qq25 qq29 qq44))
                                              have qq237 := HeckeWeil.Money.NormLemma.tr _ _ _ qq233 (HeckeWeil.Money.NormLemma.tr _ _ _ qq234 qq236)
                                              have qq238 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq2) (HeckeWeil.Money.NormLemma.qp_nat 39)
                                              have qq239 := HeckeWeil.Money.NormLemma.tr _ _ _ qq238 (HeckeWeil.Money.NormLemma.rpnat qq2 39)
                                              have qq240 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN qq2 40) qq239
                                              have qq241 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq240 (HeckeWeil.Money.NormLemma.rr qq3)
                                              have qq242 := HeckeWeil.Money.NormLemma.tr _ _ _ qq241 (HeckeWeil.Money.NormLemma.ticomm qq20 qq3)
                                              have qq243 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq237 qq242
                                              have qq244 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass _ qq48 _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ qq53 qq235 (@HeckeWeil.Money.NormLemma.tr _ _ qq53
                                                (@HeckeWeil.Money.NormLemma.ticomm qq48 _) (@HeckeWeil.Money.NormLemma.tiass qq3 qq20 qq48)))
                                              have qq245 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq2) (HeckeWeil.Money.NormLemma.qp_nat 19)
                                              have qq246 := HeckeWeil.Money.NormLemma.tr _ _ _ qq245 (HeckeWeil.Money.NormLemma.rpnat qq2 19)
                                              have qq247 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN qq2 20) qq246
                                              have qq248 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq247 (HeckeWeil.Money.NormLemma.rr (ParamV.P u))
                                              have qq249 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq248)
                                              have qq250 := HeckeWeil.Money.NormLemma.tr _ _ _ qq249 (HeckeWeil.Money.NormLemma.ti1' qq16)
                                              have qq251 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rdiv _ _) qq250
                                              have qq252 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ qq243 qq244) qq251
                                              have qq253 := HeckeWeil.Money.NormLemma.tr _ _ _ qq252 (@HeckeWeil.Money.NormLemma.tr _ _ qq58 (@HeckeWeil.Money.NormLemma.tiass _ qq53 qq16) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ qq56 qq235
                                                (@HeckeWeil.Money.NormLemma.ticomm qq53 qq16)))
                                              have qq254 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq2) (HeckeWeil.Money.NormLemma.qp_nat 29)
                                              have qq255 := HeckeWeil.Money.NormLemma.tr _ _ _ qq254 (HeckeWeil.Money.NormLemma.rpnat qq2 29)
                                              have qq256 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN qq2 30) qq255
                                              have qq257 := HeckeWeil.Money.Translate.r_le qq4 _ _ _ qq253 qq256
                                              have qq262 := HeckeWeil.Money.payRight _ _ _ qq209 _ (@HeckeWeil.Money.payLeft 20480000 qq120 _ qq143 qq17 (@HeckeWeil.Money.payLeft 20480000 qq97 _ qq119 qq17
                                                (@HeckeWeil.Money.payRight 20480000 _ qq18 qq96 qq17 (HeckeWeil.Money.payLeaf 0 20480000 qq17))))
                                              have qq263 := HeckeWeil.Money.payLeft _ _ _ (qq156 + (qq213 + qq216)) _ qq262
                                              have qq264 := HeckeWeil.Money.payLeft _ _ _ qq216 _ (@HeckeWeil.Money.payLeft 20480000 qq55 _ qq212 _ (@HeckeWeil.Money.payLeft 20480000 qq54 _ _ _
                                                (@HeckeWeil.Money.payLeaf 20480000 20480000 _)))
                                              let qq265 := qq96 + qq18
                                              let qq266 := qq209 + (qq265 + qq119 + qq143)
                                              have qq267 := HeckeWeil.Money.payRight _ _ _ qq266 _ (HeckeWeil.Money.payRight _ _ _ qq156 _ qq264)
                                              have qq272 := fun (qq268 : 0 < qq58) => have qq271 := (fun (qq269 : qq56 ≤ 0) => have qq270 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 99 0 qq56) qq269 :);
                                                (HeckeWeil.Money.absurdLe _ _ qq270 qq268 :) :); (HeckeWeil.Money.refuteLe _ _ qq271 :)
                                              have qq275 := HeckeWeil.Money.payLeft _ _ _ qq216 _ (@HeckeWeil.Money.payLeft 20480000 qq55 _ qq212 _ (@HeckeWeil.Money.payRight 20480000 _ _ qq54 _
                                                (@HeckeWeil.Money.payLeaf 20480000 20480000 _)))
                                              have qq276 := HeckeWeil.Money.payRight _ _ _ qq266 _ (HeckeWeil.Money.payRight _ _ _ qq156 _ qq275)
                                              have qq277 := HeckeWeil.Money.payLeaf 20480000 20480000 (Real.log qq49)
                                              have qq278 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log qq48)) _ qq277
                                              have qq279 := HeckeWeil.Money.payRight _ _ _ (qq45 + HeckeWeil.Money.scale 20480000 qq47) _ qq278
                                              let qq280 := qq54 + HeckeWeil.Money.scale 40960000 (Real.log qq3) + qq212 + qq216
                                              have qq281 := HeckeWeil.Money.payLeft _ _ _ qq280 _ (HeckeWeil.Money.payRight _ _ _ qq155 _ qq279)
                                              have qq282 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq276 (HeckeWeil.Money.payRight _ _ _ qq266 _ qq281)
                                              have qq288 := fun (qq283 : 0 < qq56) (qq284 : 0 ≤ qq16) => have qq287 := (fun (qq285 : qq53 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ qq284 qq285) qq283 :);
                                                (HeckeWeil.Money.refuteLe _ _ qq287 :)
                                              have qq289 := HeckeWeil.Money.DB.evenNN (Nat.cast (Param.r u.base)) 50
                                              have qq290 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (α := ℝ) (β := ℝ) (Nat.cast (Param.r u.base)) (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100)
                                                (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.rr _) (@HeckeWeil.Money.NormLemma.qp_nat 99))
                                                (@HeckeWeil.Money.NormLemma.rpnat _ 99))
                                              have qq291 := HeckeWeil.Money.Translate.r_le _ _ _ _ qq290 (HeckeWeil.Money.NormLemma.rr (ParamV.P u))
                                              have qq292 := HeckeWeil.Money.Translate.yes _ _ qq291 (@And.left _ _ (@ParamV.P_bounds u))
                                              have qq293 := HeckeWeil.Money.DB.mulNN _ _ (HeckeWeil.Money.DB.evenNN qq2 10) (HeckeWeil.Money.stepLL _ _ _ qq289 qq292)
                                              have qq294 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame qq15) qq293
                                              have qq300 := HeckeWeil.Money.payRight _ _ _ qq209 _ (@HeckeWeil.Money.payLeft 20480000 _ _ qq143 qq21 (@HeckeWeil.Money.payRight 20480000 qq119 _ qq265 qq21
                                                (@HeckeWeil.Money.payLeft 20480000 _ _ _ qq21 (HeckeWeil.Money.payLeaf 0 20480000 qq21))))
                                              let qq301 := qq156 + qq280
                                              have qq302 := HeckeWeil.Money.payLeaf 20480000 20480000 (Real.log qq48)
                                              have qq303 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log qq49)) _ qq302
                                              have qq304 := HeckeWeil.Money.payRight _ _ _ (qq45 + HeckeWeil.Money.scale 20480000 qq47) _ qq303
                                              have qq305 := HeckeWeil.Money.payLeft _ _ _ qq280 _ (HeckeWeil.Money.payRight _ _ _ qq155 _ qq304)
                                              let qq306 := HeckeWeil.Money.scale 20480000 qq21 + HeckeWeil.Money.scale 0 qq23
                                              let qq307 := qq265 + qq306
                                              have qq308 := HeckeWeil.Money.payRight _ _ _ (qq209 + (qq307 + qq143)) _ qq305
                                              have qq309 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq301 _ qq300) qq308
                                              have qq315 := fun (qq310 : 0 < qq53) (qq311 : 0 ≤ qq3) => have qq314 := (fun (qq312 : qq49 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ qq311 qq312) qq310 :);
                                                (HeckeWeil.Money.refuteLe _ _ qq314 :)
                                              have qq316 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr qq3)
                                              have qq319 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10240000 (Real.log (ParamV.g u))) _ (HeckeWeil.Money.payLeaf 0 20480000 qq26)
                                              have qq320 := HeckeWeil.Money.payRight _ _ _ qq307 _ (HeckeWeil.Money.payLeft _ _ _ qq142 _ qq319)
                                              have qq321 := HeckeWeil.Money.payLeft _ _ _ qq301 _ (HeckeWeil.Money.payRight _ _ _ qq209 _ qq320)
                                              have qq322 := HeckeWeil.Money.payRight _ _ _ qq155 _ (@HeckeWeil.Money.payLeft 20480000 _ _ qq50 qq47 (@HeckeWeil.Money.payRight 20480000 _ _ qq45 qq47
                                                (@HeckeWeil.Money.payLeaf 20480000 20480000 qq47)))
                                              let qq323 := qq27 + qq142
                                              let qq324 := qq307 + qq323
                                              have qq325 := HeckeWeil.Money.payRight _ _ _ (qq209 + qq324) _ (HeckeWeil.Money.payLeft _ _ _ qq280 _ qq322)
                                              have qq331 := fun (qq326 : 0 < qq49) (qq327 : 0 ≤ qq20) => have qq330 := (fun (qq328 : qq48 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ qq327 qq328) qq326 :);
                                                (HeckeWeil.Money.refuteLe _ _ qq330 :)
                                              let qq335 := HeckeWeil.Money.scale 19162828799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999346242268956 1 + HeckeWeil.Money.scale 0 (Real.log
                                                (ParamV.P u)) + (HeckeWeil.Money.scale 276480000
                                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 27647999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999056939790000
                                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                              have qq336 := HeckeWeil.Money.payRight _ _ _ qq335 _ (@HeckeWeil.Money.payRight 20480000 _ qq123 qq75 _ (@HeckeWeil.Money.payRight 20480000 qq12 qq87 _ _ qq79))
                                              let qq337 := qq155 + (qq45 + HeckeWeil.Money.scale 40960000 qq47 + qq50) + qq280
                                              have qq338 := HeckeWeil.Money.payLeft _ _ _ qq337 _ (HeckeWeil.Money.payLeft _ _ _ qq324 _ qq336)
                                              have qq339 := HeckeWeil.Money.payLeaf 0 20480000 (Real.log (ParamV.P u))
                                              have qq340 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 19162828799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999346242268956 1) _ qq339
                                              have qq341 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 276480000
                                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 27647999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999056939790000
                                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq340
                                              have qq342 := HeckeWeil.Money.payLeft _ _ _ qq324 _ (HeckeWeil.Money.payLeft _ _ _ qq124 _ qq341)
                                              have qq343 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq338 (HeckeWeil.Money.payLeft _ _ _ qq337 _ qq342)
                                              let qq344 := qq75 + (HeckeWeil.Money.scale 819200000 qq10 + qq12)
                                              let qq345 := qq335 + qq344
                                              have qq346 := HeckeWeil.Money.payRight _ _ _ qq345 _ (@HeckeWeil.Money.payLeft 20480000 qq307 _ qq323 _ (@HeckeWeil.Money.payLeft 20480000 qq265 qq19 qq306 _
                                                (@HeckeWeil.Money.payLeft 20480000 qq96 _ qq18 _ qq90)))
                                              have qq351 := fun (qq347 : 0 < qq16) => have qq350 := (fun (qq348 : qq15 ≤ 0) => have qq349 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.invSame qq15) qq348 :);
                                                (HeckeWeil.Money.absurdLe _ _ qq349 qq347 :) :); (HeckeWeil.Money.refuteLe _ _ qq350 :)
                                              have qq357 := fun (qq352 : 0 < qq56) (qq353 : 0 ≤ qq53) => have qq356 := (fun (qq354 : qq16 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ qq354 qq353) qq352 :);
                                                (HeckeWeil.Money.refuteLe _ _ qq356 :)
                                              have qq361 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log qq28)) _ qq131
                                              let qq362 := qq19 + qq306
                                              have qq363 := HeckeWeil.Money.payRight _ _ _ qq362 _ (HeckeWeil.Money.payRight _ _ _ qq27 _ qq361)
                                              have qq364 := HeckeWeil.Money.payLeft _ _ _ qq301 _ (HeckeWeil.Money.payRight _ _ _ qq345 _ qq363)
                                              have qq365 := HeckeWeil.Money.payLeaf 20480000 20480000 (Real.log qq44)
                                              have qq366 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 qq47) _ qq365
                                              have qq367 := HeckeWeil.Money.payRight _ _ _ qq155 _ (HeckeWeil.Money.payLeft _ _ _ qq50 _ qq366)
                                              let qq368 := qq362 + qq31
                                              let qq369 := qq345 + qq368
                                              have qq370 := HeckeWeil.Money.payRight _ _ _ qq369 _ (HeckeWeil.Money.payLeft _ _ _ qq280 _ qq367)
                                              have qq376 := fun (qq371 : 0 < qq48) (qq372 : 0 ≤ qq25) => have qq375 := (fun (qq373 : qq46 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ qq372 qq373) qq371 :);
                                                (HeckeWeil.Money.refuteLe _ _ qq375 :)
                                              have qq377 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame qq22) (Real.sqrt_nonneg (ParamV.g u))
                                              have qq381 := HeckeWeil.Money.payRight _ _ _ (qq35 + qq154) _ (@HeckeWeil.Money.payLeft 20480000 _ _ qq42 qq40 (@HeckeWeil.Money.payLeaf 0 20480000 qq40))
                                              have qq382 := HeckeWeil.Money.payLeft _ _ _ qq280 _ (HeckeWeil.Money.payLeft _ _ _ qq51 _ qq381)
                                              have qq383 := HeckeWeil.Money.payLeaf 20480000 20480000 (Real.log qq41)
                                              have qq384 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 qq40) _ qq383
                                              have qq385 := HeckeWeil.Money.payRight _ _ _ (qq35 + qq154) _ qq384
                                              have qq386 := HeckeWeil.Money.payLeft _ _ _ qq280 _ (HeckeWeil.Money.payLeft _ _ _ qq51 _ qq385)
                                              have qq387 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq369 _ qq382) (HeckeWeil.Money.payRight _ _ _ qq369 _ qq386)
                                              have qq393 := fun (qq388 : 0 < qq46) (qq389 : 0 ≤ qq29) => have qq392 := (fun (qq390 : qq44 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ qq389 qq390) qq388 :);
                                                (HeckeWeil.Money.refuteLe _ _ qq392 :)
                                              have qq394 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame qq28) (HeckeWeil.Money.DB.evenNN qq2 2)
                                              have qq398 := HeckeWeil.Money.payLeft _ _ _ qq51 _ (@HeckeWeil.Money.payLeft 20480000 _ _ qq43 qq34 (@HeckeWeil.Money.payLeft 20480000 qq35 _ qq154 qq34
                                                (@HeckeWeil.Money.payLeaf 20480000 20480000 qq34)))
                                              have qq399 := HeckeWeil.Money.payRight _ _ _ qq369 _ (HeckeWeil.Money.payLeft _ _ _ qq280 _ qq398)
                                              have qq400 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq399 (@HeckeWeil.Money.payLeft 20480000 qq369 _ _ _ (@HeckeWeil.Money.payLeft 20480000 qq345 _ qq368 _
                                                (@HeckeWeil.Money.payLeft 20480000 qq335 qq203 qq344 _ qq341)))
                                              have qq406 := fun (qq401 : 0 < qq44) (qq402 : 0 ≤ qq39) => have qq405 := (fun (qq403 : qq41 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ qq402 qq403) qq401 :);
                                                (HeckeWeil.Money.refuteLe _ _ qq405 :)
                                              have qq407 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame qq36) (Real.sqrt_nonneg qq33)
                                              have qq410 := HeckeWeil.Money.payLeft _ _ _ qq51 _ (@HeckeWeil.Money.payLeft 10240000 _ _ qq43 qq34 (@HeckeWeil.Money.payLeft 10240000 _ _ qq154 qq34
                                                (@HeckeWeil.Money.payLeaf 30720000 10240000 qq34)))
                                              let qq411 := qq203 + qq344
                                              let qq412 := qq411 + qq368
                                              have qq413 := HeckeWeil.Money.payRight _ _ _ qq412 _ (HeckeWeil.Money.payLeft _ _ _ qq280 _ qq410)
                                              let qq414 := HeckeWeil.Money.scale 30720000 qq34
                                              have qq415 := HeckeWeil.Money.payRight _ _ _ qq414 _ (HeckeWeil.Money.payLeaf 0 20480000 qq37)
                                              have qq416 := HeckeWeil.Money.payLeft _ _ _ qq51 _ (HeckeWeil.Money.payLeft _ _ _ qq43 _ qq415)
                                              have qq417 := HeckeWeil.Money.payRight _ _ _ qq412 _ (HeckeWeil.Money.payLeft _ _ _ qq280 _ qq416)
                                              have qq418 := HeckeWeil.Money.payScale 10240000 2 (qq412 + (qq414 + qq154 + qq43 + qq51 + qq280)) (qq412 + (qq414 + qq38 + qq43 + qq51 + qq280)) qq37 qq417
                                              have qq424 := fun (qq419 : 0 ≤ qq41) (qq420 : 0 < ParamV.P u) => have qq423 := (fun (qq421 : qq33 < 0) => HeckeWeil.Money.absurdLt _ _ (HeckeWeil.Money.DB.mulMP _ _ qq421 qq420) qq419 :);
                                                (HeckeWeil.Money.refuteLt _ _ qq423 :)
                                              have qq431 := fun (qq426 : 0 < qq15) (qq427 : 0 ≤ qq11) => have qq430 := (fun (qq428 : ParamV.P u ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ qq427 qq428) qq426 :);
                                                (HeckeWeil.Money.refuteLe _ _ qq430 :)
                                              have qq435 := HeckeWeil.Money.payLeaf 30720000 10240000 (Real.log qq3)
                                              have qq436 := HeckeWeil.Money.payLeft _ _ _ qq212 _ (HeckeWeil.Money.payRight _ _ _ qq54 _ qq435)
                                              have qq437 := HeckeWeil.Money.payRight _ _ _ qq52 _ (HeckeWeil.Money.payLeft _ _ _ qq216 _ qq436)
                                              have qq438 := HeckeWeil.Money.payLeft _ _ _ qq51 _ (@HeckeWeil.Money.payLeft 10240000 _ _ qq43 qq34 (@HeckeWeil.Money.payLeft 10240000 qq35 qq414 qq38 qq34
                                                (@HeckeWeil.Money.payLeaf 20480000 10240000 qq34)))
                                              have qq439 := HeckeWeil.Money.payRight _ _ _ qq412 _ (HeckeWeil.Money.payLeft _ _ _ qq280 _ qq438)
                                              have qq440 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq412 _ qq437) qq439
                                              let qq441 := qq54 + HeckeWeil.Money.scale 30720000 (Real.log qq3) + qq212
                                              have qq442 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log
                                                (HeckeWeil.Money.NormLemma.qp 3 0))) _ (HeckeWeil.Money.payLeaf 10240000 10240000 qq61)
                                              have qq443 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + HeckeWeil.Money.scale 552960000 (Real.log (Real.exp
                                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq442
                                              have qq444 := HeckeWeil.Money.payRight _ _ _ qq52 _ (HeckeWeil.Money.payRight _ _ _ qq441 _ qq443)
                                              have qq445 := HeckeWeil.Money.Translate.n_le _ _ 1 _ (HeckeWeil.Money.NormLemma.qp_nat 0) (HeckeWeil.Money.NormLemma.rr qq3)
                                              have qq446 := HeckeWeil.Money.Translate.yes _ _ qq445 (And.left (ParamV.steps_bounds u))
                                              have qq447 := HeckeWeil.Money.stepTL _ _ _ HeckeWeil.Money.DB.onePos qq446
                                              have qq453 := fun (qq448 : 0 < qq41) (qq449 : 0 ≤ ParamV.P u) => have qq452 := (fun (qq450 : qq33 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ qq450 qq449) qq448 :);
                                                (HeckeWeil.Money.refuteLe _ _ qq452 :)
                                              have qq458 := HeckeWeil.Money.payRight _ _ _ qq362 _ (@HeckeWeil.Money.payLeft 10240000 _ qq27 qq30 _ (@HeckeWeil.Money.payLeft 10240000 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 10240000 _)))
                                              let qq459 := HeckeWeil.Money.scale 20480000 qq61 + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log
                                                (HeckeWeil.Money.NormLemma.qp 3 0)))
                                              let qq460 := qq52 + (qq441 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + HeckeWeil.Money.scale 552960000 (Real.log (Real.exp
                                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + qq459))
                                              have qq461 := HeckeWeil.Money.payLeft _ _ _ qq460 _ (HeckeWeil.Money.payRight _ _ _ qq411 _ qq458)
                                              let qq462 := HeckeWeil.Money.scale 0 (Real.log (ParamV.g u)) + HeckeWeil.Money.scale 20480000 qq26 + qq30
                                              have qq463 := HeckeWeil.Money.payLeft _ _ _ qq462 _ (@HeckeWeil.Money.payRight 20480000 qq306 _ qq19 qq23 (@HeckeWeil.Money.payRight 20480000 _ _ _ qq23
                                                (HeckeWeil.Money.payLeaf 0 20480000 qq23)))
                                              have qq464 := HeckeWeil.Money.payLeft _ _ _ qq460 _ (HeckeWeil.Money.payRight _ _ _ qq411 _ qq463)
                                              let qq465 := qq24 + qq462
                                              let qq466 := qq411 + qq465 + qq460
                                              have qq467 := HeckeWeil.Money.payScale 10240000 2 (qq411 + (qq362 + qq462) + qq460) qq466 qq23 qq464
                                              have qq472 := fun (qq468 : 0 < qq22) => have qq471 := (fun (qq469 : ParamV.g u ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.sqrtB _ qq469) qq468 :);
                                                (HeckeWeil.Money.refuteLe _ _ qq471 :)
                                              have qq477 := fun (qq473 : 0 < qq25) => have qq476 := (fun (qq474 : qq22 ≤ 0) => have qq475 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.invSame qq22) qq474 :);
                                                (HeckeWeil.Money.absurdLe _ _ qq475 qq473 :) :); (HeckeWeil.Money.refuteLe _ _ qq476 :)
                                              have qq483 := fun (qq478 : 0 < qq48) (qq479 : 0 ≤ qq46) => have qq482 := (fun (qq480 : qq25 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ qq480 qq479) qq478 :);
                                                (HeckeWeil.Money.refuteLe _ _ qq482 :)
                                              have qq489 := HeckeWeil.Money.payLeaf 0 19162828799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999346242268956 1
                                              have qq490 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 276480000
                                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 27647999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999056939790000
                                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ qq5 _ qq489)
                                              have qq491 := HeckeWeil.Money.payLeft _ _ _ qq465 _ (HeckeWeil.Money.payLeft _ _ _ qq344 _ qq490)
                                              let qq492 := HeckeWeil.Money.scale 0 1 + qq5
                                              let qq493 := qq492 + (HeckeWeil.Money.scale 276480000
                                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 27647999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999056939790000
                                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq344 + qq465 + qq460
                                              have qq494 := HeckeWeil.Money.payScale 2764799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999905676276 6931 qq493 qq466 1
                                                (HeckeWeil.Money.payLeft _ _ _ qq460 _ qq491)
                                              have qq495 := HeckeWeil.Money.payLeaf 27647999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999056939790000 27647999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999056762760000
                                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                              have qq496 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 276480000
                                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq495
                                              have qq497 := HeckeWeil.Money.payLeft _ _ _ qq344 _ (HeckeWeil.Money.payRight _ _ _ qq492 _ qq496)
                                              have qq498 := HeckeWeil.Money.payLeft _ _ _ qq460 _ (HeckeWeil.Money.payLeft _ _ _ qq465 _ qq497)
                                              let qq499 := qq492 + (HeckeWeil.Money.scale 276480000
                                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 55295999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998113702550000
                                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq344 + qq465 + qq460
                                              have qq500 := HeckeWeil.Money.payScale 2764799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999905676276 10000 qq493 qq499 (Real.log
                                                (HeckeWeil.Money.NormLemma.qp 1 0)) qq498
                                              have qq501 := HeckeWeil.Money.payLt _ _ _ _ _ _ qq494 qq500 HeckeWeil.Money.LogConst.lower
                                              have qq502 := HeckeWeil.Money.payLeaf 27647999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999056803720000 27647999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999056898830000
                                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                              have qq503 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 276480000
                                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq502
                                              have qq504 := HeckeWeil.Money.payLeft _ _ _ qq344 _ (HeckeWeil.Money.payRight _ _ _ qq492 _ qq503)
                                              have qq505 := HeckeWeil.Money.payLeft _ _ _ qq460 _ (HeckeWeil.Money.payLeft _ _ _ qq465 _ qq504)
                                              let qq506 := qq492 + (HeckeWeil.Money.scale 276480000
                                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 27647999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999056803720000
                                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq344 + qq465 + qq460
                                              have qq507 := HeckeWeil.Money.payScale 2764799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999905689883 10000 qq506 qq499 (Real.log
                                                (HeckeWeil.Money.NormLemma.qp 1 0)) qq505
                                              have qq508 := HeckeWeil.Money.payLeaf 0 19165593599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999346242268956 1
                                              have qq509 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 276480000
                                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 27647999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999056803720000
                                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ qq5 _ qq508)
                                              have qq510 := HeckeWeil.Money.payLeft _ _ _ qq465 _ (HeckeWeil.Money.payLeft _ _ _ qq344 _ qq509)
                                              let qq511 := qq6 + (HeckeWeil.Money.scale 276480000
                                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 27647999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999056803720000
                                                (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                              let qq512 := qq511 + qq344 + qq465
                                              have qq513 := HeckeWeil.Money.payScale 2764799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999905689883 6932 qq506 (qq512 + qq460) 1
                                                (HeckeWeil.Money.payLeft _ _ _ qq460 _ qq510)
                                              have qq514 := HeckeWeil.Money.payLt _ _ _ _ _ _ qq507 qq513 HeckeWeil.Money.LogConst.upper
                                              have qq515 := HeckeWeil.Money.payRight _ _ _ qq512 _ (@HeckeWeil.Money.payRight 276480000 _ _ qq52 _ (@HeckeWeil.Money.payRight 276480000 _ _ qq441 _
                                                (@HeckeWeil.Money.payLeft 276480000 _ _ qq459 _ qq170)))
                                              have qq516 := HeckeWeil.Money.payRight _ _ _ qq511 _ (@HeckeWeil.Money.payRight 276480000 _ _ qq75 qq10 (@HeckeWeil.Money.payLeft 276480000 _ _ qq12 qq10
                                                (@HeckeWeil.Money.payLeaf 819200000 276480000 qq10)))
                                              let qq517 := HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + HeckeWeil.Money.scale 276480000 (Real.log (Real.exp
                                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + qq459
                                              have qq518 := HeckeWeil.Money.payLeft _ _ _ (qq52 + (qq441 + qq517)) _ (HeckeWeil.Money.payLeft _ _ _ qq465 _ qq516)
                                              have qq519 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                              have qq520 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                                (@HeckeWeil.Money.NormLemma.qp_nat 9) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                                (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                              have qq521 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq520
                                              have qq522 := HeckeWeil.Money.NormLemma.tr _ _ _ qq521 (@HeckeWeil.Money.NormLemma.ti1' _)
                                              have qq523 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) qq522
                                              have qq524 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ qq523) (HeckeWeil.Money.NormLemma.rr qq2)
                                              have qq525 := HeckeWeil.Money.Translate.yes _ _ qq524 (ParamV.y_big u)
                                              have qq526 := HeckeWeil.Money.DB.logPosLe _ _ (@Real.exp_pos _) qq525
                                              have qq527 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq515 qq518 qq526
                                              have qq529 := HeckeWeil.Money.payLeft _ _ _ qq517 _ (@HeckeWeil.Money.payLeft 10240000 qq55 _ qq212 _ (@HeckeWeil.Money.payRight 10240000 _ _ qq54 _
                                                (@HeckeWeil.Money.payLeaf 20480000 10240000 _)))
                                              have qq530 := HeckeWeil.Money.payRight _ _ _ (qq511 + (qq75 + (HeckeWeil.Money.scale 1095680000 qq10 + qq12)) + qq465) _ (HeckeWeil.Money.payRight _ _ _ qq52 _ qq529)
                                              have qq531 := HeckeWeil.Money.payRight _ _ _ qq511 _ (@HeckeWeil.Money.payRight 10240000 _ _ qq75 qq10 (@HeckeWeil.Money.payLeft 10240000 _ _ qq12 qq10
                                                (@HeckeWeil.Money.payLeaf 1095680000 10240000 qq10)))
                                              let qq532 := qq52 + (qq213 + qq517)
                                              have qq533 := HeckeWeil.Money.payLeft _ _ _ qq532 _ (HeckeWeil.Money.payLeft _ _ _ qq465 _ qq531)
                                              have qq534 := HeckeWeil.Money.Translate.n_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq3) (HeckeWeil.Money.NormLemma.rr qq2)
                                              have qq535 := HeckeWeil.Money.Translate.yes _ _ qq534 (And.right (ParamV.steps_bounds u))
                                              have qq536 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq530 qq533 (HeckeWeil.Money.DB.logPosLe _ _ qq447 qq535)
                                              have qq537 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 20480000 20480000 qq8)
                                              have qq538 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1105920000 qq10 + qq12) _ qq537
                                              have qq539 := HeckeWeil.Money.payLeft _ _ _ qq465 _ (HeckeWeil.Money.payRight _ _ _ qq511 _ qq538)
                                              have qq540 := HeckeWeil.Money.payLeft _ _ _ qq517 _ (@HeckeWeil.Money.payRight 20480000 qq212 _ qq55 qq59 (@HeckeWeil.Money.payRight 20480000 _ _ qq57 qq59
                                                (@HeckeWeil.Money.payLeaf 0 20480000 qq59)))
                                              let qq541 := qq511 + qq68
                                              let qq542 := qq541 + qq465
                                              have qq543 := HeckeWeil.Money.payRight _ _ _ qq542 _ (HeckeWeil.Money.payRight _ _ _ qq52 _ qq540)
                                              have qq544 := HeckeWeil.Money.DB.evenPos _ 30 (@HeckeWeil.Money.stepTL _ _ qq2 (@Real.exp_pos _) qq525)
                                              have qq546 := HeckeWeil.Money.payRight _ _ _ qq542 _ (@HeckeWeil.Money.payRight 10240000 _ _ qq52 qq61 (@HeckeWeil.Money.payRight 10240000 _ qq517 qq60 qq61
                                                (@HeckeWeil.Money.payRight 10240000 qq187 qq459 _ qq61 qq442)))
                                              have qq547 := HeckeWeil.Money.payRight _ _ _ qq24 _ (@HeckeWeil.Money.payLeft 10240000 _ qq27 qq30 _ (@HeckeWeil.Money.payLeft 10240000 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 10240000 _)))
                                              let qq548 := qq52 + (qq60 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + HeckeWeil.Money.scale 276480000 (Real.log (Real.exp
                                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + qq187))
                                              have qq549 := HeckeWeil.Money.payLeft _ _ _ qq548 _ (HeckeWeil.Money.payRight _ _ _ qq541 _ qq547)
                                              let qq551 := qq541 + qq32
                                              have qq552 := HeckeWeil.Money.payRight _ _ _ qq551 _ (@HeckeWeil.Money.payRight 20480000 qq64 _ qq52 _ (@HeckeWeil.Money.payRight 20480000 _ _ qq60 _
                                                (@HeckeWeil.Money.payRight 20480000 qq63 qq187 _ _ (HeckeWeil.Money.payRight _ _ _ qq62 _ qq184))))
                                              let qq553 := qq551 + qq65
                                              have qq554 := HeckeWeil.Money.payScale 5000 4096 qq553 (qq551 + qq548) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) qq552
                                              have qq555 := HeckeWeil.Money.payLeaf 27647999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999056803720000 95110000 (Real.log
                                                (HeckeWeil.Money.NormLemma.qp 1 0))
                                              have qq556 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 276480000
                                                (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq555
                                              have qq557 := HeckeWeil.Money.payLeft _ _ _ qq68 _ (HeckeWeil.Money.payRight _ _ _ qq6 _ qq556)
                                              have qq558 := HeckeWeil.Money.payLeft _ _ _ qq65 _ (HeckeWeil.Money.payLeft _ _ _ qq32 _ qq557)
                                              have qq559 := HeckeWeil.Money.payScale 5000 19022 qq553 qq69 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq558
                                              have qq560 := HeckeWeil.Money.LogConst.powBound 24 1 4096 19022 rfl
                                              have qq561 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq554 qq559 qq560
                                              have qq565 := fun (qq1 : (¬qq4 ≤ qq2 ^ 30 :)) => have qq258 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ qq257 qq1) :); have qq259 := (HeckeWeil.Money.stepLT _ _ _
                                                (HeckeWeil.Money.DB.evenNN qq2 15) qq258 :); have qq260 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ qq259) :); have qq261 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq211
                                                (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq215 qq218) qq260 :); have qq273 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.protectCut _ qq272 qq259) :);
                                                have qq274 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq218 (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq263 qq267) (HeckeWeil.Money.weakenEq _ _ qq273) :);
                                                have qq295 := (HeckeWeil.Money.protectCut _ qq288 (HeckeWeil.Money.protectCut _ qq272 qq259) qq294 :); have qq296 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ qq295) :);
                                                have qq297 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq267 qq282 qq296 :); have qq298 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq207 qq261)
                                                (HeckeWeil.Money.stepLL _ _ _ qq274 qq297) :); have qq299 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq109 qq150) (HeckeWeil.Money.stepLL _ _ _ qq198 qq298) :);
                                                have qq317 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.protectCut _ qq315 qq295 qq316) :); have qq318 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                (HeckeWeil.Money.payRight _ _ _ qq266 _ qq281) qq309 (HeckeWeil.Money.weakenEq _ _ qq317) :); have qq332 := (HeckeWeil.Money.protectCut _ qq331 (HeckeWeil.Money.protectCut _ qq315 qq295 qq316)
                                                (HeckeWeil.Money.DB.evenNN qq2 20) :); have qq333 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ qq332) :); have qq334 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq308
                                                (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq321 qq325) qq333 :); have qq358 := (HeckeWeil.Money.protectCut _ qq357 (HeckeWeil.Money.protectCut _ qq272 qq259) (HeckeWeil.Money.relax _ _ qq295) :);
                                                have qq359 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.protectCut _ qq351 qq358) :); have qq360 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq343
                                                (HeckeWeil.Money.payLeft _ _ _ qq337 _ qq346) (HeckeWeil.Money.flipEq _ _ qq359) :); have qq378 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.protectCut _ qq376 qq332 qq377) :);
                                                have qq379 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 20480000 qq301 qq337 _ qq47 (HeckeWeil.Money.payLeft _ _ _ qq280 _ qq322))
                                                (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq364 qq370) (HeckeWeil.Money.weakenEq _ _ qq378) :); have qq380 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq318 qq334)
                                                (HeckeWeil.Money.stepLL _ _ _ qq360 qq379) :); have qq395 := (HeckeWeil.Money.protectCut _ qq393 (HeckeWeil.Money.protectCut _ qq376 qq332 qq377) qq394 :);
                                                have qq396 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ qq395) :); have qq397 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq370 qq387 qq396 :);
                                                have qq408 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.protectCut _ qq406 qq395 qq407) :); have qq409 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                (HeckeWeil.Money.payRight _ _ _ qq369 _ qq386) qq400 (HeckeWeil.Money.weakenEq _ _ qq408) :); have qq425 := (HeckeWeil.Money.relax _ _ (HeckeWeil.Money.protectCut _ qq406 qq395 qq407) :);
                                                have qq432 := (HeckeWeil.Money.protectCut _ qq431 (HeckeWeil.Money.protectCut _ qq351 qq358) (HeckeWeil.Money.DB.evenNN qq2 10) :); have qq433 := (HeckeWeil.Money.DB.sqrtLog _
                                                (HeckeWeil.Money.protectCut _ qq424 qq425 qq432) :); have qq434 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq413 qq418 (HeckeWeil.Money.flipEq _ _ qq433) :);
                                                have qq454 := (HeckeWeil.Money.protectCut _ qq453 (HeckeWeil.Money.protectCut _ qq406 qq395 qq407) (HeckeWeil.Money.stepLL _ _ _ qq289 qq292) :); have qq455 := (HeckeWeil.Money.DB.mulLogP _ _
                                                (HeckeWeil.Money.DB.mulPP _ _ qq447 qq454) :); have qq456 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq440 (HeckeWeil.Money.payRight _ _ _ qq412 _ qq444) (HeckeWeil.Money.flipEq _ _ qq455) :);
                                                have qq457 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq397 qq409) (HeckeWeil.Money.stepLL _ _ _ qq434 qq456) :); have qq484 := (HeckeWeil.Money.relax _ _
                                                (HeckeWeil.Money.protectCut _ qq376 qq332 qq377) :); have qq485 := (HeckeWeil.Money.protectCut _ qq477 (HeckeWeil.Money.protectCut _ qq483 qq332 qq484) :);
                                                have qq486 := (HeckeWeil.Money.relax _ _ (HeckeWeil.Money.protectCut _ qq472 qq485) :); have qq487 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.sqrtLog _ qq486) :);
                                                have qq488 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq461 qq467 qq487 :); have qq528 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ qq488 qq501)
                                                (HeckeWeil.Money.stepTL _ _ _ qq514 qq527) :); have qq545 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq532 _ qq539) qq543
                                                (HeckeWeil.Money.DB.logPosLt _ _ qq544 qq258) :); have qq550 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq546 qq549 (@HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.DB.mulPP _ _ qq447 qq454)
                                                (@HeckeWeil.Money.flipEq _ _ (@ParamV.g_eq u))) :); have qq562 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.stepLT _ _ _ qq536 qq545) (HeckeWeil.Money.stepLL _ _ _ qq550 qq561) :);
                                                have qq563 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq380 qq457) (HeckeWeil.Money.stepTT _ _ _ qq528 qq562) :);
                                                (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq299 qq563) :)
                                              exact Classical.byContradiction qq565)) low)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                 rename_i qqi1 qqi2 _
                                                                                                 let qq2 : ℝ := Nat.cast u.Y
                                                                                                 let qq3 : ℝ := Nat.cast (ParamV.steps u)
                                                                                                 let qq4 := multiplierV u * normerV u * (qq2 ^ 40 * qq3)
                                                                                                 have qq9 := fun (qq5 : 0 < √(ParamV.g u)) => have qq8 := (fun (qq6 : ParamV.g u ≤ 0) => HeckeWeil.Money.absurdLe _ _
                                                                                                   (HeckeWeil.Money.DB.sqrtB _ qq6) qq5 :); (HeckeWeil.Money.refuteLe _ _ qq8 :)
                                                                                                 let qq11 := (√(ParamV.g u))⁻¹
                                                                                                 have qq15 := fun (qq10 : 0 < qq11) => have qq14 := (fun (qq12 : √(ParamV.g u) ≤ 0) => have qq13 := (HeckeWeil.Money.DB.Same.np
                                                                                                   (HeckeWeil.Money.DB.invSame (√(ParamV.g u))) qq12 :); (HeckeWeil.Money.absurdLe _ _ qq13 qq10 :) :); (HeckeWeil.Money.refuteLe _ _ qq14 :)
                                                                                                 let qq17 := (qq2 ^ 4)⁻¹
                                                                                                 let qq18 := Real.log (Nat.cast (Param.r u.base))
                                                                                                 let qq19 := (√qq18)⁻¹
                                                                                                 let qq20 := qq18 * ParamV.P u
                                                                                                 let qq21 := qq19 * qq20
                                                                                                 let qq22 := qq17 * qq21
                                                                                                 let qq23 := qq11 * qq22
                                                                                                 have qq28 := fun (qq16 : qq23 < 0) (qq24 : qq22 ≤ 0) => have qq27 := (fun (qq25 : qq11 ≤ 0) => HeckeWeil.Money.absurdLe _ _
                                                                                                   (HeckeWeil.Money.DB.mulBB _ _ qq25 qq24) qq16 :); (HeckeWeil.Money.refuteLe _ _ qq27 :)
                                                                                                 let qq30 := qq2 ^ 40 * qq23
                                                                                                 have qq35 := fun (qq29 : qq30 < 0) (qq31 : (0 ≤ qq2 ^ 40 :)) => have qq34 := (fun (qq32 : 0 ≤ qq23) => HeckeWeil.Money.absurdLe _ _
                                                                                                   (HeckeWeil.Money.DB.mulNN _ _ qq31 qq32) qq29 :); (HeckeWeil.Money.refuteLe _ _ qq34 :)
                                                                                                 let qq37 := qq3 * qq30
                                                                                                 have qq42 := fun (qq36 : qq37 < 0) (qq38 : 0 ≤ qq3) => have qq41 := (fun (qq39 : 0 ≤ qq30) => HeckeWeil.Money.absurdLe _ _
                                                                                                   (HeckeWeil.Money.DB.mulNN _ _ qq38 qq39) qq36 :); (HeckeWeil.Money.refuteLe _ _ qq41 :)
                                                                                                 let qq44 := TensorModel.digitV T q p e
                                                                                                 let qq45 := qq44 * qq37
                                                                                                 have qq50 := fun (qq43 : 0 < qq45) (qq46 : qq44 ≤ 0) => have qq49 := (fun (qq47 : 0 ≤ qq37) => HeckeWeil.Money.absurdLe _ _
                                                                                                   (HeckeWeil.Money.DB.mulBN _ _ qq46 qq47) qq43 :); (HeckeWeil.Money.refuteLe _ _ qq49 :)
                                                                                                 have qq55 := fun (qq51 : 0 < HeckeWeil.Money.NormLemma.qp 99 0 * qq45) => have qq54 := (fun (qq52 : qq45 ≤ 0) => HeckeWeil.Money.absurdLe _ _
                                                                                                   (@HeckeWeil.Money.DB.Same.np qq45 _ (@HeckeWeil.Money.DB.scaleSame 99 0 qq45) qq52) qq51 :); (HeckeWeil.Money.refuteLe _ _ qq54 :)
                                                                                                 have qq56 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                                                                 have qq57 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _
                                                                                                   (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9) (@HeckeWeil.Money.NormLemma.qp_nat 99))
                                                                                                   (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                                                                                   (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                                                                                 have qq58 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq57
                                                                                                 have qq59 := HeckeWeil.Money.NormLemma.tr _ _ _ qq58 (@HeckeWeil.Money.NormLemma.ti1' _)
                                                                                                 have qq60 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) qq59
                                                                                                 have qq61 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ qq60) (HeckeWeil.Money.NormLemma.rr qq2)
                                                                                                 have qq62 := HeckeWeil.Money.Translate.yes _ _ qq61 (ParamV.y_big u)
                                                                                                 have qq63 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) qq62
                                                                                                 have qq64 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq2) (HeckeWeil.Money.NormLemma.qp_nat 29)
                                                                                                 have qq65 := HeckeWeil.Money.NormLemma.tr _ _ _ qq64 (HeckeWeil.Money.NormLemma.rpnat qq2 29)
                                                                                                 have qq66 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN qq2 30) qq65
                                                                                                 have qq67 := HeckeWeil.Money.Translate.rdiv (ParamV.P u * ParamV.L u) (√(ParamV.h u))
                                                                                                 have qq68 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr (ParamV.P u)) (@HeckeWeil.Money.NormLemma.tr _ _ _
                                                                                                   (@HeckeWeil.Money.NormLemma.co₂ _ qq18 qq18 _ _ (@HeckeWeil.Money.NormLemma.rr qq18) (@HeckeWeil.Money.NormLemma.qp_nat 99))
                                                                                                   (@HeckeWeil.Money.NormLemma.ticomm qq18 _))
                                                                                                 have qq69 := HeckeWeil.Money.NormLemma.tr _ _ _ qq68 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm _ _)
                                                                                                   (@HeckeWeil.Money.NormLemma.tiass _ qq18 _))
                                                                                                 have qq70 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq69 (HeckeWeil.Money.NormLemma.rr qq19)
                                                                                                 have qq71 := HeckeWeil.Money.NormLemma.tr _ _ _ qq70 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass _ qq20 qq19)
                                                                                                   (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ qq21 (@HeckeWeil.Money.NormLemma.rr _) (@HeckeWeil.Money.NormLemma.ticomm qq20 qq19)))
                                                                                                 have qq72 := HeckeWeil.Money.NormLemma.tr _ (ParamV.P u * (qq18 * 100) * qq19) _ qq67 qq71
                                                                                                 have qq73 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq2) (HeckeWeil.Money.NormLemma.qp_nat 3)
                                                                                                 have qq74 := HeckeWeil.Money.NormLemma.tr _ _ _ qq73 (HeckeWeil.Money.NormLemma.rpnat qq2 3)
                                                                                                 have qq75 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN qq2 4) qq74
                                                                                                 have qq76 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq75)
                                                                                                 have qq77 := HeckeWeil.Money.NormLemma.tr _ _ _ qq76 (HeckeWeil.Money.NormLemma.ti1' qq17)
                                                                                                 have qq78 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 1 (qq2 ^ 4 :)) qq77
                                                                                                 have qq79 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq78 (HeckeWeil.Money.NormLemma.rr qq11)
                                                                                                 have qq80 := HeckeWeil.Money.NormLemma.tr _ _ _ qq79 (HeckeWeil.Money.NormLemma.ticomm qq17 qq11)
                                                                                                 have qq81 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq72 qq80
                                                                                                 have qq82 := HeckeWeil.Money.NormLemma.tiass (HeckeWeil.Money.NormLemma.qp 99 0) qq21 (qq11 * qq17)
                                                                                                 have qq83 := HeckeWeil.Money.NormLemma.rr (HeckeWeil.Money.NormLemma.qp 99 0)
                                                                                                 have qq84 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq83 (@HeckeWeil.Money.NormLemma.tr _ _ qq23
                                                                                                   (@HeckeWeil.Money.NormLemma.ticomm qq21 _) (@HeckeWeil.Money.NormLemma.tiass qq11 qq17 qq21))
                                                                                                 have qq85 := HeckeWeil.Money.NormLemma.tr _ _ _ qq81 (HeckeWeil.Money.NormLemma.tr _ _ _ qq82 qq84)
                                                                                                 have qq86 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq2) (HeckeWeil.Money.NormLemma.qp_nat 39)
                                                                                                 have qq87 := HeckeWeil.Money.NormLemma.tr _ _ _ qq86 (HeckeWeil.Money.NormLemma.rpnat qq2 39)
                                                                                                 have qq88 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN qq2 40) qq87
                                                                                                 have qq89 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq88 (HeckeWeil.Money.NormLemma.rr qq3)
                                                                                                 have qq90 := HeckeWeil.Money.NormLemma.ticomm (qq2 ^ 40 :) qq3
                                                                                                 have qq91 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq85 (HeckeWeil.Money.NormLemma.tr _ _ _ qq89 qq90)
                                                                                                 have qq92 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass _ qq23 _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ qq37 qq83
                                                                                                   (@HeckeWeil.Money.NormLemma.tr _ _ qq37 (@HeckeWeil.Money.NormLemma.ticomm qq23 _) (@HeckeWeil.Money.NormLemma.tiass qq3 _ qq23)))
                                                                                                 have qq93 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ qq91 qq92) (HeckeWeil.Money.NormLemma.rr qq44)
                                                                                                 have qq94 := HeckeWeil.Money.NormLemma.tr _ _ _ qq93 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass _ qq37 qq44)
                                                                                                   (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ qq45 qq83 (@HeckeWeil.Money.NormLemma.ticomm qq37 qq44)))
                                                                                                 have qq95 := HeckeWeil.Money.Translate.r_le _ (qq4 * qq44) _ _ qq66 qq94
                                                                                                 have qq96 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 30 qq63) (HeckeWeil.Money.Translate.yes _ _ qq95 low)
                                                                                                 have qq102 := fun (qq97 : 0 < qq45) (qq98 : qq37 ≤ 0) => have qq101 := (fun (qq99 : 0 ≤ qq44) => HeckeWeil.Money.absurdLe _ _
                                                                                                   (HeckeWeil.Money.DB.mulNB _ _ qq99 qq98) qq97 :); (HeckeWeil.Money.refuteLe _ _ qq101 :)
                                                                                                 have qq107 := fun (qq103 : HeckeWeil.Money.NormLemma.qp 99 0 * qq37 ≤ 0) => have qq106 := (fun (qq104 : 0 < qq37) =>
                                                                                                   HeckeWeil.Money.absurdLt _ _ (@HeckeWeil.Money.DB.Same.pos qq37 _ (@HeckeWeil.Money.DB.scaleSame 99 0 qq37) qq104) qq103 :);
                                                                                                   (HeckeWeil.Money.refuteLt _ _ qq106 :)
                                                                                                 have qq111 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr qq3)
                                                                                                 have qq118 := fun (qq113 : qq23 < 0) (qq114 : 0 ≤ qq11) => have qq117 := (fun (qq115 : 0 ≤ qq22) => HeckeWeil.Money.absurdLe _ _
                                                                                                   (HeckeWeil.Money.DB.mulNN _ _ qq114 qq115) qq113 :); (HeckeWeil.Money.refuteLe _ _ qq117 :)
                                                                                                 have qq119 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame (√(ParamV.g u))) (Real.sqrt_nonneg (ParamV.g u))
                                                                                                 have qq122 := HeckeWeil.Money.weakenEq _ (qq3 * qq18) (ParamV.g_eq u)
                                                                                                 have qq129 := fun (qq124 : qq20 < 0) (qq125 : 0 ≤ ParamV.P u) => have qq128 := (fun (qq126 : 0 ≤ qq18) => HeckeWeil.Money.absurdLe _ _
                                                                                                   (HeckeWeil.Money.DB.mulNN _ _ qq126 qq125) qq124 :); (HeckeWeil.Money.refuteLe _ _ qq128 :)
                                                                                                 have qq135 := fun (qq130 : qq21 < 0) (qq131 : 0 ≤ qq19) => have qq134 := (fun (qq132 : 0 ≤ qq20) => HeckeWeil.Money.absurdLe _ _
                                                                                                   (HeckeWeil.Money.DB.mulNN _ _ qq131 qq132) qq130 :); (HeckeWeil.Money.refuteLe _ _ qq134 :)
                                                                                                 have qq141 := fun (qq136 : qq22 < 0) (qq137 : 0 ≤ qq17) => have qq140 := (fun (qq138 : 0 ≤ qq21) => HeckeWeil.Money.absurdLe _ _
                                                                                                   (HeckeWeil.Money.DB.mulNN _ _ qq137 qq138) qq136 :); (HeckeWeil.Money.refuteLe _ _ qq140 :)
                                                                                                 have qq142 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame (qq2 ^ 4 :)) (HeckeWeil.Money.DB.evenNN qq2 2)
                                                                                                 have qq144 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame √qq18) (Real.sqrt_nonneg qq18)
                                                                                                 have qq145 := HeckeWeil.Money.DB.evenNN (Nat.cast (Param.r u.base)) 50
                                                                                                 have qq146 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (α := ℝ) (β := ℝ) (Nat.cast (Param.r u.base)) (Nat.cast (OfNat.ofNat (nat_lit 100)))) _
                                                                                                   (HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                                                                                   (@HeckeWeil.Money.NormLemma.rr _) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.rpnat _ 99))
                                                                                                 have qq147 := HeckeWeil.Money.Translate.r_le _ _ _ _ qq146 (HeckeWeil.Money.NormLemma.rr (ParamV.P u))
                                                                                                 have qq148 := HeckeWeil.Money.Translate.yes _ _ qq147 (@And.left _ _ (@ParamV.P_bounds u))
                                                                                                 have qq151 := fun (qq1 : ¬0 < qq4) => have qq108 := (HeckeWeil.Money.refuteLt _ _ (@HeckeWeil.Money.Translate.no _ _
                                                                                                   (@HeckeWeil.Money.Translate.r_lt _ qq4 _ _ (@HeckeWeil.Money.NormLemma.rr _) (HeckeWeil.Money.NormLemma.tr _ _ _ qq91 qq92)) qq1) :);
                                                                                                   have qq109 := (HeckeWeil.Money.protectCut _ qq102 (HeckeWeil.Money.protectCut _ qq55 qq96) (HeckeWeil.Money.protectCut _ qq107 qq108) :);
                                                                                                   have qq110 := (HeckeWeil.Money.protectCut _ qq50 (HeckeWeil.Money.protectCut _ qq55 qq96) (HeckeWeil.Money.relax _ _ qq109) :);
                                                                                                   have qq112 := (HeckeWeil.Money.protectCut _ qq35 (HeckeWeil.Money.protectCut _ qq42 qq110 qq111) (HeckeWeil.Money.DB.evenNN qq2 20) :);
                                                                                                   have qq120 := (HeckeWeil.Money.relax _ _ (HeckeWeil.Money.protectCut _ qq118 qq112 qq119) :);
                                                                                                   have qq121 := (HeckeWeil.Money.protectCut _ qq15 (HeckeWeil.Money.protectCut _ qq28 qq112 qq120) :);
                                                                                                   have qq123 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.protectCut _ qq9 qq121) qq122 :);
                                                                                                   have qq143 := (HeckeWeil.Money.protectCut _ qq141 (HeckeWeil.Money.protectCut _ qq118 qq112 qq119) qq142 :);
                                                                                                   have qq149 := (HeckeWeil.Money.protectCut _ qq129 (HeckeWeil.Money.protectCut _ qq135 qq143 qq144)
                                                                                                   (HeckeWeil.Money.stepLL _ _ _ qq145 qq148) :); have qq150 := (HeckeWeil.Money.DB.mulNB _ _ qq111 (HeckeWeil.Money.relax _ _ qq149) :);
                                                                                                   (HeckeWeil.Money.badPair _ _ qq123 qq150 :)
                                                                                                 exact Classical.byContradiction qq151))

/-- Upper and lower tests are incompatible on this very site. -/
theorem contradictionV (approx : T.Approx bill) (ready : ReadyV s q bill) : False := by
  let p := Classical.ofNonempty (α := PacketV u)
  obtain ⟨e,he,small⟩ := EdgeCollisionV.collision T q p
  have large := detectionV approx ready p he
  have gap : 1 / u.P ^ 4 < 1 / ((u.Y : ℝ) ^ 20 * u.P) := by (set_option backward.isDefEq.respectTransparency false in
                                                             let qq2 : ℝ := Nat.cast u.Y
                                                             let qq3 : ℝ := Nat.cast (Param.r u.base)
                                                             let qq4 := Real.log qq3
                                                             have qq5 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                             have qq11 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 44320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 30715692 2500 1)
                                                             have qq15 := fun (qq6 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq7 : HeckeWeil.Money.scale 10000 (Real.log
                                                               (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have qq9 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4432 6931 _ _ _
                                                               (@HeckeWeil.Money.payLeft 30718192 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 30718192 _))) (@HeckeWeil.Money.payScale 4432 10000 _ _ _ (@HeckeWeil.Money.payRight 44320000 _ _ _ _
                                                               (@HeckeWeil.Money.payLeaf 44320000 44320000 _))) qq6 :); have qq10 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4431 10000 _ _ _
                                                               (@HeckeWeil.Money.payRight 44310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44330000 44310000 _))) (@HeckeWeil.Money.payScale 4431 6932 _ _ _
                                                               (@HeckeWeil.Money.payLeft 30715692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 30715692 _))) qq7 :); have qq14 := (fun (qq8 : HeckeWeil.Money.scale 4 (Real.log
                                                               (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have qq12 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 2500 4 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _
                                                               (@HeckeWeil.Money.payLeaf 44320000 10000 _))) qq11 qq8 :); have qq13 := (HeckeWeil.Money.stepTT _ _ _ qq9 (HeckeWeil.Money.stepTT _ _ _ qq10 qq12) :);
                                                               (HeckeWeil.Money.crash _ qq13 :) :); (HeckeWeil.Money.refuteLt _ _ qq14 :)
                                                             have qq16 := HeckeWeil.Money.protectCut _ qq15 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                                             have qq17 := HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                                                               (HeckeWeil.Money.Bridge.dyadic _ _ _ qq5 2) HeckeWeil.Money.DB.onePos qq16
                                                             have qq18 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                             have qq19 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                                               (@HeckeWeil.Money.NormLemma.qp_nat 9) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                                               (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                                             have qq20 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq19
                                                             have qq21 := HeckeWeil.Money.NormLemma.tr _ _ _ qq20 (@HeckeWeil.Money.NormLemma.ti1' _)
                                                             have qq22 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) qq21
                                                             let qq23 : ℝ := Nat.cast u.base.t
                                                             have qq24 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ qq22) (HeckeWeil.Money.NormLemma.rr qq23)
                                                             have qq25 := HeckeWeil.Money.Translate.yes _ _ qq24 (Param.t_big u.base)
                                                             have qq26 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) qq25
                                                             let qq28 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ qq23)
                                                             let qq29 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * qq23
                                                             have qq32 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 qq28) _ (HeckeWeil.Money.payLeaf 0 1 qq29)
                                                             have qq33 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq4) _ qq32
                                                             have qq34 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq29) _ (HeckeWeil.Money.payLeaf 1 1 qq28)
                                                             have qq35 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq4) _ qq34
                                                             have qq40 := fun (qq27 : qq28 = qq29) (qq30 : qq28 ≤ qq4) => have qq36 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq33 qq35 (HeckeWeil.Money.flipEq _ _ qq27) :); have qq39 := (fun
                                                               (qq31 : qq4 < qq29) => have qq37 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ qq28 qq4 qq35 (@HeckeWeil.Money.payLeft 1 _ _ _ qq4
                                                               (@HeckeWeil.Money.payLeaf 1 1 qq4)) qq30) (@HeckeWeil.Money.payLt 0 _ _ _ qq4 qq29 (@HeckeWeil.Money.payLeft 1 _ _ _ qq4 (@HeckeWeil.Money.payLeaf 1 1 qq4)) qq33 qq31) :);
                                                               (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq36 qq37) :) :); (HeckeWeil.Money.refuteLt _ _ qq39 :)
                                                             have qq41 := HeckeWeil.Money.NormLemma.ticomm qq23 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                             have qq42 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                             have qq43 := HeckeWeil.Money.DB.rpPos _ qq23 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                             have qq44 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _)
                                                               (@HeckeWeil.Money.NormLemma.co₂ _ _ _ qq23 qq23 (@HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr qq23)))
                                                             have qq45 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq3) qq44
                                                             have qq46 := HeckeWeil.Money.Translate.yes _ _ qq45 (Param.r_eq u.base)
                                                             have qq47 := HeckeWeil.Money.DB.logPosLe _ _ qq43 (HeckeWeil.Money.flipEq _ _ qq46)
                                                             have qq48 := HeckeWeil.Money.protectCut _ qq40 (HeckeWeil.Money.DB.rpLog _ _ _ qq41 qq42) qq47
                                                             have qq49 := HeckeWeil.Money.Bridge.pay _ _ _ (@HeckeWeil.Money.Bridge.right _) _ _ _ (HeckeWeil.Money.Bridge.right qq4) (HeckeWeil.Money.DB.mulPP _ _ qq17 qq26) qq48
                                                             let qq51 := HeckeWeil.Money.NormLemma.qp 99 0 * qq4
                                                             have qq55 := fun (qq50 : qq51 ≤ 0) => have qq54 := (fun (qq52 : 0 < qq4) => have qq53 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 99 0 qq4) qq52 :);
                                                               (HeckeWeil.Money.absurdLt _ _ qq53 qq50 :) :); (HeckeWeil.Money.refuteLt _ _ qq54 :)
                                                             let qq57 := HeckeWeil.Money.scale 1 qq51
                                                             let qq58 := HeckeWeil.Money.scale 100 qq4
                                                             let qq60 := Real.log (qq3 ^ 100)
                                                             let qq61 := Real.log (ParamV.P u)
                                                             let qq66 := qq2 ^ 20 * ParamV.P u
                                                             let qq67 := Real.log qq66⁻¹
                                                             let qq68 := Real.log (ParamV.P u ^ 4)⁻¹
                                                             let qq70 := Real.log qq66
                                                             let qq71 := Real.log (qq2 ^ 20)
                                                             let qq76 := Real.log qq2
                                                             let qq77 := Real.log (qq23 ^ HeckeWeil.Money.NormLemma.qp 0 99999999)
                                                             let qq79 := Real.log qq23
                                                             let qq89 := Real.log (ParamV.P u ^ 4)
                                                             let qq94 := HeckeWeil.Money.scale 4422820064054897678865211460094407328399359999133499999999999999999999999999999999999999999999999999999999624306203350895149607401931649156626133513404416 1 + HeckeWeil.Money.scale 2500 qq61
                                                             let qq95 := qq94 + (HeckeWeil.Money.scale 63802943797675961899382738893456539647999999987500
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 6380294379767596189938273889345653964799999998749999999999999999999999999999999999999999999999999999999999458033550263897262761121250398200638744821760000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                             let qq96 := HeckeWeil.Money.scale 63802943797675961899382738893456539648000000000000 qq76
                                                             let qq97 := HeckeWeil.Money.scale 625 qq70
                                                             let qq98 := qq97 + HeckeWeil.Money.scale 625 qq67
                                                             let qq99 := qq96 + qq98
                                                             have qq100 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 638029437976759618993827388934565396480000 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 0 625 qq71)
                                                             have qq101 := HeckeWeil.Money.payRight _ _ _ qq95 _ (HeckeWeil.Money.payLeft _ _ _ qq99 _ qq100)
                                                             let qq102 := HeckeWeil.Money.scale 625 qq89 + HeckeWeil.Money.scale 625 qq68
                                                             let qq103 := HeckeWeil.Money.scale 638029437976759618993827388934565396480000 (Real.log qq4)
                                                             let qq104 := HeckeWeil.Money.scale 638029437976759618993827388934565396480000 (Real.log qq61) + qq103
                                                             let qq105 := qq102 + qq104
                                                             let qq106 := HeckeWeil.Money.scale 638029437976759618993827388934565396480000 qq79
                                                             let qq107 := HeckeWeil.Money.scale 63802943797675961899382738893456539648000000000000 qq77 + qq106
                                                             let qq108 := Real.log qq29
                                                             let qq109 := HeckeWeil.Money.scale 638029437976759618993827388934565396480000 qq108
                                                             let qq110 := HeckeWeil.Money.scale 638029437976759618993827388934565396480000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq109
                                                             let qq111 := qq107 + (HeckeWeil.Money.scale 63802943797675961899382738893456539647999999987500 (Real.log (Real.exp
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + qq110)
                                                             let qq112 := qq105 + qq111
                                                             let qq113 := HeckeWeil.Money.scale 638029437976759618993827388934565396480000 (Real.log 1) + HeckeWeil.Money.scale 0 qq71
                                                             have qq114 := HeckeWeil.Money.payRight _ _ _ qq113 _ (@HeckeWeil.Money.payLeft 12500 qq96 _ qq98 qq76
                                                               (@HeckeWeil.Money.payLeaf 63802943797675961899382738893456539648000000000000 12500 qq76))
                                                             have qq115 := HeckeWeil.Money.payLeft _ _ _ qq112 _ (HeckeWeil.Money.payRight _ _ _ qq95 _ qq114)
                                                             let qq116 := HeckeWeil.Money.scale 63802943797675961899382738893456539648000000012500 qq76
                                                             have qq117 := HeckeWeil.Money.payScale 625 20 (qq95 + (qq113 + qq99) + qq112) (qq95 + (qq113 + (qq116 + qq98)) + qq112) qq76 qq115
                                                             have qq119 := HeckeWeil.Money.payRight _ _ _ qq113 _ (@HeckeWeil.Money.payRight 625 qq98 _ qq116 qq70 (@HeckeWeil.Money.payLeft 625 qq97 _ _ qq70
                                                               (@HeckeWeil.Money.payLeaf 625 625 qq70)))
                                                             have qq120 := HeckeWeil.Money.payLeft _ _ _ qq112 _ (HeckeWeil.Money.payRight _ _ _ qq95 _ qq119)
                                                             have qq121 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1250 qq70) _ (HeckeWeil.Money.payLeaf 625 625 qq67)
                                                             have qq122 := HeckeWeil.Money.payRight _ _ _ qq113 _ (HeckeWeil.Money.payRight _ _ _ qq116 _ qq121)
                                                             have qq123 := HeckeWeil.Money.payLeft _ _ _ qq112 _ (HeckeWeil.Money.payRight _ _ _ qq95 _ qq122)
                                                             let qq125 := HeckeWeil.Money.scale 1250 qq67
                                                             let qq126 := qq116 + (HeckeWeil.Money.scale 1250 qq70 + qq125)
                                                             let qq127 := qq113 + qq126
                                                             have qq128 := HeckeWeil.Money.payRight _ _ _
                                                               (HeckeWeil.Money.scale 4422820064054897678865211460094407328399359999133499999999999999999999999999999999999999999999999999999999624306203350895149607401931649156626133513404416 1) _
                                                               (HeckeWeil.Money.payLeaf 0 2500 qq61)
                                                             have qq129 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 63802943797675961899382738893456539647999999987500
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 6380294379767596189938273889345653964799999998749999999999999999999999999999999999999999999999999999999999458033550263897262761121250398200638744821760000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq128
                                                             have qq130 := HeckeWeil.Money.payLeft _ _ _ qq112 _ (HeckeWeil.Money.payLeft _ _ _ qq127 _ qq129)
                                                             let qq131 := HeckeWeil.Money.scale 4422820064054897678865211460094407328399359999133499999999999999999999999999999999999999999999999999999999624306203350895149607401931649156626133513404416 1 + HeckeWeil.Money.scale 0 qq61 + (HeckeWeil.Money.scale 63802943797675961899382738893456539647999999987500
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 6380294379767596189938273889345653964799999998749999999999999999999999999999999999999999999999999999999999458033550263897262761121250398200638744821760000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq127
                                                             have qq132 := HeckeWeil.Money.payScale 625 4 (qq131 + qq112) (qq95 + qq127 + qq112) qq61 qq130
                                                             have qq133 := HeckeWeil.Money.payLeft _ _ _ qq111 _ (@HeckeWeil.Money.payLeft 625 qq102 _ qq104 qq89 (@HeckeWeil.Money.payLeft 625 _ _ _ qq89
                                                               (@HeckeWeil.Money.payLeaf 625 625 qq89)))
                                                             have qq135 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1250 qq89) _ (HeckeWeil.Money.payLeaf 0 625 qq68)
                                                             have qq136 := HeckeWeil.Money.payLeft _ _ _ qq111 _ (HeckeWeil.Money.payLeft _ _ _ qq104 _ qq135)
                                                             have qq137 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq68) _ (HeckeWeil.Money.payLeaf 625 625 qq89)
                                                             have qq138 := HeckeWeil.Money.payLeft _ _ _ qq111 _ (HeckeWeil.Money.payLeft _ _ _ qq104 _ qq137)
                                                             have qq139 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq131 _ qq138)
                                                             have qq142 := HeckeWeil.Money.payLeaf 4422182034616920919246217632705472763002879999133624999999999999999999999999999999999999999999999999999999624306203350895149607401931649156626133513404416 638029437976759618993827388934565396479999999875000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
                                                             have qq143 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq61) _ qq142
                                                             have qq144 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 63802943797675961899382738893456539647999999987500
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 6380294379767596189938273889345653964799999998749999999999999999999999999999999999999999999999999999999999458033550263897262761121250398200638744821760000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq143
                                                             let qq145 := HeckeWeil.Money.scale 625 qq89 + HeckeWeil.Money.scale 0 qq68 + qq104
                                                             let qq146 := qq145 + qq111
                                                             have qq147 := HeckeWeil.Money.payLeft _ _ _ qq146 _ (HeckeWeil.Money.payLeft _ _ _ qq127 _ qq144)
                                                             let qq148 := HeckeWeil.Money.scale 4422182034616920919246217632705472763002879999133624999999999999999999999999999999999999999999999999999999624306203350895149607401931649156626133513404416 1 + HeckeWeil.Money.scale 0 qq61
                                                             let qq149 := qq148 + (HeckeWeil.Money.scale 63802943797675961899382738893456539647999999987500
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 6380294379767596189938273889345653964799999998749999999999999999999999999999999999999999999999999999999999458033550263897262761121250398200638744821760000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                             let qq150 := qq149 + qq127
                                                             let qq151 := qq150 + qq146
                                                             have qq152 := HeckeWeil.Money.payScale 63802943797675961899382738893456539647999999987500 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 qq151
                                                               (qq131 + qq146) 1 qq147
                                                             have qq153 := HeckeWeil.Money.payLeaf 63802943797675961899382738893456539647999999987500 63802943797675961899382738893456539647999999987500
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                             have qq154 := HeckeWeil.Money.payLeft _ _ _
                                                               (HeckeWeil.Money.scale 6380294379767596189938273889345653964799999998749999999999999999999999999999999999999999999999999999999999458033550263897262761121250398200638744821760000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq153
                                                             have qq155 := HeckeWeil.Money.payLeft _ _ _ qq127 _ (HeckeWeil.Money.payRight _ _ _ qq148 _ qq154)
                                                             have qq156 := HeckeWeil.Money.payScale 63802943797675961899382738893456539647999999987500 1 qq151
                                                               (qq148 + (HeckeWeil.Money.scale 127605887595351923798765477786913079295999999975000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 6380294379767596189938273889345653964799999998749999999999999999999999999999999999999999999999999999999999458033550263897262761121250398200638744821760000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq127 + qq146)
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                               (HeckeWeil.Money.payLeft _ _ _ qq146 _ qq155)
                                                             have qq158 := HeckeWeil.Money.payLeaf 63802943797675961899382738893456539647999999987500 63802943797675961899382738893456539647999999987500 (Real.log (Real.exp
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                             have qq159 := HeckeWeil.Money.payRight _ _ _ qq107 _ (HeckeWeil.Money.payLeft _ _ _ qq110 _ qq158)
                                                             have qq160 := HeckeWeil.Money.payRight _ _ _ qq150 _ (HeckeWeil.Money.payRight _ _ _ qq145 _ qq159)
                                                             have qq162 := HeckeWeil.Money.payRight _ _ _ qq149 _ (@HeckeWeil.Money.payLeft 638029437976759618993827388934565396480000 qq113 _ qq126 _
                                                               (@HeckeWeil.Money.payLeft 638029437976759618993827388934565396480000 _ _ _ _
                                                               (@HeckeWeil.Money.payLeaf 638029437976759618993827388934565396480000 638029437976759618993827388934565396480000 _)))
                                                             let qq163 := HeckeWeil.Money.scale 127605887595351923798765477786913079295999999975000 (Real.log (Real.exp
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + qq110
                                                             let qq164 := qq145 + (qq107 + qq163)
                                                             have qq166 := HeckeWeil.Money.payRight _ _ _ qq145 _ (@HeckeWeil.Money.payLeft 63802943797675961899382738893456539648000000000000 _ qq107 qq163 qq77
                                                               (@HeckeWeil.Money.payLeft 63802943797675961899382738893456539648000000000000 _ _ qq106 qq77
                                                               (@HeckeWeil.Money.payLeaf 0 63802943797675961899382738893456539648000000000000 qq77)))
                                                             let qq167 := HeckeWeil.Money.scale 1276058875953519237987654777869130792960000 (Real.log 1) + HeckeWeil.Money.scale 0 qq71
                                                             let qq168 := qq149 + (qq167 + qq126)
                                                             let qq169 := HeckeWeil.Money.scale 0 qq77
                                                             let qq170 := qq169 + qq106
                                                             let qq171 := qq168 + (qq145 + (qq170 + qq163))
                                                             have qq172 := HeckeWeil.Money.payScale 638029437976759618993827388934565396480000 100000000 qq171 (qq168 + qq164) qq77 (HeckeWeil.Money.payRight _ _ _ qq168 _ qq166)
                                                             have qq173 := HeckeWeil.Money.payRight _ _ _ qq145 _ (@HeckeWeil.Money.payLeft 638029437976759618993827388934565396480000 qq170 _ qq163 qq79
                                                               (@HeckeWeil.Money.payRight 638029437976759618993827388934565396480000 qq106 _ qq169 qq79
                                                               (@HeckeWeil.Money.payLeaf 638029437976759618993827388934565396480000 638029437976759618993827388934565396480000 qq79)))
                                                             let qq174 := qq145 + (qq169 + HeckeWeil.Money.scale 1276058875953519237987654777869130792960000 qq79 + qq163)
                                                             have qq175 := HeckeWeil.Money.payScale 638029437976759618993827388934565396480000 1 qq171 (qq168 + qq174) qq79 (HeckeWeil.Money.payRight _ _ _ qq168 _ qq173)
                                                             have qq177 := HeckeWeil.Money.payRight _ _ _ qq167 _ (@HeckeWeil.Money.payRight 625 _ _ qq116 qq70 (@HeckeWeil.Money.payLeft 625 qq97 _ qq125 qq70
                                                               (@HeckeWeil.Money.payLeaf 625 625 qq70)))
                                                             have qq178 := HeckeWeil.Money.payLeft _ _ _ qq174 _ (HeckeWeil.Money.payRight _ _ _ qq149 _ qq177)
                                                             let qq179 := qq97 + qq125
                                                             have qq180 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1276058875953519237987654777869130792960000 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 0 625 qq71)
                                                             have qq181 := HeckeWeil.Money.payLeft _ _ _ (qq116 + qq179) _ qq180
                                                             have qq182 := HeckeWeil.Money.payLeft _ _ _ qq174 _ (HeckeWeil.Money.payRight _ _ _ qq149 _ qq181)
                                                             let qq183 := HeckeWeil.Money.scale 1276058875953519237987654777869130792960000 (Real.log 1) + HeckeWeil.Money.scale 625 qq71
                                                             let qq184 := qq183 + (qq116 + qq179)
                                                             have qq185 := HeckeWeil.Money.payRight _ _ _
                                                               (HeckeWeil.Money.scale 4422182034616920919246217632705472763002879999133624999999999999999999999999999999999999999999999999999999624306203350895149607401931649156626133513404416 1) _
                                                               (HeckeWeil.Money.payLeaf 0 625 qq61)
                                                             have qq186 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 63802943797675961899382738893456539647999999987500
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 6380294379767596189938273889345653964799999998749999999999999999999999999999999999999999999999999999999999458033550263897262761121250398200638744821760000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq185
                                                             have qq187 := HeckeWeil.Money.payLeft _ _ _ qq174 _ (HeckeWeil.Money.payLeft _ _ _ qq184 _ qq186)
                                                             have qq191 := HeckeWeil.Money.payLeaf 0 638029437976759618993827388934565396480000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                             have qq192 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 127605887595351923798765477786913079295999999975000 (Real.log (Real.exp
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _
                                                               (HeckeWeil.Money.payLeft _ _ _ qq109 _ qq191)
                                                             have qq193 := HeckeWeil.Money.payRight _ _ _ qq145 _ (HeckeWeil.Money.payRight _ _ _ qq170 _ qq192)
                                                             let qq194 := HeckeWeil.Money.scale 625 qq61
                                                             let qq195 := HeckeWeil.Money.scale 4422182034616920919246217632705472763002879999133624999999999999999999999999999999999999999999999999999999624306203350895149607401931649156626133513404416 1 + qq194 + (HeckeWeil.Money.scale 63802943797675961899382738893456539647999999987500
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 6380294379767596189938273889345653964799999998749999999999999999999999999999999999999999999999999999999999458033550263897262761121250398200638744821760000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq184
                                                             have qq196 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq195 _ qq193)
                                                               (@HeckeWeil.Money.payRight 638029437976759618993827388934565396480000 _ qq174 qq195 qq79 qq173)
                                                             have qq197 := HeckeWeil.Money.payLeaf 638029437976759618993827388934565396480000 638029437976759618993827388934565396480000 qq108
                                                             have qq198 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq197
                                                             have qq199 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 127605887595351923798765477786913079295999999975000 (Real.log (Real.exp
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq198
                                                             have qq200 := HeckeWeil.Money.payRight _ _ _ qq145 _ (HeckeWeil.Money.payRight _ _ _ qq170 _ qq199)
                                                             have qq203 := HeckeWeil.Money.payLeaf 638029437976759618993827388934565396480000 4422182034616920919246217632705472763002879999133624999999999999999999999999999999999999999999999999999999624305565321457172847782937821767691568116924416 1
                                                             have qq204 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 63802943797675961899382738893456539647999999987500
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 6380294379767596189938273889345653964799999998749999999999999999999999999999999999999999999999999999999999458033550263897262761121250398200638744821760000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ qq194 _ qq203)
                                                             let qq205 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 1276058875953519237987654777869130792960000 qq108
                                                             let qq206 := qq145 + (qq170 + (HeckeWeil.Money.scale 127605887595351923798765477786913079295999999975000 (Real.log (Real.exp
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + qq205))
                                                             have qq207 := HeckeWeil.Money.payLeft _ _ _ qq206 _ (HeckeWeil.Money.payLeft _ _ _ qq184 _ qq204)
                                                             let qq208 := HeckeWeil.Money.scale 638029437976759618993827388934565396480000 1 + qq194
                                                             let qq209 := qq208 + (HeckeWeil.Money.scale 63802943797675961899382738893456539647999999987500
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 6380294379767596189938273889345653964799999998749999999999999999999999999999999999999999999999999999999999458033550263897262761121250398200638744821760000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq184 + qq206
                                                             have qq210 := HeckeWeil.Money.payScale 638029437976759618993827388934565396479999999874999999999999999999999999999999999999999999999999999999999945795060643696028401065205283763914524327936 6931 qq209
                                                               (qq195 + qq206) 1 qq207
                                                             have qq211 := HeckeWeil.Money.payLeaf 6380294379767596189938273889345653964799999998749999999999999999999999999999999999999999999999999999999999458033550263897262761121250398200638744821760000 6380294379767596189938273889345653964799999998749999999999999999999999999999999999999999999999999999999999457950606436960284010652052837639145243279360000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                             have qq212 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 63802943797675961899382738893456539647999999987500
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq211
                                                             have qq213 := HeckeWeil.Money.payLeft _ _ _ qq184 _ (HeckeWeil.Money.payRight _ _ _ qq208 _ qq212)
                                                             let qq214 := qq208 + (HeckeWeil.Money.scale 63802943797675961899382738893456539647999999987500
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 12760588759535192379876547778691307929599999997499999999999999999999999999999999999999999999999999999999998915984156700857546771773303235839783988101120000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq184 + qq206
                                                             have qq215 := HeckeWeil.Money.payScale 638029437976759618993827388934565396479999999874999999999999999999999999999999999999999999999999999999999945795060643696028401065205283763914524327936 10000 qq209 qq214
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq206 _ qq213)
                                                             have qq217 := HeckeWeil.Money.payLeaf 6380294379767596189938273889345653964799999998749999999999999999999999999999999999999999999999999999999999457954434613588144568366015801972752635658240000 6380294379767596189938273889345653964799999998749999999999999999999999999999999999999999999999999999999999458029722087269402203407287433867031352442880000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                             have qq218 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 63802943797675961899382738893456539647999999987500
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq217
                                                             have qq219 := HeckeWeil.Money.payLeft _ _ _ qq184 _ (HeckeWeil.Money.payRight _ _ _ qq208 _ qq218)
                                                             let qq220 := qq208 + (HeckeWeil.Money.scale 63802943797675961899382738893456539647999999987500
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 6380294379767596189938273889345653964799999998749999999999999999999999999999999999999999999999999999999999457954434613588144568366015801972752635658240000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq184 + qq206
                                                             have qq221 := HeckeWeil.Money.payScale 638029437976759618993827388934565396479999999874999999999999999999999999999999999999999999999999999999999945802972208726940220340728743386703135244288 10000 qq220 qq214
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq206 _ qq219)
                                                             have qq222 := HeckeWeil.Money.payLeaf 638029437976759618993827388934565396480000 4422820064054897678865211460094407328399359999133499999999999999999999999999999999999999999999999999999999624306203350895149607401931649156626133513404416 1
                                                             have qq223 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 63802943797675961899382738893456539647999999987500
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 6380294379767596189938273889345653964799999998749999999999999999999999999999999999999999999999999999999999457954434613588144568366015801972752635658240000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ qq194 _ qq222)
                                                             have qq224 := HeckeWeil.Money.payLeft _ _ _ qq206 _ (HeckeWeil.Money.payLeft _ _ _ qq184 _ qq223)
                                                             let qq225 := HeckeWeil.Money.scale 4422820064054897678865211460094407328399359999133499999999999999999999999999999999999999999999999999999999624306841380333126367020925476545560698909884416 1 + qq194
                                                             let qq226 := qq225 + (HeckeWeil.Money.scale 63802943797675961899382738893456539647999999987500
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 6380294379767596189938273889345653964799999998749999999999999999999999999999999999999999999999999999999999457954434613588144568366015801972752635658240000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                             let qq227 := qq226 + qq184
                                                             have qq228 := HeckeWeil.Money.payScale 638029437976759618993827388934565396479999999874999999999999999999999999999999999999999999999999999999999945802972208726940220340728743386703135244288 6932 qq220
                                                               (qq227 + qq206) 1 qq224
                                                             have qq230 := HeckeWeil.Money.payRight _ _ _ qq227 _ (@HeckeWeil.Money.payRight 63802943797675961899382738893456539647999999987500 _ _ qq145 _
                                                               (@HeckeWeil.Money.payRight 63802943797675961899382738893456539647999999987500 _ _ qq170 _
                                                               (@HeckeWeil.Money.payLeft 63802943797675961899382738893456539647999999987500 _ _ qq205 _ qq158)))
                                                             have qq231 := HeckeWeil.Money.payRight _ _ _ qq226 _ (@HeckeWeil.Money.payRight 63802943797675961899382738893456539647999999987500 _ _ qq183 qq76
                                                               (@HeckeWeil.Money.payLeft 63802943797675961899382738893456539647999999987500 qq116 _ qq179 qq76
                                                               (@HeckeWeil.Money.payLeaf 63802943797675961899382738893456539648000000012500 63802943797675961899382738893456539647999999987500 qq76)))
                                                             let qq232 := HeckeWeil.Money.scale 63802943797675961899382738893456539647999999987500 (Real.log (Real.exp
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + qq205
                                                             let qq233 := qq145 + (qq170 + qq232)
                                                             have qq235 := HeckeWeil.Money.payRight _ _ _ qq226 _ (@HeckeWeil.Money.payRight 63802943797675961899382738893456539648000000000000 _ _ qq183 qq76
                                                               (@HeckeWeil.Money.payLeft 63802943797675961899382738893456539648000000000000 qq96 _ qq179 qq76
                                                               (@HeckeWeil.Money.payLeaf 63802943797675961899382738893456539648000000000000 63802943797675961899382738893456539648000000000000 qq76)))
                                                             have qq236 := HeckeWeil.Money.payLeft _ _ _ qq232 _ (@HeckeWeil.Money.payLeft 63802943797675961899382738893456539648000000000000 qq169 _ qq106 qq77
                                                               (@HeckeWeil.Money.payLeaf 0 63802943797675961899382738893456539648000000000000 qq77))
                                                             have qq237 := HeckeWeil.Money.payRight _ _ _ (qq226 + (qq183 + (qq96 + qq179))) _ (HeckeWeil.Money.payRight _ _ _ qq145 _ qq236)
                                                             have qq241 := HeckeWeil.Money.payRight _ _ _ qq226 _ (@HeckeWeil.Money.payRight 625 qq99 _ qq183 qq67 (@HeckeWeil.Money.payRight 625 qq98 qq179 qq96 qq67
                                                               (@HeckeWeil.Money.payRight 625 _ qq125 qq97 qq67 (HeckeWeil.Money.payLeaf 625 625 qq67))))
                                                             let qq242 := qq107 + qq232
                                                             have qq243 := HeckeWeil.Money.payLeft _ _ _ (qq145 + qq242) _ qq241
                                                             have qq244 := HeckeWeil.Money.payLeft _ _ _ qq242 _ (@HeckeWeil.Money.payLeft 625 _ qq102 qq104 qq68 (@HeckeWeil.Money.payRight 625 _ _ _ qq68
                                                               (HeckeWeil.Money.payLeaf 0 625 qq68)))
                                                             let qq245 := qq183 + qq99
                                                             let qq246 := qq226 + qq245
                                                             have qq248 := HeckeWeil.Money.payRight _ _ _ qq246 _ (@HeckeWeil.Money.payRight 638029437976759618993827388934565396480000 _ qq242 qq105 qq108
                                                               (@HeckeWeil.Money.payRight 638029437976759618993827388934565396480000 _ qq232 qq107 qq108
                                                               (@HeckeWeil.Money.payRight 638029437976759618993827388934565396480000 _ qq205 _ qq108 qq198)))
                                                             let qq249 := qq107 + (HeckeWeil.Money.scale 63802943797675961899382738893456539647999999987500 (Real.log (Real.exp
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq109))
                                                             have qq250 := HeckeWeil.Money.payLeft _ _ _ qq249 _ (@HeckeWeil.Money.payRight 638029437976759618993827388934565396480000 qq104 _ qq102 _
                                                               (@HeckeWeil.Money.payRight 638029437976759618993827388934565396480000 qq103 _ _ _
                                                               (@HeckeWeil.Money.payLeaf 638029437976759618993827388934565396480000 638029437976759618993827388934565396480000 _)))
                                                             have qq252 := HeckeWeil.Money.payLeaf 6380294379767596189938273889345653964799999998749999999999999999999999999999999999999999999999999999999999457950606436960284010652052837639145243279360000 3828176627860557713962964333607392378880000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                             have qq253 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 63802943797675961899382738893456539647999999987500
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq252
                                                             have qq254 := HeckeWeil.Money.payLeft _ _ _ qq245 _ (HeckeWeil.Money.payRight _ _ _ qq225 _ qq253)
                                                             let qq255 := qq105 + qq249
                                                             let qq256 := qq225 + (HeckeWeil.Money.scale 63802943797675961899382738893456539647999999987500
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 6380294379767596189938273889345653964799999998749999999999999999999999999999999999999999999999999999999999457950606436960284010652052837639145243279360000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq245
                                                             have qq257 := HeckeWeil.Money.payScale 638029437976759618993827388934565396480000 6 (qq256 + qq255) (qq246 + qq255) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                               (HeckeWeil.Money.payLeft _ _ _ qq255 _ qq254)
                                                             have qq258 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq257 (HeckeWeil.Money.payRight _ _ _ qq246 _ qq250)
                                                             have qq259 := HeckeWeil.Money.payLeft _ _ _ qq249 _ (@HeckeWeil.Money.payRight 638029437976759618993827388934565396480000 qq104 _ qq102 _
                                                               (@HeckeWeil.Money.payLeft 638029437976759618993827388934565396480000 _ _ qq103 _
                                                               (@HeckeWeil.Money.payLeaf 638029437976759618993827388934565396480000 638029437976759618993827388934565396480000 _)))
                                                             have qq264 := fun (qq260 : 0 < qq51) => have qq263 := (fun (qq261 : qq4 ≤ 0) => have qq262 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 99 0 qq4) qq261 :);
                                                               (HeckeWeil.Money.absurdLe _ _ qq262 qq260 :) :); (HeckeWeil.Money.refuteLe _ _ qq263 :)
                                                             have qq267 := HeckeWeil.Money.payLeaf 4422820064054897678865211460094407328399359999133499999999999999999999999999999999999999999999999999999999624306203350895149607401931649156626133513404416 638029437976759618993827388934565396480000 1
                                                             have qq268 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 63802943797675961899382738893456539647999999987500
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 6380294379767596189938273889345653964799999998749999999999999999999999999999999999999999999999999999999999458032274205021309241883262743422769614028800000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ qq194 _ qq267)
                                                             let qq269 := qq102 + (HeckeWeil.Money.scale 1276058875953519237987654777869130792960000 (Real.log qq61) + qq103) + qq249
                                                             have qq270 := HeckeWeil.Money.payLeft _ _ _ qq269 _ (HeckeWeil.Money.payLeft _ _ _ qq245 _ qq268)
                                                             have qq271 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payRight 638029437976759618993827388934565396480000 qq255 _ _ _ qq259) qq270
                                                             have qq272 := HeckeWeil.Money.payLeaf 6380294379767596189938273889345653964799999998749999999999999999999999999999999999999999999999999999999999457950606436960284010652052837639145243279360000 81667768061025231231209905783624370749440000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                             have qq273 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 63802943797675961899382738893456539647999999987500
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq272
                                                             have qq274 := HeckeWeil.Money.payLeft _ _ _ qq245 _ (HeckeWeil.Money.payRight _ _ _ qq225 _ qq273)
                                                             let qq275 := qq256 + qq269
                                                             have qq276 := HeckeWeil.Money.payScale 638029437976759618993827388934565396480000 128 qq275 (qq225 + (HeckeWeil.Money.scale 63802943797675961899382738893456539647999999987500
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 6380294379767596189938273889345653964799999998749999999999999999999999999999999999999999999999999999999999458032274205021309241883262743422769614028800000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq245 + qq269) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq269 _ qq274)
                                                             have qq277 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq271 (HeckeWeil.Money.payNeg _ _ _ _ qq276)
                                                             have qq278 := HeckeWeil.Money.payScale 1875 340282366920938463463374607431768211456
                                                               (HeckeWeil.Money.scale 4422820064054897678865211460094407328399359999133499999999999999999999999999999999999999999999999999999999624306203350895149607401931649156626133513404416 1 + qq194 + (HeckeWeil.Money.scale 63802943797675961899382738893456539647999999987500
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 6380294379767596189938273889345653964799999998749999999999999999999999999999999999999999999999999999999999458032274205021309241883262743422769614028800000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq245 + qq255) qq275 (Real.log qq61 + 1 + -HeckeWeil.Money.scale 128 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) qq277
                                                             have qq279 := HeckeWeil.Money.payRight _ _ _
                                                               (HeckeWeil.Money.scale 4422820064054897678865211460094407328399359999133499999999999999999999999999999999999999999999999999999999624306203350895149607401931649156626133513404416 1) _
                                                               (HeckeWeil.Money.payLeaf 625 1875 qq61)
                                                             have qq280 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 63802943797675961899382738893456539647999999987500
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 6380294379767596189938273889345653964799999998749999999999999999999999999999999999999999999999999999999999458032274205021309241883262743422769614028800000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq279
                                                             have qq281 := HeckeWeil.Money.payLeft _ _ _ qq255 _ (HeckeWeil.Money.payLeft _ _ _ qq245 _ qq280)
                                                             let qq285 := qq94 + (HeckeWeil.Money.scale 63802943797675961899382738893456539647999999987500
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 6380294379767596189938273889345653964799999998749999999999999999999999999999999999999999999999999999999999458032274205021309241883262743422769614028800000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                             have qq286 := HeckeWeil.Money.payRight _ _ _ qq285 _ (@HeckeWeil.Money.payLeft 638029437976759618993827388934565396480000 _ qq183 qq99 _
                                                               (@HeckeWeil.Money.payLeft 638029437976759618993827388934565396480000 _ _ _ _
                                                               (@HeckeWeil.Money.payLeaf 638029437976759618993827388934565396480000 638029437976759618993827388934565396480000 _)))
                                                             let qq287 := HeckeWeil.Money.scale 638029437976759618993827388934565396480000 (Real.log 1) + HeckeWeil.Money.scale 625 qq71 + qq99
                                                             have qq288 := HeckeWeil.Money.payLeaf 6380294379767596189938273889345653964799999998749999999999999999999999999999999999999999999999999999999999458032274205021309241883262743422769614028800000 1276058875953519237987654777869130792960000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                             have qq289 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 63802943797675961899382738893456539647999999987500
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq288
                                                             have qq290 := HeckeWeil.Money.payLeft _ _ _ qq287 _ (HeckeWeil.Money.payRight _ _ _ qq94 _ qq289)
                                                             let qq291 := qq95 + qq287
                                                             have qq292 := HeckeWeil.Money.payScale 638029437976759618993827388934565396480000 2 (qq285 + qq287 + qq255) (qq291 + qq255) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                               (HeckeWeil.Money.payLeft _ _ _ qq255 _ qq290)
                                                             have qq293 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 63802943797675961899382738893456539647999999987500 (Real.log (Real.exp
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _
                                                               (HeckeWeil.Money.payLeft _ _ _ qq109 _ qq191)
                                                             have qq294 := HeckeWeil.Money.payRight _ _ _ qq105 _ (HeckeWeil.Money.payRight _ _ _ qq107 _ qq293)
                                                             have qq295 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq292 (HeckeWeil.Money.payRight _ _ _ qq291 _ qq294)
                                                             have qq301 := fun (qq56 : qq57 = qq58 → qq28 = qq29 → 0 < qq51 → qq4 ≤ qq28 → 0 < qq29)
                                                               (qq59 : qq60 = qq58 → qq57 = qq58 → qq60 ≤ qq61 → 0 < qq51 → HeckeWeil.Money.scale 32 qq4 ≤ qq61)
                                                               (qq62 : qq60 = qq58 → qq57 = qq58 → qq60 ≤ qq61 → 0 < qq51 → HeckeWeil.Money.scale 64 qq4 < qq61) (qq63 : Real.log 1 ≤ HeckeWeil.Money.scale 2 (Real.log
                                                               (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq64 : qq29 ≤ qq4) (qq65 : qq67 ≤ qq68) (qq69 : qq70 = qq71 + qq61)
                                                               (qq72 : qq60 ≤ qq61) (qq73 : qq4 ≤ qq28) (qq74 : qq28 = qq29) (qq75 : qq76 ≤ qq77) (qq78 : HeckeWeil.Money.scale 100000000 qq77 = HeckeWeil.Money.scale 1 qq79) (qq80 : Real.log
                                                               (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ qq76)
                                                               (qq81 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1)
                                                               (qq82 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq83 : Real.log 1 = 0) (qq84 : Real.log (Real.exp
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                               (qq85 : HeckeWeil.Money.scale 1
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
                                                               (qq86 : qq57 = qq58) (qq87 : qq60 = qq58) (qq88 : qq68 = -qq89) (qq90 : qq89 = HeckeWeil.Money.scale 4 qq61) (qq91 : qq67 = -qq70)
                                                               (qq92 : qq71 = HeckeWeil.Money.scale 20 qq76) => have qq118 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq112 _ qq101) qq117
                                                               (HeckeWeil.Money.weakenEq _ _ qq92) :); have qq124 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ qq120) qq123 (@HeckeWeil.Money.flipEq qq67 _ qq91) :);
                                                               have qq134 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq132 (HeckeWeil.Money.payRight _ _ _ qq131 _ qq133) (HeckeWeil.Money.flipEq _ _ qq90) :);
                                                               have qq140 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq131 _ qq136) qq139 (HeckeWeil.Money.weakenEq _ _ qq88) :);
                                                               have qq141 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq118 qq124) (HeckeWeil.Money.stepLL _ _ _ qq134 qq140) :);
                                                               have qq157 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq152 qq156 (@HeckeWeil.Money.flipEq _ _ qq85) :); have qq161 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                               (HeckeWeil.Money.payLeft _ _ _ qq146 _ qq155) qq160 (@HeckeWeil.Money.flipEq _ _ qq84) :); have qq165 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                               (@HeckeWeil.Money.payZero 638029437976759618993827388934565396480000 _) (HeckeWeil.Money.payLeft _ _ _ qq164 _ qq162) (HeckeWeil.Money.flipEq _ _ qq83) :);
                                                               have qq176 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq172 qq175 (@HeckeWeil.Money.weakenEq _ _ qq78) :); have qq188 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq178
                                                               (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq182 qq187) (@HeckeWeil.Money.weakenEq qq70 _ qq69) :); have qq189 := (HeckeWeil.Money.stepLL _ _ _ qq165
                                                               (HeckeWeil.Money.stepLL _ _ _ qq176 qq188) :); have qq190 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq157 qq161) qq189 :);
                                                               have qq216 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq210 qq215 qq82 :); have qq229 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq221 qq228 qq81 :);
                                                               have qq234 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq230 (HeckeWeil.Money.payLeft _ _ _ qq233 _ qq231) qq80 :); have qq238 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                               (HeckeWeil.Money.payLeft _ _ _ qq233 _ qq235) qq237 qq75 :); have qq239 := (HeckeWeil.Money.stepTL _ _ _ qq229 (HeckeWeil.Money.stepLL _ _ _ qq234 qq238) :);
                                                               have qq247 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq243 (HeckeWeil.Money.payRight _ _ _ qq246 _ qq244) qq65 :); have qq296 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                               (HeckeWeil.Money.payLeft _ _ _ qq255 _ qq286) qq295 qq63 :); have qq300 := (fun (qq93 : 0 < qq51) => have qq201 := (HeckeWeil.Money.DB.mulLogP _ _ (qq56 qq86 qq74 qq93 qq73) :);
                                                               have qq202 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq196 (HeckeWeil.Money.payRight _ _ _ qq195 _ qq200) (HeckeWeil.Money.flipEq _ _ qq201) :);
                                                               have qq240 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ qq202 qq216) qq239 :); have qq251 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq248
                                                               (HeckeWeil.Money.payRight _ _ _ qq246 _ qq250) (@HeckeWeil.Money.Bridge.cmpLe _ qq29 qq108 (@HeckeWeil.Money.Bridge.right qq29) _ qq4 _ (HeckeWeil.Money.Bridge.right qq4)
                                                               (qq56 qq86 qq74 qq93 qq73) qq64) :); have qq265 := (HeckeWeil.Money.Bridge.cmpLt _ (HeckeWeil.Money.scale 64 qq4) _ (@HeckeWeil.Money.Bridge.dyadic _ qq4 _
                                                               (HeckeWeil.Money.Bridge.right qq4) 6) _ _ _ (HeckeWeil.Money.Bridge.right qq61) (HeckeWeil.Money.protectCut _ qq264 qq93) (qq62 qq87 qq86 qq72 qq93) :);
                                                               have qq266 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq258 (HeckeWeil.Money.payRight _ _ _ qq256 _ qq259) qq265 :); have qq282 := (HeckeWeil.Money.Bridge.pay _
                                                               (HeckeWeil.Money.scale 32 qq4) _ (@HeckeWeil.Money.Bridge.dyadic _ qq4 _ (HeckeWeil.Money.Bridge.right qq4) 5) _ _ _ (HeckeWeil.Money.Bridge.right qq61)
                                                               (HeckeWeil.Money.protectCut _ qq264 qq93) (qq59 qq87 qq86 qq72 qq93) :); have qq283 := (HeckeWeil.Money.Bridge.tangent _ _ _ (HeckeWeil.Money.Bridge.right qq61) 128 qq282 :);
                                                               have qq284 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq278 qq281 qq283 :); have qq297 := (HeckeWeil.Money.stepTL _ _ _ qq266 (HeckeWeil.Money.stepLL _ _ _ qq284 qq296) :);
                                                               have qq298 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq247 qq251) qq297 :); have qq299 := (HeckeWeil.Money.stepLT _ _ _
                                                               (HeckeWeil.Money.stepLL _ _ _ qq141 qq190) (HeckeWeil.Money.stepTT _ _ _ qq240 qq298) :); (HeckeWeil.Money.crash _ qq299 :) :); (HeckeWeil.Money.refuteLt _ _ qq300 :)
                                                             let qq307 := HeckeWeil.Money.scale 0 qq51
                                                             let qq308 := HeckeWeil.Money.scale 100 qq29 + HeckeWeil.Money.scale 100 qq28
                                                             let qq309 := qq58 + qq307 + qq308
                                                             have qq310 := HeckeWeil.Money.payScale 1 1 qq309 (qq58 + qq57 + qq308) qq51 (@HeckeWeil.Money.payLeft 1 _ _ _ qq51 (@HeckeWeil.Money.payRight 1 _ qq57 qq58 qq51
                                                               (@HeckeWeil.Money.payLeaf 0 1 qq51)))
                                                             have qq311 := HeckeWeil.Money.payScale 1 100 qq309 (HeckeWeil.Money.scale 200 qq4 + qq307 + qq308) qq4 (@HeckeWeil.Money.payLeft 100 _ _ qq308 qq4
                                                               (@HeckeWeil.Money.payLeft 100 qq58 _ qq307 qq4 (@HeckeWeil.Money.payLeaf 100 100 qq4)))
                                                             have qq313 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 100 qq29) _ (HeckeWeil.Money.payLeaf 0 100 qq28)
                                                             have qq314 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 qq4 + qq307) _ qq313
                                                             have qq315 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq28) _ (HeckeWeil.Money.payLeaf 100 100 qq29)
                                                             have qq316 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 qq4 + qq307) _ qq315
                                                             have qq318 := HeckeWeil.Money.payZero 1 (HeckeWeil.Money.scale 200 qq4 + qq307 + (HeckeWeil.Money.scale 200 qq29 + HeckeWeil.Money.scale 0 qq28))
                                                             have qq319 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 qq4) _ (HeckeWeil.Money.payLeaf 0 1 qq51)
                                                             have qq320 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 200 qq29 + HeckeWeil.Money.scale 0 qq28) _ qq319
                                                             have qq326 := fun (qq302 : qq57 = qq58) (qq303 : qq28 = qq29) (qq304 : 0 < qq51) (qq305 : qq4 ≤ qq28) => have qq312 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq310 qq311
                                                               (HeckeWeil.Money.weakenEq _ _ qq302) :); have qq317 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq314 qq316 (HeckeWeil.Money.weakenEq _ _ qq303) :);
                                                               have qq321 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq318 qq320 qq304 :); have qq322 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 100 _ _ _ qq4
                                                               (@HeckeWeil.Money.payLeft 100 qq58 _ qq57 qq4 (@HeckeWeil.Money.payLeaf 100 100 qq4))) (@HeckeWeil.Money.payRight 100 _ qq308 _ qq28 qq313) qq305 :); have qq325 := (fun
                                                               (qq306 : qq29 ≤ 0) => have qq323 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 100 _ _ _ qq29 _ (@HeckeWeil.Money.payRight 100 _ _ _ qq29 qq315)
                                                               (@HeckeWeil.Money.payZero 100 _) qq306) qq322 :); have qq324 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq312 qq317)
                                                               (HeckeWeil.Money.stepTL _ _ _ qq321 qq323) :); (HeckeWeil.Money.crash _ qq324 :) :); (HeckeWeil.Money.refuteLe _ _ qq325 :)
                                                             let qq332 := HeckeWeil.Money.scale 25 qq61
                                                             let qq333 := qq332 + HeckeWeil.Money.scale 0 qq4
                                                             let qq334 := HeckeWeil.Money.scale 17 qq51
                                                             let qq335 := HeckeWeil.Money.scale 25 qq60
                                                             let qq336 := qq334 + qq335
                                                             let qq337 := qq332 + HeckeWeil.Money.scale 2500 qq4
                                                             have qq338 := HeckeWeil.Money.payScale 25 100 (qq333 + qq336) (qq337 + qq336) qq4 (@HeckeWeil.Money.payLeft 2500 _ _ _ qq4 (@HeckeWeil.Money.payRight 2500 _ _ _ qq4
                                                               (@HeckeWeil.Money.payLeaf 0 2500 qq4)))
                                                             let qq340 := HeckeWeil.Money.scale 50 qq60
                                                             let qq341 := qq307 + qq340
                                                             let qq342 := qq333 + qq341
                                                             have qq343 := HeckeWeil.Money.payScale 17 1 qq342 (qq333 + (qq334 + qq340)) qq51 (@HeckeWeil.Money.payRight 17 _ _ qq333 qq51 (@HeckeWeil.Money.payLeft 17 qq307 qq334 _ qq51
                                                               (@HeckeWeil.Money.payLeaf 0 17 qq51)))
                                                             let qq344 := qq332 + HeckeWeil.Money.scale 1700 qq4
                                                             have qq345 := HeckeWeil.Money.payScale 17 100 qq342 (qq344 + qq341) qq4 (@HeckeWeil.Money.payLeft 1700 qq333 _ qq341 qq4 (@HeckeWeil.Money.payRight 1700 _ _ qq332 qq4
                                                               (@HeckeWeil.Money.payLeaf 0 1700 qq4)))
                                                             let qq348 := qq307 + qq335
                                                             let qq349 := qq337 + qq348
                                                             have qq350 := HeckeWeil.Money.payScale 25 32 (qq344 + qq348) qq349 qq4 (@HeckeWeil.Money.payLeft 800 qq344 qq337 _ qq4 (@HeckeWeil.Money.payRight 800 _ _ qq332 qq4
                                                               (@HeckeWeil.Money.payLeaf 1700 800 qq4)))
                                                             have qq352 := HeckeWeil.Money.payLeft _ _ _ qq335 _ (HeckeWeil.Money.payLeaf 0 17 qq51)
                                                             have qq357 := fun (qq327 : qq60 = qq58) (qq328 : qq57 = qq58) (qq329 : qq60 ≤ qq61) (qq330 : 0 < qq51) => have qq339 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq338
                                                               (@HeckeWeil.Money.payRight 25 qq336 _ qq333 qq60 (@HeckeWeil.Money.payRight 25 qq335 _ qq334 qq60 (@HeckeWeil.Money.payLeaf 25 25 qq60))) (HeckeWeil.Money.flipEq _ _ qq327) :);
                                                               have qq346 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq343 qq345 (HeckeWeil.Money.weakenEq _ _ qq328) :); have qq347 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                               (@HeckeWeil.Money.payRight 25 _ qq341 qq344 qq60 (@HeckeWeil.Money.payRight 25 qq335 qq340 qq307 qq60 (@HeckeWeil.Money.payLeaf 25 25 qq60)))
                                                               (@HeckeWeil.Money.payLeft 25 qq344 _ _ qq61 (@HeckeWeil.Money.payLeft 25 qq332 _ _ qq61 (@HeckeWeil.Money.payLeaf 25 25 qq61))) qq329 :);
                                                               have qq353 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payZero 17 qq349) (HeckeWeil.Money.payRight _ _ _ qq337 _ qq352) qq330 :); have qq356 := (fun
                                                               (qq331 : qq61 < HeckeWeil.Money.scale 32 qq4) => have qq351 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 25 qq344 _ _ qq61
                                                               (@HeckeWeil.Money.payLeft 25 qq332 _ _ qq61 (@HeckeWeil.Money.payLeaf 25 25 qq61))) qq350 qq331 :); have qq354 := (HeckeWeil.Money.stepLT _ _ _ qq347
                                                               (HeckeWeil.Money.stepTT _ _ _ qq351 qq353) :); have qq355 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq339 qq346) qq354 :);
                                                               (HeckeWeil.Money.crash _ qq355 :) :); (HeckeWeil.Money.refuteLt _ _ qq356 :)
                                                             let qq363 := HeckeWeil.Money.scale 9 qq51
                                                             let qq364 := qq363 + qq335
                                                             have qq365 := HeckeWeil.Money.payScale 25 100 (qq333 + qq364) (qq337 + qq364) qq4 (@HeckeWeil.Money.payLeft 2500 qq333 qq337 _ qq4 (@HeckeWeil.Money.payRight 2500 _ _ qq332 qq4
                                                               (@HeckeWeil.Money.payLeaf 0 2500 qq4)))
                                                             have qq367 := HeckeWeil.Money.payScale 9 1 qq342 (qq333 + (qq363 + qq340)) qq51 (@HeckeWeil.Money.payRight 9 qq341 _ qq333 qq51 (@HeckeWeil.Money.payLeft 9 qq307 qq363 qq340 qq51
                                                               (@HeckeWeil.Money.payLeaf 0 9 qq51)))
                                                             let qq368 := qq332 + HeckeWeil.Money.scale 900 qq4
                                                             have qq369 := HeckeWeil.Money.payScale 9 100 qq342 (qq368 + qq341) qq4 (@HeckeWeil.Money.payLeft 900 qq333 _ qq341 qq4 (@HeckeWeil.Money.payRight 900 _ _ qq332 qq4
                                                               (@HeckeWeil.Money.payLeaf 0 900 qq4)))
                                                             have qq371 := HeckeWeil.Money.payRight _ _ _ qq307 _ (HeckeWeil.Money.payLeaf 25 25 qq60)
                                                             have qq373 := HeckeWeil.Money.payRight _ _ _ qq332 _ (HeckeWeil.Money.payLeaf 900 1600 qq4)
                                                             have qq374 := HeckeWeil.Money.payScale 25 64 (qq368 + qq348) qq349 qq4 (HeckeWeil.Money.payLeft _ _ _ qq348 _ qq373)
                                                             have qq376 := HeckeWeil.Money.payLeft _ _ _ qq335 _ (HeckeWeil.Money.payLeaf 0 9 qq51)
                                                             have qq381 := fun (qq358 : qq60 = qq58) (qq359 : qq57 = qq58) (qq360 : qq60 ≤ qq61) (qq361 : 0 < qq51) => have qq366 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq365
                                                               (@HeckeWeil.Money.payRight 25 qq364 _ qq333 qq60 (@HeckeWeil.Money.payRight 25 qq335 qq340 qq363 qq60 (@HeckeWeil.Money.payLeaf 25 25 qq60)))
                                                               (HeckeWeil.Money.flipEq _ _ qq358) :); have qq370 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq367 qq369 (HeckeWeil.Money.weakenEq _ _ qq359) :);
                                                               have qq372 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq368 _ qq371) (@HeckeWeil.Money.payLeft 25 qq368 _ qq348 qq61
                                                               (@HeckeWeil.Money.payLeft 25 qq332 _ _ qq61 (@HeckeWeil.Money.payLeaf 25 25 qq61))) qq360 :); have qq377 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payZero 9 qq349)
                                                               (HeckeWeil.Money.payRight _ _ _ qq337 _ qq376) qq361 :); have qq380 := (fun (qq362 : qq61 ≤ HeckeWeil.Money.scale 64 qq4) => have qq375 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                               (@HeckeWeil.Money.payLeft 25 qq368 _ qq348 qq61 (@HeckeWeil.Money.payLeft 25 qq332 _ _ qq61 (@HeckeWeil.Money.payLeaf 25 25 qq61))) qq374 qq362 :);
                                                               have qq378 := (HeckeWeil.Money.stepLT _ _ _ qq372 (HeckeWeil.Money.stepLT _ _ _ qq375 qq377) :); have qq379 := (HeckeWeil.Money.stepLT _ _ _
                                                               (HeckeWeil.Money.stepLL _ _ _ qq366 qq370) qq378 :); (HeckeWeil.Money.crash _ qq379 :) :); (HeckeWeil.Money.refuteLe _ _ qq380 :)
                                                             have qq382 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) (@HeckeWeil.Money.Translate.yes _ _ (@HeckeWeil.Money.Translate.r_le _ qq2 _ qq2
                                                               (HeckeWeil.Money.NormLemma.co Real.exp _ _ qq22) (@HeckeWeil.Money.NormLemma.rr qq2)) (@ParamV.y_big u))
                                                             have qq383 := HeckeWeil.Money.stepTL _ _ _ qq43 (HeckeWeil.Money.flipEq _ _ qq46)
                                                             have qq384 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) qq3 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100)
                                                               (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ qq3 qq3 _ _ (HeckeWeil.Money.NormLemma.rr qq3) (@HeckeWeil.Money.NormLemma.qp_nat 99))
                                                               (@HeckeWeil.Money.NormLemma.rpnat qq3 99))
                                                             have qq385 := HeckeWeil.Money.Translate.r_le _ _ _ _ qq384 (HeckeWeil.Money.NormLemma.rr (ParamV.P u))
                                                             have qq386 := HeckeWeil.Money.Translate.yes _ _ qq385 (@And.left _ _ (@ParamV.P_bounds u))
                                                             have qq387 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 100 qq383) qq386
                                                             have qq388 := HeckeWeil.Money.DB.mulPP _ _ (HeckeWeil.Money.DB.evenPos _ 20 qq382) qq387
                                                             have qq389 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame qq66) qq388
                                                             have qq390 := HeckeWeil.Money.Translate.rdiv 1 (ParamV.P u ^ 4 :)
                                                             have qq391 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (ParamV.P u)) (HeckeWeil.Money.NormLemma.qp_nat 3)
                                                             have qq392 := HeckeWeil.Money.NormLemma.tr _ _ _ qq391 (HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 3)
                                                             have qq393 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (ParamV.P u) 4) qq392
                                                             have qq394 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq393)
                                                             have qq395 := HeckeWeil.Money.NormLemma.ti1' ((ParamV.P u ^ 4)⁻¹ :)
                                                             have qq396 := HeckeWeil.Money.NormLemma.tr _ _ _ qq390 (HeckeWeil.Money.NormLemma.tr _ _ _ qq394 qq395)
                                                             have qq397 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq2) (HeckeWeil.Money.NormLemma.qp_nat 19)
                                                             have qq398 := HeckeWeil.Money.NormLemma.tr _ _ _ qq397 (HeckeWeil.Money.NormLemma.rpnat qq2 19)
                                                             have qq399 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN qq2 20) qq398
                                                             have qq400 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq399 (HeckeWeil.Money.NormLemma.rr (ParamV.P u))
                                                             have qq401 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq400)
                                                             have qq402 := HeckeWeil.Money.NormLemma.tr _ _ _ qq401 (@HeckeWeil.Money.NormLemma.ti1' _)
                                                             have qq403 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rdiv _ _) qq402
                                                             have qq404 := HeckeWeil.Money.Translate.r_lt _ _ _ _ qq396 qq403
                                                             have qq406 := HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.DB.evenPos _ 100 qq383) qq386
                                                             have qq407 := HeckeWeil.Money.DB.logPosLe _ _ qq383 (HeckeWeil.Money.weakenEq _ _ qq46)
                                                             have qq408 := HeckeWeil.Money.Translate.rdiv (Nat.cast 1) ((10 ^ 8 : ℝ) :)
                                                             have qq409 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 7)
                                                             have qq410 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 7
                                                             have qq411 := HeckeWeil.Money.NormLemma.qp_pow 9 0 8 99999999 0 rfl
                                                             have qq412 := HeckeWeil.Money.NormLemma.tr _ _ _ qq409 (HeckeWeil.Money.NormLemma.tr _ _ _ qq410 qq411)
                                                             have qq413 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 8) qq412
                                                             have qq414 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq413) (HeckeWeil.Money.NormLemma.qp_inv 99999999 0)
                                                             have qq415 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq414
                                                             have qq416 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 99999999)
                                                             have qq417 := HeckeWeil.Money.NormLemma.tr _ _ _ qq408 (HeckeWeil.Money.NormLemma.tr _ _ _ qq415 qq416)
                                                             have qq418 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 1 8) qq417
                                                             have qq419 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq23) qq418
                                                             have qq420 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq2) qq419
                                                             have qq421 := HeckeWeil.Money.Translate.yes _ _ qq420 (ParamV.y_small u)
                                                             have qq422 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr qq23)
                                                             have qq423 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
                                                             have qq426 := fun (qq1 : (¬1 / ParamV.P u ^ 4 < 1 / (qq2 ^ 20 * ParamV.P u) :)) => have qq405 := (HeckeWeil.Money.refuteLt _ _ (HeckeWeil.Money.Translate.no _ _ qq404 qq1) :);
                                                               have qq424 := (HeckeWeil.Money.protectCut _ qq301 (HeckeWeil.Money.protectCut _ qq326) (HeckeWeil.Money.protectCut _ qq357) (HeckeWeil.Money.protectCut _ qq381)
                                                               (@HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ _ _ (HeckeWeil.Money.Bridge.dyadic _ _ _ qq5 2) HeckeWeil.Money.DB.onePos qq16) qq48
                                                               (HeckeWeil.Money.DB.logPosLe _ _ qq389 qq405) (HeckeWeil.Money.DB.mulLogP _ _ qq388) qq406 qq407 (HeckeWeil.Money.DB.rpLog _ _ _ qq41 qq42)
                                                               (HeckeWeil.Money.DB.logPosLe _ _ qq382 qq421) (HeckeWeil.Money.DB.rpQ _ 0 99999999 qq422) (@HeckeWeil.Money.DB.logPosLe _ qq2 (@Real.exp_pos _)
                                                               (@HeckeWeil.Money.Translate.yes _ _ (@HeckeWeil.Money.Translate.r_le _ qq2 _ qq2 (HeckeWeil.Money.NormLemma.co Real.exp _ _ qq22) (HeckeWeil.Money.NormLemma.rr qq2))
                                                               (@ParamV.y_big u))) HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower Real.log_one (@Real.log_exp _) qq423 (HeckeWeil.Money.DB.mulScale 99 0 qq4)
                                                               (HeckeWeil.Money.DB.powLog qq3 100) (Real.log_inv (ParamV.P u ^ 4 :)) (HeckeWeil.Money.DB.powLog (ParamV.P u) 4) (Real.log_inv qq66) (HeckeWeil.Money.DB.powLog qq2 20) :);
                                                               (HeckeWeil.Money.badPair _ _ qq49 (HeckeWeil.Money.protectCut _ qq55 qq424) :)
                                                             exact Classical.byContradiction qq426)
  exact gap.not_ge (large.trans ((le_abs_self _).trans small))

end Assembly
end OAI.NumberTheory.ShaFiniteness
