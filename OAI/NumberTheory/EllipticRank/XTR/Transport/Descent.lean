-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.XTR.Transport.Network

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Vertical

open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096
variable {G H : Scale} {κ : HX.Sig G} {C : HX G κ} {κ₂ : HX.Sig H} {E : HX H κ₂}
variable {V : E.Obj} {O : C.Obj} (v : Vertical ledgerD V O)

open ScaleSeq

namespace Plateau
variable {v} {tokens : V.Sector → Prop} (p : Plateau v tokens)

def drop (x : V.Sector × V.Sector) := 1 - v.flow x.1 x.2 / p.F
def coef := (1 + p.F) / p.F

theorem flow_pos : 0 < p.F := by linarith [p.flow_big]
theorem coef_range : 0 ≤ p.coef ∧ p.coef ≤ 3 := by
  have h := p.flow_pos
  unfold coef; constructor
  · positivity
  rw [div_le_iff₀ h]; linarith [p.flow_big]

theorem pay {x} (u : p.Near 5 x) :
    p.drop x ≤ p.coef *
      (p.A * (p.P x.1 - p.P p.h) + p.B * (p.Qfee x.2 - p.Qfee p.l) + 2*rent G) := by
  have h := p.tangent_weak u
  have i : p.drop x = p.coef * (p.volume p.s - p.volume x) := by
    unfold drop coef volume
    change _ = _ * (p.F / _ - _)
    have := p.flow_pos
    field_simp
  rw [i]
  apply mul_le_mul_of_nonneg_left _ p.coef_range.1
  rw [energy,energy] at h
  change p.volume p.s + p.A * p.P p.h + p.B * p.Qfee p.l ≤ _ at h
  linarith only [h]

variable {T : Scale} (lo : QS 100 ≤ T) (hi : T ≤ QS 509999900)
include lo hi

set_option maxHeartbeats 4000000 in
theorem budget :
    T ≤ G ∧ T.Tiny (rent G).val ∧ T.Mod p.A.val ∧ T.Mod p.B.val := by
  have c := v.coarse
  have a := p.Ar; have b := p.Br
  unfold fineRate at a b
  have k := rent_dust c
  unfold ledgerD at c
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Scale.R.val (rent G)
   let q3 := Scale.R.val (A p)
   let q4 := Scale.R.val (B p)
   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
   let q8 := Q 0
   let q9 := q8 - Scale.R.val (Scale.res G q8)
   let q10 := @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (Scale.res G q8)) (@Scale.R.val G 100)
   have q11 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 3)
   let q12 := Tropic.Step.cost q7 (Scale.v (QS 100))
   let q13 := Tropic.Step.one q7
   let q14 := Tropic.Op.inv q7 100
   have q15 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q16 := Scale.v (QS 510000000)
   let q17 := Tropic.Step.cost q7 q16
   let q18 := Tropic.Step.cost q7 (Scale.v T)
   let q19 := Tropic.Step.cost q7 (Scale.v (QS 509999900))
   let q20 := @Tropic.Basis.mk q7 (nat_lit 411) (@Tropic.fork q7 (nat_lit 14) (@Tropic.fork q7 (nat_lit 6) (@Tropic.fork q7 (nat_lit 2) (@Tropic.fork q7 (nat_lit 0) (fun h => q10) (@Tropic.fork q7 (nat_lit 1) (fun h => Scale.R.val
     (Scale.res G q8)) (fun (h : ℕ) => @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 5) (Scale.R.val (Scale.res G q8 / 100))))) (@Tropic.fork q7 (nat_lit 4) (@Tropic.fork q7 (nat_lit 3)
     (fun (h : ℕ) => @Tropic.Op.sub q7 q4 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 5) (Scale.R.val (Scale.res G q8 / 100)))) (fun h => q4)) (Tropic.fork q7 5 (fun h => q9) fun h =>
     q8))) (Tropic.fork q7 10 (Tropic.fork q7 8 (Tropic.fork q7 7 (fun h => q12) fun h => q13) (Tropic.fork q7 9 (fun h => Scale.v (QS 100)) fun h => Tropic.Step.cost q7 q8)) (Tropic.fork q7 12 (Tropic.fork q7 11 (fun h => Q 100) fun h =>
     q14) (Tropic.fork q7 13 (fun h => 2) fun h => Tropic.Op.sub q7 2 (Scale.v (QS 100)))))) (@Tropic.fork q7 (nat_lit 22) (@Tropic.fork q7 (nat_lit 18) (@Tropic.fork q7 (nat_lit 16) (@Tropic.fork q7 (nat_lit 15) (fun (h : ℕ) =>
     @Tropic.Op.sub q7 q3 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 5) (Scale.R.val (Scale.res G q8 / 100)))) (fun h => q3)) (Tropic.fork q7 17 (fun h => q17) fun h => q16))
     (Tropic.fork q7 20 (Tropic.fork q7 19 (fun h => Tropic.Step.cost q7 (Q 510000000)) fun h => Q 510000000) (Tropic.fork q7 21 (fun h => Tropic.Step.cost q7 (Q 100)) fun h => Q 509999900))) (Tropic.fork q7 26 (Tropic.fork q7 24
     (Tropic.fork q7 23 (fun h => Tropic.Step.cost q7 (Q 509999900)) fun h => Tropic.Op.sub q7 2 q16) (Tropic.fork q7 25 (fun h => q18) fun h => Scale.v T)) (Tropic.fork q7 28 (Tropic.fork q7 27 (fun h => q2) fun h => Tropic.Op.sub q7 2
     (Scale.v T)) (Tropic.fork q7 29 (fun h => q19) fun h => Scale.v (QS 509999900))))))
   have q21 := Tropic.spot_intro q7 q20 1 (Scale.R.val (Scale.res G q8)) 411 rfl rfl
   have q22 := Tropic.Op.divRow q7 (Scale.R.val (Scale.res G q8)) 100
   have q23 := Tropic.Op.flipMul q7 (Scale.R.val (Scale.res G q8)) q14 q10 q22
   have q24 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q7 100)
   have q25 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q7 q20 0 q10 411 rfl rfl) _ _ q21 _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q23 q24)
   have q26 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q7 q20 _ _ (@Tropic.spot_intro q7 q20 2 _ 411 rfl rfl) q10 _ (Tropic.spot_intro q7 q20 0 q10 411 rfl rfl) 1 5 (@Tropic.Op.scaleMul q7 _ q10 _ 1 5 rfl (@Tropic.Op.castRow q7 5)))
   have q27 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q25) _ (Tropic.Lin.rzTimes _ _ _ q26 20)
   have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q7 q20 _ (@Tropic.Lin.radd q7 q20 _ _ (@Tropic.spot_intro q7 q20 3 _ 411 rfl rfl) _ _ (@Tropic.spot_intro q7 q20 2 _ 411 rfl rfl) q4 _ (@Tropic.spot_intro q7 q20 4 q4 411 rfl rfl)
     (@Tropic.Op.subRow q7 q4 _)) 20) _ (@Tropic.Lin.rzNeg q7 q20 _ (@Tropic.Lin.radd q7 q20 q9 _ (@Tropic.spot_intro q7 q20 5 q9 411 rfl rfl) _ _ q21 q8 _ (@Tropic.spot_intro q7 q20 6 q8 411 rfl rfl) (@Tropic.Op.subRow q7 q8 _)))
   have q29 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzPlus _ _ _ q27 _ q28)
   have q30 := Tropic.spot_intro q7 q20 3 (@Tropic.Op.sub q7 q4 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 5) (Scale.R.val (Scale.res G q8 / 100)))) 411 rfl rfl
   have q31 := @Iff.mp (q4 ≤ Scale.R.val (5 * (Scale.res G q8 / 100))) (@Tropic.Good q7 true true (@Tropic.Op.sub q7 q4 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 5) (Scale.R.val
     (Scale.res G q8 / 100))))) (@Tropic.Op.leSub q7 q4 _) (@Iff.mp _ _ (@RTrop.le G _ _) (@And.right _ _ b))
   have q32 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 3))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q30 q31) 20
   let q34 := Tropic.Step.two q7
   have q37 := Tropic.spot_intro q7 q20 20 (Q 510000000) 411 rfl rfl
   have q38 := @Nat.le_of_ble_eq_true (Nat.succ 509999900) 510000000 rfl
   have q39 := @Iff.mp _ (¬Tropic.Cmp q7 (Q 509999900) (Q 510000000) q13) (@Iff.refl _) (Q_gap q38)
   have q40 := Tropic.Step.cmp_link q7 q16 (Q 510000000) q13 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q39)
   have q42 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q20 8 q13 411 rfl rfl)
   have q43 := Tropic.Mag.ofUnit _ _ (Q 509999900) _ (Tropic.Mag.negUnit _ _ _ q42)
   have q48 := Tropic.Mag.ofUnit _ _ (Q 509999900) _ q42
   have q50 := fun (q41 : Tropic.Cmp q7 q34 (Tropic.Step.cost q7 (Q 510000000)) q13) => have q44 := (Tropic.Mag.plus _ _ _ _ q43 _ (@Tropic.Mag.weak q7 q20 _ q34 _ _ (@Tropic.spot_intro q7 q20 19 _ 411 rfl rfl) q13 _
     (Tropic.spot_intro q7 q20 8 q13 411 rfl rfl) q41 (@Tropic.Step.cmp_link q7 q34 _ _ (@Tropic.Step.cost_lb q7 _) (Tropic.Step.cmp_z _ _ _ _ q39)) (@Tropic.Mag.twoMark q7 _)) :); have q45 := (Tropic.Mag.forceMark _ _ _ _ _
     (@Tropic.spot_intro q7 q20 19 _ 411 rfl rfl) _ q44 (@Tropic.checked q7 q20 _ 411 rfl rfl) :); have q46 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q20 19 _ 411 rfl rfl) q45 :); have q47 := (Tropic.Mag.plus _ _ _ _ q46 _
     (@Tropic.Mag.weak q7 q20 _ q34 _ _ q37 _ _ (@Tropic.spot_intro q7 q20 19 _ 411 rfl rfl) (@Tropic.Step.cost_lb q7 _) (Tropic.Step.cmp_z _ _ _ _ q39) (@Tropic.Mag.twoMark q7 _)) :); have q49 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q7 q20 8 q13 411 rfl rfl) _ _ q37 q39 q40 _ (Tropic.Mag.plus _ _ _ _ q48 _ q47) (@Tropic.checked q7 q20 _ 411 rfl rfl) :); (Tropic.Mag.finish _ _ q49 :)
   have q51 := Tropic.spot_intro q7 q20 19 (Tropic.Step.cost q7 (Q 510000000)) 411 rfl rfl
   have q52 := Tropic.Step.cmp_link _ q34 _ _ (Tropic.Step.cost_lb q7 (Q 510000000)) (Tropic.Step.cmp_z _ _ _ _ q39)
   let q53 := Tropic.Mag.join q7 (Q 509999900) (Scale.v G)
   have q54 := Tropic.Mag.weak _ _ _ q34 _ _ q51 _ _ q37 (Tropic.Step.cost_ub _ _ q50) q52 (Tropic.Mag.twoMark q7 q53)
   have q55 := Tropic.Mag.ofUnit _ _ q53 _ (Tropic.Mag.negUnit _ _ _ q42)
   have q57 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q7 q20 _ (@Tropic.Lin.rzNeg q7 q20 _ (@Tropic.Lin.rscale q7 q20 q14 _ (Tropic.spot_intro q7 q20 12 q14 411 rfl rfl) q13 _
     (Tropic.spot_intro q7 q20 8 q13 411 rfl rfl) 100 1 q24)) 2) _ (@Tropic.Lin.rzPlus q7 q20 _ (@Tropic.Lin.rscale q7 q20 _ _ (@Tropic.spot_intro q7 q20 13 _ 411 rfl rfl) q13 _ (Tropic.spot_intro q7 q20 8 q13 411 rfl rfl) 1 2
     (@Tropic.Op.castRow q7 2)) _ (@Tropic.Lin.radd q7 q20 _ _ (@Tropic.spot_intro q7 q20 24 _ 411 rfl rfl) q16 _ (Tropic.spot_intro q7 q20 18 q16 411 rfl rfl) _ _ (@Tropic.spot_intro q7 q20 13 _ 411 rfl rfl) (@Tropic.Op.subRow q7 _ q16)))
   have q59 := Tropic.spot_intro q7 q20 24 (Tropic.Op.sub q7 2 q16) 411 rfl rfl
   have q60 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 2 q16)) (Tropic.Op.leSub q7 2 q16) (Scale.two_le (QS 510000000))
   have q64 := fun (q56 : ¬Tropic.Promo q7 true q14 q16) => have q58 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q20 18 q16 411 rfl rfl) q56 :); have q61 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 411 18))) q58 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 24))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q59 q60) :); have q62 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q14 _ q57) _ q61 :);
     (Tropic.Lin.finish q7 q20 true q14 true (Tropic.Pack.spot (Nat.pow 411 12)) (Tropic.spot_intro q7 q20 12 q14 411 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
        (Tropic.Pack.spot (Nat.pow 411 12)) 100) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 411 8)) 1)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 411 13)) 1)
        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 411 8)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 24)) (Tropic.Pack.spot (Nat.pow 411 18))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 411 13)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 24))))) q62 199 (@Tropic.checked q7 q20 _ 411 rfl rfl)
        (Tropic.Op.scalePos _ _ _ _ q24) :)
   have q65 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q64)
   have q68 := fun (q66 : Tropic.Good q7 false false q14) => Tropic.Op.scalePos _ _ _ _ q24 (Tropic.Step.of_zero _ _ true q66)
   have q69 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q7 q53)
   have q70 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q20 18 q16 411 rfl rfl) _ _ (Tropic.spot_intro q7 q20 8 q13 411 rfl rfl) c (Tropic.Step.cmp_link _ q34 _ _ q65 q68) q69
   have q74 := fun (q72 : Tropic.Good q7 false false q17) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q72)
   have q82 := fun (q71 : Tropic.Cmp q7 q34 q17 q13) => have q75 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q20 17 q17 411 rfl rfl) _ _ (Tropic.spot_intro q7 q20 8 q13 411 rfl rfl) q71 q74 (Tropic.Mag.twoMark q7
     (Q 509999900)) :); have q76 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q20 17 q17 411 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q43 _ q75) (@Tropic.checked q7 q20 _ 411 rfl rfl) :);
     have q77 := (Tropic.Mag.weak _ _ _ _ _ _ q37 _ _ (Tropic.spot_intro q7 q20 8 q13 411 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q39) q76 :); have q78 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.weak q7 q20 _ q34 _ _ q51 _ _ q37 (Tropic.Step.cost_ub _ _ q50) q52 (@Tropic.Mag.twoMark q7 _)) _ q77 :); have q79 := (Tropic.Mag.forceMark _ _ _ _ _ q51 _ (Tropic.Mag.plus _ _ _ _ q43 _ q78)
     (@Tropic.checked q7 q20 _ 411 rfl rfl) :); have q80 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q51 q79) _ (@Tropic.Mag.weak q7 q20 _ q34 _ _ q37 _ _ q51 (Tropic.Step.cost_lb q7 (Q 510000000))
     (Tropic.Step.cmp_z _ _ _ _ q39) (Tropic.Mag.twoMark q7 (Q 509999900))) :); have q81 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q20 8 q13 411 rfl rfl) _ _ q37 q39 q40 _ (Tropic.Mag.plus _ _ _ _ q48 _ q80)
     (@Tropic.checked q7 q20 _ 411 rfl rfl) :); (Tropic.Mag.finish _ _ q81 :)
   have q83 := Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q7 q20 17 q17 411 rfl rfl) _ _ (Tropic.spot_intro q7 q20 18 q16 411 rfl rfl) (Tropic.Step.cost_ub _ _ q82) q74 (Tropic.Mag.twoMark q7 q53)
   have q84 := Tropic.Mag.plus _ _ _ _ q55 _ (Tropic.Mag.plus _ _ _ _ q70 _ q83)
   have q85 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q20 17 q17 411 rfl rfl) _ q84 (@Tropic.checked q7 q20 _ 411 rfl rfl)
   have q86 := Tropic.Mag.weak _ _ _ _ _ _ q37 _ _ (Tropic.spot_intro q7 q20 8 q13 411 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q39) q85
   have q87 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q20 _ _ (@Tropic.Mag.negUnit q7 q20 _ (@Tropic.Mag.ofOne q7 q20 _ (Tropic.spot_intro q7 q20 8 q13 411 rfl rfl)))) _ (Tropic.Mag.plus _ _ _ _ q54 _ q86)
   have q88 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q7 q20 19 _ 411 rfl rfl) _ q87 (@Tropic.checked q7 q20 _ 411 rfl rfl)
   have q89 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q20 19 _ 411 rfl rfl) q88
   have q90 := Tropic.Mag.plus _ _ _ _ q89 _ (@Tropic.Mag.weak q7 q20 q53 q34 _ _ q37 _ _ q51 (Tropic.Step.cost_lb q7 (Q 510000000)) (Tropic.Step.cmp_z _ _ _ _ q39) (Tropic.Mag.twoMark q7 q53))
   have q91 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q20 _ _ (@Tropic.Mag.ofOne q7 q20 _ (Tropic.spot_intro q7 q20 8 q13 411 rfl rfl))) _ q90
   have q92 := Tropic.checked q7 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 20)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 8)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 19))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 19)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 20))))))) 411 rfl rfl
   have q93 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q20 8 q13 411 rfl rfl) _ _ q37 q39 q40 _ q91 q92
   have q94 := Tropic.spot_intro q7 q20 26 (Scale.v T) 411 rfl rfl
   have q97 := Q_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 100 rfl)
   have q98 := @Iff.mp _ (¬Tropic.Cmp q7 q8 (Q 100) q13) (@Iff.refl _) q97
   have q99 := Tropic.Mag.ofUnit _ _ q34 _ (Tropic.Mag.negUnit _ _ _ q42)
   have q102 := fun (q100 : Tropic.Good q7 false false q12) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q100)
   have q106 := @Iff.mp _ (¬Tropic.Cmp q7 q34 (Q 100) q13) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have q107 := Tropic.checked q7 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 8)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 411 11))))) 411 rfl rfl
   have q109 := fun (q96 : Tropic.Cmp q7 q34 q12 q13) => have q103 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q20 7 q12 411 rfl rfl) _ _ (Tropic.spot_intro q7 q20 8 q13 411 rfl rfl) q96 q102 (Tropic.Mag.rootMark q7 q34) :);
     have q104 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q20 7 q12 411 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q99 _ q103) (@Tropic.checked q7 q20 _ 411 rfl rfl) :); have q105 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q7 q20 11 (Q 100) 411 rfl rfl) _ _ (Tropic.spot_intro q7 q20 8 q13 411 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q98) q104 :); have q108 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q7 q20 8 q13 411 rfl rfl) _ _ (Tropic.spot_intro q7 q20 11 (Q 100) 411 rfl rfl) q106 q40 _ q105 q107 :); (Tropic.Mag.finish _ _ q108 :)
   have q110 := Tropic.spot_intro q7 q20 9 (Scale.v (QS 100)) 411 rfl rfl
   have q112 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q7 q20 _ (@Tropic.Lin.rzNeg q7 q20 _ (@Tropic.Lin.rscale q7 q20 q14 _ (Tropic.spot_intro q7 q20 12 q14 411 rfl rfl) q13 _
     (Tropic.spot_intro q7 q20 8 q13 411 rfl rfl) 100 1 q24)) 2) _ (@Tropic.Lin.rzPlus q7 q20 _ (@Tropic.Lin.rscale q7 q20 _ _ (@Tropic.spot_intro q7 q20 13 _ 411 rfl rfl) q13 _ (Tropic.spot_intro q7 q20 8 q13 411 rfl rfl) 1 2
     (@Tropic.Op.castRow q7 2)) _ (@Tropic.Lin.radd q7 q20 _ _ (@Tropic.spot_intro q7 q20 14 _ 411 rfl rfl) _ _ q110 _ _ (@Tropic.spot_intro q7 q20 13 _ 411 rfl rfl) (@Tropic.Op.subRow q7 _ _)))
   have q113 := Tropic.spot_intro q7 q20 14 (Tropic.Op.sub q7 2 (Scale.v (QS 100))) 411 rfl rfl
   have q114 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 2 (Scale.v (QS 100)))) (Tropic.Op.leSub q7 2 (Scale.v (QS 100))) (Scale.two_le (QS 100))
   have q118 := fun (q111 : ¬Tropic.Promo q7 true q14 (Scale.v (QS 100))) => have q115 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 9))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q110 q111) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 411 14))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q113 q114) :); have q116 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q14 _ q112) _ q115 :);
     (Tropic.Lin.finish q7 q20 true q14 true (Tropic.Pack.spot (Nat.pow 411 12)) (Tropic.spot_intro q7 q20 12 q14 411 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
        (Tropic.Pack.spot (Nat.pow 411 12)) 100) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 411 8)) 1)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 411 13)) 1)
        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 411 8)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 14)) (Tropic.Pack.spot (Nat.pow 411 9))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 411 13)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 14))))) q116 199 (@Tropic.checked q7 q20 _ 411 rfl rfl)
        (Tropic.Op.scalePos _ _ _ _ q24) :)
   have q119 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q118)
   have q122 := fun (q120 : Tropic.Good q7 false false q18) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q120)
   have q126 := Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q7 q20 7 q12 411 rfl rfl) _ _ q110 (Tropic.Step.cost_ub _ _ q109) q102 (Tropic.Mag.rootMark q7 q34)
   have q132 := fun (q95 : Tropic.Cmp q7 q34 q18 q13) => have q123 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q20 25 q18 411 rfl rfl) _ _ (Tropic.spot_intro q7 q20 8 q13 411 rfl rfl) q95 q122 (Tropic.Mag.rootMark q7 q34) :);
     have q124 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q20 25 q18 411 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q99 _ q123) (@Tropic.checked q7 q20 _ 411 rfl rfl) :); have q125 := (Tropic.Mag.weak _ _ _ _ _ _ q110 _ _
     (Tropic.spot_intro q7 q20 8 q13 411 rfl rfl) lo (Tropic.Step.cmp_link _ q34 _ _ q119 q68) q124 :); have q127 := (Tropic.Mag.plus _ _ _ _ q99 _ (Tropic.Mag.plus _ _ _ _ q125 _ q126) :); have q128 := (Tropic.Mag.forceMark _ _ _ _ _
     (Tropic.spot_intro q7 q20 7 q12 411 rfl rfl) _ q127 (@Tropic.checked q7 q20 _ 411 rfl rfl) :); have q129 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q7 q20 7 q12 411 rfl rfl) q128 :); have q130 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.ofUnit _ _ q34 _ q42) _ q129 :); have q131 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q20 8 q13 411 rfl rfl) _ _ (Tropic.spot_intro q7 q20 7 q12 411 rfl rfl) q109 q40 _ q130
     (@Tropic.checked q7 q20 _ 411 rfl rfl) :); (Tropic.Mag.finish _ _ q131 :)
   have q133 := Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q7 q20 25 q18 411 rfl rfl) _ _ q94 (Tropic.Step.cost_ub _ _ q132) q122 (Tropic.Mag.twoMark q7 q53)
   have q135 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q7 q20 _ (@Tropic.Lin.rzNeg q7 q20 _ (@Tropic.Lin.rscale q7 q20 q14 _ (Tropic.spot_intro q7 q20 12 q14 411 rfl rfl) q13 _
     (Tropic.spot_intro q7 q20 8 q13 411 rfl rfl) 100 1 q24)) 2) _ (@Tropic.Lin.rzPlus q7 q20 _ (@Tropic.Lin.rscale q7 q20 _ _ (@Tropic.spot_intro q7 q20 13 _ 411 rfl rfl) q13 _ (Tropic.spot_intro q7 q20 8 q13 411 rfl rfl) 1 2
     (@Tropic.Op.castRow q7 2)) _ (@Tropic.Lin.radd q7 q20 _ _ (@Tropic.spot_intro q7 q20 28 _ 411 rfl rfl) _ _ q94 _ _ (@Tropic.spot_intro q7 q20 13 _ 411 rfl rfl) (@Tropic.Op.subRow q7 _ _)))
   have q136 := Tropic.spot_intro q7 q20 28 (Tropic.Op.sub q7 2 (Scale.v T)) 411 rfl rfl
   have q137 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 2 (Scale.v T))) (Tropic.Op.leSub q7 2 (Scale.v T)) (Scale.two_le T)
   have q141 := fun (q134 : ¬Tropic.Promo q7 true q14 (Scale.v T)) => have q138 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 26))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q94 q134) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 411 28))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q136 q137) :); have q139 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q14 _ q135) _ q138 :);
     (Tropic.Lin.finish q7 q20 true q14 true (Tropic.Pack.spot (Nat.pow 411 12)) (Tropic.spot_intro q7 q20 12 q14 411 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
        (Tropic.Pack.spot (Nat.pow 411 12)) 100) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 411 8)) 1)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 411 13)) 1)
        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 411 8)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 28)) (Tropic.Pack.spot (Nat.pow 411 26))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 411 13)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 28))))) q139 199 (@Tropic.checked q7 q20 _ 411 rfl rfl)
        (Tropic.Op.scalePos _ _ _ _ q24) :)
   have q142 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q141)
   have q143 := Tropic.spot_intro q7 q20 30 (Scale.v (QS 509999900)) 411 rfl rfl
   have q145 := Tropic.spot_intro q7 q20 22 (Q 509999900) 411 rfl rfl
   have q146 := @Nat.le_of_ble_eq_true (Nat.succ 100) 509999900 rfl
   have q147 := @Iff.mp _ (¬Tropic.Cmp q7 (Q 100) (Q 509999900) q13) (@Iff.refl _) (Q_gap q146)
   have q148 := Tropic.Mag.ofUnit _ _ (Q 100) _ (Tropic.Mag.negUnit _ _ _ q42)
   have q151 := fun (q149 : Tropic.Good q7 false false q19) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q149)
   have q155 := Tropic.checked q7 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 22)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 8)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 411 22))))) 411 rfl rfl
   have q157 := fun (q144 : Tropic.Cmp q7 q34 q19 q13) => have q152 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q20 29 q19 411 rfl rfl) _ _ (Tropic.spot_intro q7 q20 8 q13 411 rfl rfl) q144 q151 (Tropic.Mag.twoMark q7 (Q 100)) :);
     have q153 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q20 29 q19 411 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q148 _ q152) (@Tropic.checked q7 q20 _ 411 rfl rfl) :); have q154 := (Tropic.Mag.weak _ _ _ _ _ _ q145 _ _
     (Tropic.spot_intro q7 q20 8 q13 411 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q147) q153 :); have q156 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q7 q20 8 q13 411 rfl rfl) _ _ q145 q147 q40 _ q154 q155 :); (Tropic.Mag.finish _ _ q156 :)
   have q158 := Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q7 q20 29 q19 411 rfl rfl) _ _ q143 (Tropic.Step.cost_ub _ _ q157) q151 (Tropic.Mag.twoMark q7 q53)
   have q159 := Tropic.Step.cmp_link _ q34 _ _ (Tropic.Step.cost_ub _ _ q157) q151
   have q160 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q7 q53)
   have q161 := Tropic.Mag.weak _ _ _ _ _ _ q143 _ _ (Tropic.spot_intro q7 q20 8 q13 411 rfl rfl) (@And.left _ _ (@QS_cmp _)) q159 q160
   have q162 := Tropic.Mag.plus _ _ _ _ q55 _ (Tropic.Mag.plus _ _ _ _ q158 _ q161)
   have q163 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q20 29 q19 411 rfl rfl) _ q162 (@Tropic.checked q7 q20 _ 411 rfl rfl)
   have q164 := Tropic.Mag.weak _ _ _ _ _ _ q94 _ _ (Tropic.spot_intro q7 q20 8 q13 411 rfl rfl) hi (Tropic.Step.cmp_link _ q34 _ _ q142 q68) q163
   have q165 := Tropic.Mag.plus _ _ _ _ q55 _ (Tropic.Mag.plus _ _ _ _ q133 _ q164)
   have q166 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q20 25 q18 411 rfl rfl) _ q165 (@Tropic.checked q7 q20 _ 411 rfl rfl)
   have q167 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q7 q20 25 q18 411 rfl rfl) q166
   have q168 := Tropic.Mag.weak _ _ _ q34 _ _ q94 _ _ (Tropic.spot_intro q7 q20 25 q18 411 rfl rfl) (Tropic.Step.cost_lb q7 (Scale.v T)) (Tropic.Step.cmp_link _ q34 _ _ q142 q68) (Tropic.Mag.twoMark q7 q53)
   have q169 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q53 _ q42) _ (Tropic.Mag.plus _ _ _ _ q167 _ q168)
   have q172 := fun (q36 : ¬Tropic.Cmp q7 (Scale.v G) (Scale.v T) q13) => have q170 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q20 8 q13 411 rfl rfl) _ _ q94 q36 q40 _ q169 (@Tropic.checked q7 q20 _ 411 rfl rfl) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q93 q170) :)
   have q174 := Tropic.Mag.ofUnit _ _ (Scale.v (QS 509999900)) _ (Tropic.Mag.negUnit _ _ _ q42)
   have q175 := Tropic.Mag.plus _ _ _ _ q174 _ (@Tropic.Mag.plus q7 q20 _ _ (@Tropic.Mag.weak q7 q20 _ q34 q18 _ (Tropic.spot_intro q7 q20 25 q18 411 rfl rfl) _ _ q94 (Tropic.Step.cost_ub _ _ q132) q122 (@Tropic.Mag.twoMark q7 _)) _
     (@Tropic.Mag.weak q7 q20 _ _ _ _ q94 q13 _ (Tropic.spot_intro q7 q20 8 q13 411 rfl rfl) hi (Tropic.Step.cmp_link _ q34 _ _ q142 q68) (@Tropic.Mag.rootMark q7 _)))
   have q176 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q20 25 q18 411 rfl rfl) _ q175 (@Tropic.checked q7 q20 _ 411 rfl rfl)
   have q179 := fun (q173 : Tropic.Cmp q7 (Scale.v T) q13 q2) => have q177 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q20 8 q13 411 rfl rfl) _ _ (Tropic.spot_intro q7 q20 27 q2 411 rfl rfl) q173 q40 q176 :);
     have q178 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q20 27 q2 411 rfl rfl) _ _ (Tropic.spot_intro q7 q20 8 q13 411 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) k) (Tropic.Step.cmp_link _ _ _ _ q173 q40) _ q177
     (@Tropic.checked q7 q20 _ 411 rfl rfl) :); (Tropic.Mag.finish _ _ q178 :)
   have q180 := @Iff.mpr _ (¬Tropic.Cmp q7 (Scale.v T) q13 q2) (Iff.refl (¬Grow (Scale.v T) 1 q2)) q179
   have q184 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q53 q8) (Q 100))
   have q185 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q184)
   have q186 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q20 18 q16 411 rfl rfl) _ _ (Tropic.spot_intro q7 q20 8 q13 411 rfl rfl) c (Tropic.Step.cmp_link _ q34 _ _ q65 q68) (Tropic.Mag.rightMark _ _ _ _ q185)
   have q187 := Tropic.Mag.plus _ _ _ _ q186 _ (@Tropic.Mag.weak q7 q20 _ q34 q17 _ (Tropic.spot_intro q7 q20 17 q17 411 rfl rfl) q16 _ (Tropic.spot_intro q7 q20 18 q16 411 rfl rfl) (Tropic.Step.cost_ub _ _ q82) q74
     (@Tropic.Mag.twoMark q7 _))
   have q188 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q20 _ _ (Tropic.Mag.negUnit _ _ _ q42)) _ q187
   have q189 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q20 17 q17 411 rfl rfl) _ q188 (@Tropic.checked q7 q20 _ 411 rfl rfl)
   have q190 := Tropic.Mag.weak _ _ _ _ _ _ q37 _ _ (Tropic.spot_intro q7 q20 8 q13 411 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q39) q189
   have q191 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 q20 _ q34 _ _ q51 _ _ q37 (Tropic.Step.cost_ub _ _ q50) q52 (@Tropic.Mag.twoMark q7 _)) _ q190
   have q192 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q20 _ _ (Tropic.Mag.negUnit _ _ _ q42)) _ q191
   have q193 := Tropic.Mag.forceMark _ _ _ _ _ q51 _ q192 (@Tropic.checked q7 q20 _ 411 rfl rfl)
   have q194 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q51 q193) _ (@Tropic.Mag.weak q7 q20 _ q34 _ _ q37 _ _ q51 (Tropic.Step.cost_lb q7 (Q 510000000)) (Tropic.Step.cmp_z _ _ _ _ q39) (@Tropic.Mag.twoMark q7 _))
   have q195 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q20 _ _ q42) _ q194
   have q196 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q20 8 q13 411 rfl rfl) _ _ q37 q39 q40 _ q195 q92
   have q197 := Tropic.spot_intro q7 q20 10 (Tropic.Step.cost q7 q8) 411 rfl rfl
   have q200 := fun (q198 : Tropic.Good q7 false false q8) => @Iff.mp (0 < q8) (¬Tropic.Good q7 true true q8) (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q8) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q7 q8 true q198)
   have q201 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q53 q8) (Q 100))
   have q202 := Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q7 q20 6 q8 411 rfl rfl) _ _ q197 (Tropic.Step.cost_lb q7 q8) q200 q201
   have q203 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q20 _ q8 _ (@Tropic.spot_intro q7 q20 10 _ 411 rfl rfl) (@Tropic.Mag.rightMark q7 _ q53 q8 (Tropic.Mag.leftMark _ _ _ _ q184))) _ q202
   have q204 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q20 _ _ q42) _ q203
   have q206 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q20 _ _ q42) _ (@Tropic.Mag.plus q7 q20 _ _ (@Tropic.Mag.marked q7 q20 _ _ _ (@Tropic.spot_intro q7 q20 21 _ 411 rfl rfl) (@Tropic.Mag.rightMark q7 _ _ _ q184)) _
     (@Tropic.Mag.weak q7 q20 _ q34 _ _ (Tropic.spot_intro q7 q20 11 (Q 100) 411 rfl rfl) _ _ (@Tropic.spot_intro q7 q20 21 _ 411 rfl rfl) (@Tropic.Step.cost_lb q7 _) (Tropic.Step.cmp_z _ _ _ _ q98) q201))
   have q207 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q20 8 q13 411 rfl rfl) _ _ (Tropic.spot_intro q7 q20 11 (Q 100) 411 rfl rfl) q98 q40 _ q206 (@Tropic.checked q7 q20 _ 411 rfl rfl)
   have q209 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q20 _ _ q42) _ (@Tropic.Mag.plus q7 q20 _ _ (@Tropic.Mag.marked q7 q20 _ _ _ (@Tropic.spot_intro q7 q20 23 _ 411 rfl rfl) (@Tropic.Mag.leftMark q7 _ _ _ q185)) _
     (@Tropic.Mag.weak q7 q20 _ q34 _ _ q145 _ _ (@Tropic.spot_intro q7 q20 23 _ 411 rfl rfl) (@Tropic.Step.cost_lb q7 _) (Tropic.Step.cmp_z _ _ _ _ q147) q201))
   have q210 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q20 8 q13 411 rfl rfl) _ _ q145 q147 q40 _ q209 (@Tropic.checked q7 q20 _ 411 rfl rfl)
   have q212 := fun (q183 : ¬Tropic.Cmp q7 (Scale.v G) q8 q13) => have q205 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q20 8 q13 411 rfl rfl) _ _ (Tropic.spot_intro q7 q20 6 q8 411 rfl rfl) q183 q40 _ q204
     (@Tropic.checked q7 q20 _ 411 rfl rfl) :); have q208 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q196 q205) q207 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q208 q210) :)
   have q213 := Tropic.Op.impApp _ _ (@Scale.res_approx G q8) (Classical.byContradiction q212)
   have q214 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q13 q9) (@Iff.refl _) q213
   have q216 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q25) _ (@Tropic.Lin.rzNeg q7 q20 _ (@Tropic.Lin.radd q7 q20 q9 _ (Tropic.spot_intro q7 q20 5 q9 411 rfl rfl) _ _ q21 q8 _ (Tropic.spot_intro q7 q20 6 q8 411 rfl rfl)
     (@Tropic.Op.subRow q7 q8 _)))
   have q222 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q7 (Scale.v T) q8) _ q42
   have q223 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 (Scale.v T) q8)
   have q224 := Tropic.Mag.marked _ _ _ _ _ q197 (Tropic.Mag.rightMark _ _ _ _ q223)
   have q226 := Tropic.Lin.ofZero _ _ true q3 _ (@Tropic.Lin.rzPlus q7 q20 _ q26 _ (@Tropic.Lin.radd q7 q20 _ _ (@Tropic.spot_intro q7 q20 15 _ 411 rfl rfl) _ _ (@Tropic.spot_intro q7 q20 2 _ 411 rfl rfl) q3 _
     (Tropic.spot_intro q7 q20 16 q3 411 rfl rfl) (@Tropic.Op.subRow q7 q3 _)))
   have q229 := Tropic.spot_intro q7 q20 15 (@Tropic.Op.sub q7 q3 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 5) (Scale.R.val (Scale.res G q8 / 100)))) 411 rfl rfl
   have q230 := @Iff.mp (q3 ≤ Scale.R.val (5 * (Scale.res G q8 / 100))) (@Tropic.Good q7 true true (@Tropic.Op.sub q7 q3 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 5) (Scale.R.val
     (Scale.res G q8 / 100))))) (@Tropic.Op.leSub q7 q3 _) (@Iff.mp _ _ (@RTrop.le G _ _) (@And.right _ _ a))
   have q233 := @Iff.mp _ (Tropic.Good q7 true false q3) (@RTrop.le G 0 (A p)) (@And.left _ _ a)
   have q238 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 (Scale.v T) q8)
   have q244 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q20 _ _ (Tropic.Mag.negUnit _ _ _ q42)) _ (@Tropic.Mag.plus q7 q20 _ _ (@Tropic.Mag.weak q7 q20 _ _ _ _ q110 q13 _ (Tropic.spot_intro q7 q20 8 q13 411 rfl rfl) lo
     (Tropic.Step.cmp_link _ q34 _ _ q119 q68) (@Tropic.Mag.leftMark q7 _ _ q8 q223)) _ (@Tropic.Mag.weak q7 q20 _ q34 q12 _ (Tropic.spot_intro q7 q20 7 q12 411 rfl rfl) _ _ q110 (Tropic.Step.cost_ub _ _ q109) q102 q238))
   have q245 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q20 7 q12 411 rfl rfl) _ q244 (@Tropic.checked q7 q20 _ 411 rfl rfl)
   have q246 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q20 11 (Q 100) 411 rfl rfl) _ _ (Tropic.spot_intro q7 q20 8 q13 411 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q98) q245
   have q247 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q20 8 q13 411 rfl rfl) _ _ (Tropic.spot_intro q7 q20 11 (Q 100) 411 rfl rfl) q98 q40 _ q246 q107
   have q267 := Tropic.Lin.ofZero _ _ true q4 _ (@Tropic.Lin.rzPlus q7 q20 _ q26 _ (@Tropic.Lin.radd q7 q20 _ _ q30 _ _ (@Tropic.spot_intro q7 q20 2 _ 411 rfl rfl) q4 _ (Tropic.spot_intro q7 q20 4 q4 411 rfl rfl)
     (@Tropic.Op.subRow q7 q4 _)))
   have q272 := @Iff.mp _ (Tropic.Good q7 true false q4) (@RTrop.le G 0 (B p)) (@And.left _ _ b)
   have q316 := Tropic.Lin.ofZero _ _ true q8 _ (@Tropic.Lin.rzPlus q7 q20 _ q25 _ (@Tropic.Lin.radd q7 q20 q9 _ (Tropic.spot_intro q7 q20 5 q9 411 rfl rfl) _ _ q21 q8 _ (Tropic.spot_intro q7 q20 6 q8 411 rfl rfl)
     (@Tropic.Op.subRow q7 q8 _)))
   have q358 := fun (q1 : ¬(T ≤ G ∧ Scale.Tiny T q2 ∧ Scale.Mod T q3 ∧ Scale.Mod T q4)) => have q295 := (fun (q182 : ¬Tropic.Good q7 false false q3) => have q234 := (fun (q232 : Tropic.Good q7 true true q3) => q182
     (Tropic.Step.sign_zero _ _ q233 q232) :); have q236 := (fun (q225 : ¬Tropic.Promo q7 true q3 q10) => have q227 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q20 0 q10 411 rfl rfl) q225 :);
     have q228 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 0))) q227 5 :); have q231 := (Tropic.Lin.plus _ _ _ _ _ q228 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 15)))
     (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q229 q230) :); (Tropic.Lin.finish q7 q20 true q3 true (Tropic.Pack.spot (Nat.pow 411 16)) (Tropic.spot_intro q7 q20 16 q3 411 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 411 2)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 411 0)) 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 15))
     (Tropic.Pack.spot (Nat.pow 411 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 16))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 0))) 5) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 411 15))))) (Tropic.Lin.plus _ _ _ _ _ q226 _ q231) 0 (@Tropic.checked q7 q20 _ 411 rfl rfl) q234 :) :); have q237 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q236) :);
     have q239 := (Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q7 q20 16 q3 411 rfl rfl) _ _ (Tropic.spot_intro q7 q20 0 q10 411 rfl rfl) q237 q182 q238 :); have q254 := (Tropic.Step.promo_sign _ _ _ _
     (Classical.byContradiction q236) :); have q262 := (fun (q219 : ¬Tropic.Cmp q7 (Scale.v T) q3 q13) => have q249 := (fun (q221 : Tropic.Cmp q7 q34 q10 q8) => have q240 := (Tropic.Mag.plus _ _ _ _ q239 _
     (@Tropic.Mag.weak q7 q20 _ q34 q10 _ (Tropic.spot_intro q7 q20 0 q10 411 rfl rfl) q8 _ (Tropic.spot_intro q7 q20 6 q8 411 rfl rfl) q221 (@Tropic.Step.cmp_link q7 q34 q3 q10 q237 q182) q238) :); have q241 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.weak q7 q20 _ q34 q8 _ (Tropic.spot_intro q7 q20 6 q8 411 rfl rfl) _ _ q197 (Tropic.Step.cost_lb q7 q8) q200 (@Tropic.Mag.twoMark q7 _)) _ q240 :); have q242 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q222 _ q224) _ q241 :); have q243 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q20 8 q13 411 rfl rfl) _ _ (Tropic.spot_intro q7 q20 16 q3 411 rfl rfl) q219 q40 _ q242
     (@Tropic.checked q7 q20 _ 411 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q243 q247) :) :); have q250 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q20 6 q8 411 rfl rfl) q249 :); have q256 := (fun
     (q220 : ¬Tropic.Promo q7 false q10 q9) => have q251 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q20 5 q9 411 rfl rfl) q220 :); have q252 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 411 6))) q250 (Tropic.Pack.spot (Nat.pow 411 5)) q251 :); have q253 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q216) _ q252 :); (Tropic.Lin.finish q7 q20 true q10 true (Tropic.Pack.spot (Nat.pow 411 0))
     (Tropic.spot_intro q7 q20 0 q10 411 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 411 0)) 100) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 411 1)) 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 5)) (Tropic.Pack.spot (Nat.pow 411 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 6)))))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 6))) (Tropic.Pack.spot (Nat.pow 411 5)))) q253 99 (@Tropic.checked q7 q20 _ 411 rfl rfl) q254 :) :); have q257 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q256) :);
     have q258 := (Tropic.Step.cmp_link _ q34 _ _ q257 (Tropic.Step.cmp_link _ q34 _ _ q237 q182) :); have q259 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q7 q20 8 q13 411 rfl rfl) _ _
     (Tropic.spot_intro q7 q20 16 q3 411 rfl rfl) q219 q40 :); have q260 := (Tropic.Mag.plus _ _ _ _ q259 _ (@Tropic.Mag.plus q7 q20 _ _ (@Tropic.Mag.weak q7 q20 _ q34 q3 _ (Tropic.spot_intro q7 q20 16 q3 411 rfl rfl) q10 _
     (Tropic.spot_intro q7 q20 0 q10 411 rfl rfl) q237 q182 (@Tropic.Mag.twoMark q7 _)) _ (@Tropic.Mag.weak q7 q20 _ q34 q10 _ (Tropic.spot_intro q7 q20 0 q10 411 rfl rfl) q9 _ (Tropic.spot_intro q7 q20 5 q9 411 rfl rfl) q257
     (Tropic.Step.cmp_link _ q34 _ _ q237 q182) (@Tropic.Mag.twoMark q7 _))) :); have q261 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q20 5 q9 411 rfl rfl) _ _ (Tropic.spot_intro q7 q20 8 q13 411 rfl rfl) q214 q258 _ q260
     (@Tropic.checked q7 q20 _ 411 rfl rfl) :); (Tropic.Mag.finish _ _ q261 :) :); have q265 := (fun (q218 : Tropic.Cmp q7 (Scale.v T) q4 q13) => have q263 := (@And.intro (Scale.Mod T q3) (Scale.Mod T q4)
     (Classical.byContradiction q262) q218 :); have q264 := (@And.intro (T ≤ G) _ (Classical.byContradiction q172) (@And.intro (Scale.Tiny T q2) _ q180 q263) :); (q1 q264 :) :); have q274 := (fun (q271 : Tropic.Good q7 true true q4) =>
     Tropic.Step.cmp_z _ _ _ _ q265 (Tropic.Step.sign_zero _ _ q272 q271) :); have q276 := (fun (q266 : ¬Tropic.Cmp q7 q34 q4 q10) => have q268 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q20 0 q10 411 rfl rfl) q266 :);
     have q269 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 0))) q268 5 :); have q270 := (Tropic.Lin.plus _ _ _ _ _ q269 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 3)))
     (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q30 q31) :); (Tropic.Lin.finish q7 q20 true q4 true (Tropic.Pack.spot (Nat.pow 411 4)) (Tropic.spot_intro q7 q20 4 q4 411 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 411 2)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 411 0)) 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 3))
     (Tropic.Pack.spot (Nat.pow 411 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 4))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 0))) 5) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 411 3))))) (Tropic.Lin.plus _ _ _ _ _ q267 _ q270) 0 (@Tropic.checked q7 q20 _ 411 rfl rfl) q274 :) :); have q277 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q20 4 q4 411 rfl rfl) _ _
     (Tropic.spot_intro q7 q20 0 q10 411 rfl rfl) (Classical.byContradiction q276) (Tropic.Step.cmp_z _ _ _ _ q265) q238 :); have q283 := (fun (q217 : Tropic.Cmp q7 q34 q10 q8) => have q278 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.weak q7 q20 _ q34 q10 _ (Tropic.spot_intro q7 q20 0 q10 411 rfl rfl) q8 _ (Tropic.spot_intro q7 q20 6 q8 411 rfl rfl) q217 (Tropic.Step.cmp_link _ q34 _ _ q237 q182) q238) _ q277 :); have q279 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.weak q7 q20 _ q34 q8 _ (Tropic.spot_intro q7 q20 6 q8 411 rfl rfl) _ _ q197 (Tropic.Step.cost_lb q7 q8) q200 q238) _ q278 :); have q280 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q222 _ q224) _ q279 :);
     have q281 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q20 8 q13 411 rfl rfl) _ _ (Tropic.spot_intro q7 q20 4 q4 411 rfl rfl) q265 q40 _ q280 (@Tropic.checked q7 q20 _ 411 rfl rfl) :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q281 q247) :) :); have q284 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q20 6 q8 411 rfl rfl) q283 :); have q289 := (fun (q215 : ¬Tropic.Promo q7 false q10 q9) =>
     have q285 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q20 5 q9 411 rfl rfl) q215 :); have q286 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 6))) q284 (Tropic.Pack.spot
     (Nat.pow 411 5)) q285 :); have q287 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q216) _ q286 :); (Tropic.Lin.finish q7 q20 true q10 true (Tropic.Pack.spot (Nat.pow 411 0))
     (Tropic.spot_intro q7 q20 0 q10 411 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 411 0)) 100) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 411 1)) 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 5)) (Tropic.Pack.spot (Nat.pow 411 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 6)))))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 6))) (Tropic.Pack.spot (Nat.pow 411 5)))) q287 99 (@Tropic.checked q7 q20 _ 411 rfl rfl) q254 :) :); have q290 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q289) :);
     have q291 := (Tropic.Step.cmp_link _ q34 _ _ q290 (Tropic.Step.cmp_link _ q34 _ _ q237 q182) :); have q292 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q7 q20 8 q13 411 rfl rfl) _ _
     (Tropic.spot_intro q7 q20 4 q4 411 rfl rfl) q265 q40 :); have q293 := (Tropic.Mag.plus _ _ _ _ q292 _ (@Tropic.Mag.plus q7 q20 _ _ (@Tropic.Mag.weak q7 q20 _ q34 q10 _ (Tropic.spot_intro q7 q20 0 q10 411 rfl rfl) q9 _
     (Tropic.spot_intro q7 q20 5 q9 411 rfl rfl) q290 (Tropic.Step.cmp_link _ q34 _ _ q237 q182) (@Tropic.Mag.twoMark q7 _)) _ (@Tropic.Mag.weak q7 q20 _ q34 q4 _ (Tropic.spot_intro q7 q20 4 q4 411 rfl rfl) q10 _
     (Tropic.spot_intro q7 q20 0 q10 411 rfl rfl) (Classical.byContradiction q276) (Tropic.Step.cmp_z _ _ _ _ q265) (@Tropic.Mag.twoMark q7 _))) :); have q294 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q7 q20 5 q9 411 rfl rfl) _ _ (Tropic.spot_intro q7 q20 8 q13 411 rfl rfl) q214 q291 _ q293 (@Tropic.checked q7 q20 _ 411 rfl rfl) :); (Tropic.Mag.finish _ _ q294 :) :); have q297 := (fun (q181 : ¬Tropic.Cmp q7
     (Scale.v T) q3 q13) => Tropic.Step.cmp_z _ _ _ _ q181 (Classical.byContradiction q295) :); have q300 := (fun (q35 : Tropic.Cmp q7 (Scale.v T) q4 q13) => have q298 := (@And.intro (Scale.Mod T q3) (Scale.Mod T q4)
     (Classical.byContradiction q297) q35 :); have q299 := (@And.intro (T ≤ G) _ (Classical.byContradiction q172) (@And.intro (Scale.Tiny T q2) _ q180 q298) :); (q1 q299 :) :); have q304 := (fun (q33 : Tropic.Cmp q7 q34 q4 q8) =>
     have q301 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q222 _ q224) _ (@Tropic.Mag.plus q7 q20 _ _ (@Tropic.Mag.weak q7 q20 _ q34 q8 _ (Tropic.spot_intro q7 q20 6 q8 411 rfl rfl) _ _ q197
     (Tropic.Step.cost_lb q7 q8) q200 q238) _ (@Tropic.Mag.weak q7 q20 _ q34 q4 _ (Tropic.spot_intro q7 q20 4 q4 411 rfl rfl) q8 _ (Tropic.spot_intro q7 q20 6 q8 411 rfl rfl) q33 (@Tropic.Step.cmp_z q7 _ q4 q13 q300) q238)) :);
     have q302 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q20 8 q13 411 rfl rfl) _ _ (Tropic.spot_intro q7 q20 4 q4 411 rfl rfl) q300 q40 _ q301 (@Tropic.checked q7 q20 _ 411 rfl rfl) :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q302 q247) :) :); have q305 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q20 6 q8 411 rfl rfl) q304 :); have q311 := (fun (q309 : Tropic.Good q7 true true q4) =>
     Tropic.Step.cmp_z _ _ _ _ q300 (Tropic.Step.sign_zero _ _ q272 q309) :); have q313 := (fun (q5 : ¬Tropic.Promo q7 false q4 q9) => have q306 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q20 5 q9 411 rfl rfl) q5 :);
     have q307 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 6))) q305 (Tropic.Pack.spot (Nat.pow 411 5)) q306 :); have q308 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q29 _ q32) _ q307 :);
     (Tropic.Lin.finish q7 q20 true q4 true (Tropic.Pack.spot (Nat.pow 411 4)) (@Tropic.spot_intro q7 _ 4 q4 411 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 411 0)) 100) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 411 1)) 1)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 411 2)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 411 0)) 5)))) 20)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 3)) (Tropic.Pack.spot
     (Nat.pow 411 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 4)))) 20) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 5)) (Tropic.Pack.spot (Nat.pow 411 1))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 411 6))))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 3))) 20)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 6))) (Tropic.Pack.spot (Nat.pow 411 5)))) q308 19
     (@Tropic.checked q7 q20 _ 411 rfl rfl) q311 :) :); have q325 := (fun (q320 : ¬Tropic.Cmp q7 q34 q4 q10) => have q321 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q20 0 q10 411 rfl rfl) q320 :);
     have q322 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 0))) q321 5 :); have q323 := (Tropic.Lin.plus _ _ _ _ _ q322 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 3)))
     (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q30 q31) :); (Tropic.Lin.finish q7 q20 true q4 true (Tropic.Pack.spot (Nat.pow 411 4)) (Tropic.spot_intro q7 q20 4 q4 411 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 411 2)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 411 0)) 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 3))
     (Tropic.Pack.spot (Nat.pow 411 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 4))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 0))) 5) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 411 3))))) (Tropic.Lin.plus _ _ _ _ _ q267 _ q323) 0 (@Tropic.checked q7 q20 _ 411 rfl rfl) q311 :) :); have q326 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q325) (Tropic.Step.cmp_z _ _ _ _ q300) :);
     have q333 := (fun (q319 : Tropic.Cmp q7 q34 q10 q8) => have q327 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q20 0 q10 411 rfl rfl) _ _ (Tropic.spot_intro q7 q20 6 q8 411 rfl rfl) q319 q326 q238 :);
     have q328 := (Tropic.Mag.plus _ _ _ _ q327 _ (@Tropic.Mag.weak q7 q20 _ q34 q4 _ (Tropic.spot_intro q7 q20 4 q4 411 rfl rfl) q10 _ (Tropic.spot_intro q7 q20 0 q10 411 rfl rfl) (Classical.byContradiction q325)
     (Tropic.Step.cmp_z _ _ _ _ q300) q238) :); have q329 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 q20 _ q34 q8 _ (Tropic.spot_intro q7 q20 6 q8 411 rfl rfl) _ _ q197 (Tropic.Step.cost_lb q7 q8) q200 q238) _ q328 :);
     have q330 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q222 _ q224) _ q329 :); have q331 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q20 8 q13 411 rfl rfl) _ _
     (Tropic.spot_intro q7 q20 4 q4 411 rfl rfl) q300 q40 _ q330 (@Tropic.checked q7 q20 _ 411 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q331 q247) :) :); have q334 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q7 q20 6 q8 411 rfl rfl) q333 :); have q336 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q313) :); have q337 := (Tropic.Step.cmp_link _ q34 _ _ q336 (Tropic.Step.cmp_z _ _ _ _ q300) :);
     have q338 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q7 q20 8 q13 411 rfl rfl) _ _ (Tropic.spot_intro q7 q20 4 q4 411 rfl rfl) q300 q40 :); have q341 := (fun (q335 : Tropic.Promo q7 false q10 q9) =>
     have q339 := (Tropic.Mag.plus _ _ _ _ q338 _ (@Tropic.Mag.plus q7 q20 _ _ (@Tropic.Mag.weak q7 q20 _ q34 q10 _ (Tropic.spot_intro q7 q20 0 q10 411 rfl rfl) q9 _ (Tropic.spot_intro q7 q20 5 q9 411 rfl rfl)
     (@Tropic.Step.promo_cmp q7 q10 q9 _ q335) q326 (@Tropic.Mag.twoMark q7 _)) _ (@Tropic.Mag.weak q7 q20 _ q34 q4 _ (Tropic.spot_intro q7 q20 4 q4 411 rfl rfl) q10 _ (Tropic.spot_intro q7 q20 0 q10 411 rfl rfl)
     (Classical.byContradiction q325) (Tropic.Step.cmp_z _ _ _ _ q300) (@Tropic.Mag.twoMark q7 _))) :); have q340 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q20 5 q9 411 rfl rfl) _ _
     (Tropic.spot_intro q7 q20 8 q13 411 rfl rfl) q214 q337 _ q339 (@Tropic.checked q7 q20 _ 411 rfl rfl) :); (Tropic.Mag.finish _ _ q340 :) :); have q342 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q7 q20 5 q9 411 rfl rfl) q341 :); have q343 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 6))) q334 (Tropic.Pack.spot (Nat.pow 411 5)) q342 :); have q344 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q10 _ q216) _ q343 :); have q346 := (fun (q318 : ¬Tropic.Good q7 true true q10) => Tropic.Lin.finish q7 q20 true q10 true (Tropic.Pack.spot (Nat.pow 411 0)) (Tropic.spot_intro q7 q20 0 q10 411 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 411 0)) 100) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 411 1)) 1)))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 5)) (Tropic.Pack.spot (Nat.pow 411 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 6)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 6)))
     (Tropic.Pack.spot (Nat.pow 411 5)))) q344 99 (@Tropic.checked q7 q20 _ 411 rfl rfl) q318 :); have q348 := (fun (q317 : Tropic.Promo q7 true q8 q10) => Tropic.Step.promo_sign _ _ _ _ q317 (Classical.byContradiction q346) :);
     have q349 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q20 0 q10 411 rfl rfl) q348 :); have q350 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 0))) q349 100 :); have q354 := (fun
     (q315 : ¬Tropic.Promo q7 true q8 q9) => have q351 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q20 5 q9 411 rfl rfl) q315 :); have q352 := (Tropic.Lin.plus _ _ _ _ _ q350 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 411 5))) q351 :); (Tropic.Lin.finish q7 q20 true q8 true (Tropic.Pack.spot (Nat.pow 411 6)) (Tropic.spot_intro q7 q20 6 q8 411 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 411 0)) 100) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 411 1)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 5)) (Tropic.Pack.spot (Nat.pow 411 1))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 411 6))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 0))) 100) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 5))))) (Tropic.Lin.plus _ _ _ _ _ q316 _ q352) 0
     (@Tropic.checked q7 q20 _ 411 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q8) (@And.left _ _ (@Q_large _))) :) :); have q356 := (fun (q314 : ¬Tropic.Good q7 true false q9) => Tropic.Step.promo_sign _ _ _ _
     (Classical.byContradiction q354) (Tropic.Step.sign_cover _ _ q314) :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q313) (Classical.byContradiction q356) :)
   exact Classical.byContradiction q358)

theorem fair {x} (u : p.Near 5 x)
    (tiny : T.Tiny (p.excess x).val) :
    (p.drop x).val ≤ₐ[T.v] 0 := by
  have t : T.Tiny (p.P x.1 - p.P p.h).val ∧ T.Tiny (p.Qfee x.2 - p.Qfee p.l).val := by
    unfold excess at tiny
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := Scale.R.val (P p x.1 - P p p.h)
     let q3 := Qfee p x.2 - Qfee p p.l
     let q4 := Scale.R.val q3
     have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
     let q8 := q4 ^ 2
     let q9 := Scale.R.val ((P p x.1 - P p p.h) ^ 2) + Scale.R.val (q3 ^ 2)
     let q10 := Tropic.Step.one q7
     let q11 := q2 ^ 2
     let q12 := Scale.R.val (P p x.1) - Scale.R.val (P p p.h)
     let q13 : (Tropic.Basis q7) := { base := 13, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => q10) fun h => Scale.R.val (Qfee p x.2) - Scale.R.val (Qfee p p.l))) (Tropic.fork q7 3 (fun h => q8)
       (Tropic.fork q7 4 (fun h => q11) fun h => q12)) }
     have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q13 4 q11 13 rfl rfl) _ _ (Tropic.spot_intro q7 q13 3 q8 13 rfl rfl) _ _ (Tropic.spot_intro q7 q13 0 q9 13 rfl rfl) (@Eq.refl (Hy ℝ) q9)
     have q15 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzNeg _ _ _ q14)
     have q16 := Tropic.Lin.ofGood _ _ true q8 false _ _ (Tropic.spot_intro q7 q13 4 q11 13 rfl rfl) (Tropic.Step.pow_even q7 q12 q11 1 rfl)
     have q23 := Tropic.Lin.ofGood _ _ true q11 false _ _ (Tropic.spot_intro q7 q13 3 q8 13 rfl rfl) (@Tropic.Step.pow_even q7 _ q8 1 rfl)
     have q28 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v T) q10 q9) (@Iff.refl _) tiny
     let q37 := Tropic.Step.two q7
     have q38 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q13 1 q10 13 rfl rfl)
     have q40 := Tropic.Mag.ofUnit _ _ (Scale.v T) _ q38
     have q46 := fun (q21 : Tropic.Cmp q7 (Scale.v T) q10 q12) => have q30 := (fun (q27 : Tropic.Good q7 true true q11) => Tropic.Step.cmp_link _ _ _ _ q21 (Tropic.Step.cmp_z _ _ _ _ q28) (@Iff.mp _ _
       (@Tropic.Step.pow_zero_link q7 q12 q11 1 rfl) (@Tropic.Step.sign_zero q7 q11 (Tropic.Step.pow_even q7 q12 q11 1 rfl) q27)) :); have q32 := (fun (q22 : ¬Tropic.Promo q7 true q11 q9) => have q24 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
       (Tropic.spot_intro q7 q13 0 q9 13 rfl rfl) q22 :); have q25 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 3)) q23 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) q24 :); have q26 := (Tropic.Lin.plus _ _ _ _ _
       (@Tropic.Lin.ofZero q7 q13 _ q11 _ (Tropic.Lin.rzNeg _ _ _ q14)) _ q25 :); (Tropic.Lin.finish q7 q13 true q11 true (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.spot_intro q7 q13 4 q11 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 13 0))))) q26 0 (@Tropic.checked q7 q13 _ 13 rfl rfl) q30 :) :); have q33 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q32) :); have q36 := (fun (q34 : Tropic.Good q7 false false q11) =>
       Tropic.Step.cmp_link _ _ _ _ q21 (Tropic.Step.cmp_z _ _ _ _ q28) (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q7 q12 q11 1 rfl) q34) :); have q39 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q13 1 q10 13 rfl rfl) _ _
       (Tropic.spot_intro q7 q13 5 q12 13 rfl rfl) q21 (Tropic.Step.cmp_z _ _ _ _ q28) (Tropic.Mag.rootMark q7 (Scale.v T)) :); have q41 := (Tropic.Mag.times _ _ _ _ q39 2 :); have q42 := (Tropic.Mag.ofUnit _ _ (Scale.v T) _
       (@Tropic.Mag.negUnit q7 q13 _ (@Tropic.Mag.ofPow q7 q13 q12 _ (Tropic.spot_intro q7 q13 5 q12 13 rfl rfl) q11 _ (Tropic.spot_intro q7 q13 4 q11 13 rfl rfl) 2 rfl (@Tropic.Step.cmp_link q7 _ q10 q12 q21
       (Tropic.Step.cmp_z _ _ _ _ q28)))) :); have q43 := (Tropic.Mag.weak _ _ _ q37 _ _ (Tropic.spot_intro q7 q13 4 q11 13 rfl rfl) _ _ (Tropic.spot_intro q7 q13 0 q9 13 rfl rfl) q33 q36 (Tropic.Mag.twoMark q7 (Scale.v T)) :);
       have q44 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q40 _ q41) _ (Tropic.Mag.plus _ _ _ _ q42 _ q43) :); have q45 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q13 0 q9 13 rfl rfl) _ _
       (Tropic.spot_intro q7 q13 1 q10 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) tiny) (Tropic.Step.cmp_link _ q37 _ _ q33 q36) _ q44 (@Tropic.checked q7 q13 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q45 :)
     have q47 := @Iff.mpr _ (¬Tropic.Cmp q7 (Scale.v T) q10 q12) (Iff.refl (¬Grow (Scale.v T) 1 q2)) q46
     have q62 := Tropic.checked q7 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1))
       (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
       (Nat.pow 13 2)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))))) 13 rfl rfl
     have q64 := fun (q1 : ¬(Scale.Tiny T q2 ∧ Scale.Tiny T q4)) => have q49 := (fun (q20 : ¬Tropic.Cmp q7 (Scale.v T) q10 (Scale.R.val (Qfee p x.2) - Scale.R.val (Qfee p p.l))) => have q48 := (@And.intro (Scale.Tiny T q2)
       (Scale.Tiny T q4) q47 (@Iff.mpr _ _ (@Iff.refl _) q20) :); (q1 q48 :) :); have q51 := (fun (q19 : Tropic.Good q7 true true q8) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q49) (Tropic.Step.cmp_z _ _ _ _ q28)
       (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q7 _ q8 1 rfl) (@Tropic.Step.sign_zero q7 q8 (@Tropic.Step.pow_even q7 _ q8 1 rfl) q19)) :); have q53 := (fun (q5 : ¬Tropic.Promo q7 true q8 q9) =>
       have q17 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q13 0 q9 13 rfl rfl) q5 :); have q18 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 4)) q16 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) q17 :);
       (Tropic.Lin.finish q7 q13 true q8 true (Tropic.Pack.spot (Nat.pow 13 3)) (@Tropic.spot_intro q7 _ 3 q8 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4))
       (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))))
       (Tropic.Lin.plus _ _ _ _ _ q15 _ q18) 0 (@Tropic.checked q7 q13 _ 13 rfl rfl) q51 :) :); have q54 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q53) :); have q57 := (fun (q55 : Tropic.Good q7 false false q8) =>
       Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q49) (Tropic.Step.cmp_z _ _ _ _ q28) (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q7 _ q8 1 rfl) q55) :); have q58 := (Tropic.Mag.plus _ _ _ _ q40 _ (@Tropic.Mag.times q7 q13 _ _
       (@Tropic.Mag.weak q7 q13 _ _ q10 _ (Tropic.spot_intro q7 q13 1 q10 13 rfl rfl) _ _ (@Tropic.spot_intro q7 q13 2 _ 13 rfl rfl) (Classical.byContradiction q49) (Tropic.Step.cmp_z _ _ _ _ q28) (Tropic.Mag.rootMark q7
       (Scale.v T))) 2) :); have q59 := (Tropic.Mag.ofUnit _ _ (Scale.v T) _ (@Tropic.Mag.negUnit q7 q13 _ (@Tropic.Mag.ofPow q7 q13 _ _ (@Tropic.spot_intro q7 q13 2 _ 13 rfl rfl) q8 _ (Tropic.spot_intro q7 q13 3 q8 13 rfl rfl) 2 rfl
       (@Tropic.Step.cmp_link q7 _ q10 _ (Classical.byContradiction q49) (Tropic.Step.cmp_z _ _ _ _ q28)))) :); have q60 := (Tropic.Mag.weak _ _ _ q37 _ _ (Tropic.spot_intro q7 q13 3 q8 13 rfl rfl) _ _
       (Tropic.spot_intro q7 q13 0 q9 13 rfl rfl) q54 q57 (Tropic.Mag.twoMark q7 (Scale.v T)) :); have q61 := (Tropic.Mag.plus _ _ _ _ q58 _ (Tropic.Mag.plus _ _ _ _ q59 _ q60) :); have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q7 q13 0 q9 13 rfl rfl) _ _ (Tropic.spot_intro q7 q13 1 q10 13 rfl rfl) q28 (Tropic.Step.cmp_link _ q37 _ _ q54 q57) _ q61 q62 :); (Tropic.Mag.finish _ _ q63 :)
     exact Classical.byContradiction q64)
  (set_option backward.isDefEq.respectTransparency false in
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := Tropic.Step.two q4
   let q6 := Scale.R.val (drop p x) - 0
   let q7 := max q6 0
   let q8 := Tropic.Step.zero q4
   let q9 := Tropic.Op.sub q4 q7 q8
   let q10 := Scale.R.val (coef p)
   let q11 := Qfee p x.2 - Qfee p p.l
   let q12 := A p * (P p x.1 - P p p.h) + B p * q11
   have q13 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q14 := q10 * Scale.R.val (q12 + 2 * rent G)
   have q15 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
   let q16 := Tropic.Step.one q4
   let q17 := Scale.R.val q12 + Scale.R.val (2 * rent G)
   let q18 := @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) (Scale.R.val (rent G))
   let q19 : (Tropic.Basis q4) := { base := 23, env := Tropic.fork q4 10 (Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q8) (Tropic.fork q4 2 (fun h => Scale.R.val (drop p x)) (Tropic.fork q4 3 (fun h =>
                                      Tropic.Op.sub q4 q7 q6) fun h => q7))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => q9) (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4 (Scale.R.val (drop p x)) q14) fun h => q14)) (Tropic.fork q4 8
                                      (fun h => 3) (Tropic.fork q4 9 (fun h => q16) fun h => Tropic.Op.sub q4 q10 3)))) (Tropic.fork q4 15 (Tropic.fork q4 12 (Tropic.fork q4 11 (fun h => q10) fun h => Scale.R.val (P p x.1) - Scale.R.val
     (P p p.h)) (Tropic.fork q4 13 (fun h => Scale.R.val (A p)) (Tropic.fork q4 14 (fun h => Scale.R.val (A p) * Scale.R.val (P p x.1 - P p p.h)) fun h => q17))) (Tropic.fork q4 18 (Tropic.fork q4 16 (fun h => Scale.R.val
     (Qfee p x.2) - Scale.R.val (Qfee p p.l)) (Tropic.fork q4 17 (fun h => Scale.R.val (B p)) fun h => Scale.R.val (B p) * Scale.R.val q11)) (Tropic.fork q4 19 (fun h => Scale.R.val (A p * (P p x.1 - P p p.h)) + Scale.R.val (B p * q11))
     (Tropic.fork q4 20 (fun h => q18) fun h => Scale.R.val (rent G))))) }
   have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q19 5 q9 23 rfl rfl) _ _ (Tropic.spot_intro q4 q19 1 q8 23 rfl rfl) _ _ (Tropic.spot_intro q4 q19 4 q7 23 rfl rfl) (Tropic.Op.subRow q4 q7 q8)
   have q21 := Tropic.Lin.ofZero _ _ false q7 _ (Tropic.Lin.rzNeg _ _ _ q20)
   have q22 := Tropic.Lin.ofGood _ _ false q7 false _ _ (Tropic.spot_intro q4 q19 1 q8 23 rfl rfl) rfl
   have q27 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v T) q16 (Scale.R.val (rent G))) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@budget G H κ C κ₂ E V O v tokens p T lo hi)))
   have q32 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q19 _ (@Tropic.Lin.radd q4 q19 q6 _ (@Tropic.spot_intro q4 q19 0 q6 23 rfl rfl) q8 _ (Tropic.spot_intro q4 q19 1 q8 23 rfl rfl) _ _ (@Tropic.spot_intro q4 q19 2 _ 23 rfl rfl)
     (@Tropic.Op.subRow q4 _ q8))) _ (@Tropic.Lin.radd q4 q19 _ _ (@Tropic.spot_intro q4 q19 3 _ 23 rfl rfl) q6 _ (@Tropic.spot_intro q4 q19 0 q6 23 rfl rfl) q7 _ (Tropic.spot_intro q4 q19 4 q7 23 rfl rfl) (@Tropic.Op.subRow q4 q7 q6))
   have q33 := Tropic.Lin.rzPlus _ _ _ q32 _ (@Tropic.Lin.rzPlus q4 q19 _ (Tropic.Lin.rzNeg _ _ _ q20) _ (@Tropic.Lin.radd q4 q19 _ _ (@Tropic.spot_intro q4 q19 6 _ 23 rfl rfl) q14 _ (@Tropic.spot_intro q4 q19 7 q14 23 rfl rfl) _ _
     (@Tropic.spot_intro q4 q19 2 _ 23 rfl rfl) (@Tropic.Op.subRow q4 _ q14)))
   have q34 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q8)
   have q35 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q4 q19 1 q8 23 rfl rfl) q34
   have q36 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 1)) q35 2
   have q37 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q33) _ q36
   have q45 := Tropic.spot_intro q4 q19 21 (Scale.R.val (rent G)) 23 rfl rfl
   have q47 := Tropic.Op.scaleMul q4 2 (Scale.R.val (rent G)) q18 1 2 rfl (Tropic.Op.castRow q4 2)
   have q48 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q4 q19 20 q18 23 rfl rfl) _ _ q45 _ _ q47
   have q49 := Tropic.Lin.ofZero _ _ true q18 _ (Tropic.Lin.rzNeg _ _ _ q48)
   have q52 := Tropic.Lin.ofZero _ _ true q17 _ (@Tropic.Lin.rzPlus q4 q19 _ (@Tropic.Lin.radd q4 q19 _ _ (@Tropic.spot_intro q4 q19 14 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q4 q19 18 _ 23 rfl rfl) _ _
     (@Tropic.spot_intro q4 q19 19 _ 23 rfl rfl) rfl) _ (@Tropic.Lin.radd q4 q19 _ _ (@Tropic.spot_intro q4 q19 19 _ 23 rfl rfl) q18 _ (Tropic.spot_intro q4 q19 20 q18 23 rfl rfl) q17 _ (Tropic.spot_intro q4 q19 15 q17 23 rfl rfl) rfl))
   have q58 := Tropic.spot_intro q4 q19 6 (Tropic.Op.sub q4 (Scale.R.val (drop p x)) q14) 23 rfl rfl
   have q59 := Tropic.Op.leSub q4 (Scale.R.val (drop p x)) q14
   have q60 := Iff.mp (@RTrop.le G _ _) (pay _ u)
   have q61 := (Iff.mp q59 (by exact_mod_cast q60) : (Tropic.Good q4 true true (Tropic.Op.sub q4 (Scale.R.val (drop p x)) q14)))
   have q76 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q19 9 q16 23 rfl rfl)
   have q77 := Tropic.Mag.ofUnit _ _ (Scale.v T) _ (Tropic.Mag.negUnit _ _ _ q76)
   have q82 := Tropic.spot_intro q4 q19 13 (Scale.R.val (A p)) 23 rfl rfl
   have q83 := And.left (@And.right _ _ (@And.right _ _ (@budget G H κ C κ₂ E V O v tokens p T lo hi)))
   have q91 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q19 _ (@Tropic.Lin.rscale q4 q19 _ _ (@Tropic.spot_intro q4 q19 8 _ 23 rfl rfl) q16 _ (Tropic.spot_intro q4 q19 9 q16 23 rfl rfl) 1 3 (@Tropic.Op.castRow q4 3))) _
     (@Tropic.Lin.radd q4 q19 _ _ (@Tropic.spot_intro q4 q19 10 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q4 q19 8 _ 23 rfl rfl) q10 _ (Tropic.spot_intro q4 q19 11 q10 23 rfl rfl) (@Tropic.Op.subRow q4 q10 _))
   have q94 := And.right (@coef_range G H κ C κ₂ E V O v tokens p)
   have q95 := @Iff.mp (@LE.le (NSA.Obj.El (fixed ℝ)) _ q10 (@Scale.R.val G 3)) (Tropic.Good q4 true true (Tropic.Op.sub q4 q10 3)) (Tropic.Op.leSub q4 q10 3) (Iff.mp (@RTrop.le G (coef p) 3) q94)
   have q96 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (@Tropic.spot_intro q4 q19 10 _ 23 rfl rfl) q95
   have q100 := And.left (@coef_range G H κ C κ₂ E V O v tokens p)
   have q101 := @Iff.mp _ (Tropic.Good q4 true false q10) (@RTrop.le G 0 (coef p)) q100
   have q119 := Tropic.spot_intro q4 q19 17 (Scale.R.val (B p)) 23 rfl rfl
   have q120 := And.right (@And.right _ _ (@And.right _ _ (@budget G H κ C κ₂ E V O v tokens p T lo hi)))
   have q160 := fun (q1 : ¬AlmostLE (Scale.v T) (Scale.R.val (drop p x)) 0) => have q26 := (fun (q25 : ¬Tropic.Cmp q4 (Scale.v T) q16 q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q25) :); have q28 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q26) (Tropic.Step.cmp_z _ _ _ _ q27) :); have q30 := (fun (q2 : ¬Tropic.Cmp q4 q5 q7 q9) => have q23 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q19 5 q9 23 rfl rfl) q2 :);
     have q24 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 1)) q22 (Tropic.Pack.spot (Nat.pow 23 5)) q23 :); (Tropic.Lin.finish q4 q19 false q7 false (Tropic.Pack.spot (Nat.pow 23 4)) (@Tropic.spot_intro q4 _ 4 q7 23 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 23 1)) (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Lin.plus _ _ _ _ _ q21 _ q24) 0 (@Tropic.checked q4 q19 _ 23 rfl rfl) q28 :) :); have q40 := (fun (q38 : ¬Tropic.Good q4 false false (Tropic.Op.sub q4 q7 q6)) =>
     Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q30) q28 (Tropic.Op.maxComp q4 q6 q8 q38) :); have q41 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q40) :); have q42 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _
     (@Tropic.spot_intro q4 q19 3 _ 23 rfl rfl) q41 :); have q67 := (fun (q64 : Tropic.Good q4 true true q9) => have q65 := (Tropic.Step.sign_zero _ q9 (Tropic.Op.maxY q4 q6 q8) q64 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q30) q28 q65 :) :); have q69 := (fun (q56 : ¬Tropic.Promo q4 true q9 q14) => have q57 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q19 7 q14 23 rfl rfl) q56 :);
     have q62 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) q57 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q58 q61) :); have q63 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) q42 _ q62 :); (Tropic.Lin.finish q4 q19 true q9 true (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.spot_intro q4 q19 5 q9 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 2)))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 1)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))))) (Tropic.Lin.plus _ _ _ _ _ q37 _ q63) 0 (@Tropic.checked q4 q19 _ 23 rfl rfl) q67 :) :); have q70 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q69) :); have q71 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q30) q28 :); have q73 := (fun (q55 : Tropic.Good q4 false false q17) => Tropic.Step.cmp_link _ q5 _ _ q70 q71
     (Tropic.Step.prod_right q4 q10 q17 q14 rfl q55) :); have q78 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q19 9 q16 23 rfl rfl) _ _ (Tropic.spot_intro q4 q19 4 q7 23 rfl rfl) (Classical.byContradiction q26)
     (Tropic.Step.cmp_z _ _ _ _ q27) (Tropic.Mag.rootMark q4 (Scale.v T)) :); have q79 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q77 2) _ q78 :); have q88 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q4 q19 4 q7 23 rfl rfl) _ _ (Tropic.spot_intro q4 q19 5 q9 23 rfl rfl) (Classical.byContradiction q30) q28 (Tropic.Mag.twoMark q4 (Scale.v T)) :); have q89 := (Tropic.Mag.weak _ _ _ q5 _ _
     (Tropic.spot_intro q4 q19 5 q9 23 rfl rfl) _ _ (Tropic.spot_intro q4 q19 7 q14 23 rfl rfl) q70 q71 (Tropic.Mag.twoMark q4 (Scale.v T)) :); have q136 := (fun (q133 : Tropic.Good q4 true true q17) =>
     have q134 := (Tropic.Step.prod_sign q4 q10 q17 q14 rfl false true q101 q133 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q69) q134 :) :); have q145 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q19 _ _
     (@Tropic.Mag.ofMul q4 q19 q10 _ (Tropic.spot_intro q4 q19 11 q10 23 rfl rfl) q17 _ (Tropic.spot_intro q4 q19 15 q17 23 rfl rfl) q14 _ (Tropic.spot_intro q4 q19 7 q14 23 rfl rfl) rfl
     (@Tropic.Step.cmp_link q4 q5 q9 q14 q70 q71))) _ q88 :); have q146 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q4 q19 _ _ q77 _ q78) _ q145 :); have q149 := (fun (q44 : ¬Tropic.Good q4 false false q10) => have q102 := (fun
     (q99 : Tropic.Good q4 true true q10) => q44 (Tropic.Step.sign_zero _ _ q101 q99) :); have q104 := (fun (q90 : ¬Tropic.Cmp q4 q5 q10 q16) => have q92 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q4 q19 9 q16 23 rfl rfl) q90 :); have q93 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) q92 3 :); have q97 := (Tropic.Lin.plus _ _ _ _ _ q93 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 10))) q96 :); have q98 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q91) _ q97 :); (Tropic.Lin.finish q4 q19 true q10 true (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.spot_intro q4 q19 11 q10 23 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 9)) 3)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 9))) 3) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))))) q98 0 (@Tropic.checked q4 q19 _ 23 rfl rfl) q102 :) :); have q105 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q19 11 q10 23 rfl rfl) _ _
     (Tropic.spot_intro q4 q19 9 q16 23 rfl rfl) (Classical.byContradiction q104) q44 (Tropic.Mag.twoMark q4 (Scale.v T)) :); have q110 := (fun (q53 : Tropic.Promo q4 true q17 (Scale.R.val (A p) * Scale.R.val (P p x.1 - P p p.h))) =>
     have q75 := (fun (q54 : Tropic.Good q4 false false (Scale.R.val (P p x.1) - Scale.R.val (P p p.h))) => Tropic.Step.cmp_link _ q5 _ _ (@Tropic.Step.promo_cmp q4 q17 _ _ q53) q73 (@Tropic.Step.prod_right q4 _ _ _ rfl q54) :);
     have q80 := (Tropic.Mag.ofUnit _ _ (Scale.v T) _ (@Tropic.Mag.ofMul q4 q19 _ _ (@Tropic.spot_intro q4 q19 13 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q4 q19 12 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q4 q19 14 _ 23 rfl rfl) rfl
     (@Tropic.Step.cmp_link q4 q5 q17 _ (@Tropic.Step.promo_cmp q4 q17 _ _ q53) q73)) :); have q81 := (Tropic.Mag.plus _ _ _ _ q80 _ (@Tropic.Mag.ofUnit q4 q19 _ _ (@Tropic.Mag.ofMul q4 q19 q10 _
     (@Tropic.spot_intro q4 q19 11 q10 23 rfl rfl) q17 _ (Tropic.spot_intro q4 q19 15 q17 23 rfl rfl) q14 _ (Tropic.spot_intro q4 q19 7 q14 23 rfl rfl) rfl (@Tropic.Step.cmp_link q4 q5 q9 q14 q70 q71))) :); have q86 := (fun
     (q84 : Tropic.Good q4 false false (Scale.R.val (A p))) => Tropic.Step.cmp_link _ q5 _ _ (@Tropic.Step.promo_cmp q4 q17 _ _ q53) q73 (@Tropic.Step.prod_left q4 _ _ _ rfl q84) :); have q87 := (Tropic.Mag.weak _ _ _ _ _ _ q82 _ _
     (Tropic.spot_intro q4 q19 9 q16 23 rfl rfl) q83 q86 (Tropic.Mag.rootMark q4 (Scale.v T)) :); have q106 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 q19 _ q5 q17 _ (Tropic.spot_intro q4 q19 15 q17 23 rfl rfl) _ _
     (@Tropic.spot_intro q4 q19 14 _ 23 rfl rfl) (@Tropic.Step.promo_cmp q4 q17 _ _ q53) q73 (Tropic.Mag.twoMark q4 (Scale.v T))) _ q105 :); have q107 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q87 _ q88) _
     (Tropic.Mag.plus _ _ _ _ q89 _ q106) :); have q108 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q79 _ q81) _ q107 :); have q109 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 q19 12 _ 23 rfl rfl) _ _
     (Tropic.spot_intro q4 q19 9 q16 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ t)) q75 _ q108 (@Tropic.checked q4 q19 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q109 :) :); have q111 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (@Tropic.spot_intro q4 q19 14 _ 23 rfl rfl) q110 :); have q112 := (Tropic.Lin.plus _ _ _ _ _ q52 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))) q111 :); have q129 := (fun (q113 : Tropic.Promo q4 true q17 (Scale.R.val
     (B p) * Scale.R.val q11)) => have q116 := (fun (q114 : Tropic.Good q4 false false (Scale.R.val (Qfee p x.2) - Scale.R.val (Qfee p p.l))) => Tropic.Step.cmp_link _ q5 _ _ (@Tropic.Step.promo_cmp q4 q17 _ _ q113) q73
     (@Tropic.Step.prod_right q4 _ _ _ rfl q114) :); have q117 := (Tropic.Mag.ofUnit _ _ (Scale.v T) _ (@Tropic.Mag.ofMul q4 q19 _ _ (@Tropic.spot_intro q4 q19 17 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q4 q19 16 _ 23 rfl rfl) _ _
     (@Tropic.spot_intro q4 q19 18 _ 23 rfl rfl) rfl (@Tropic.Step.cmp_link q4 q5 q17 _ (@Tropic.Step.promo_cmp q4 q17 _ _ q113) q73)) :); have q118 := (Tropic.Mag.plus _ _ _ _ q117 _ (@Tropic.Mag.ofUnit q4 q19 _ _
     (@Tropic.Mag.ofMul q4 q19 q10 _ (Tropic.spot_intro q4 q19 11 q10 23 rfl rfl) q17 _ (Tropic.spot_intro q4 q19 15 q17 23 rfl rfl) q14 _ (Tropic.spot_intro q4 q19 7 q14 23 rfl rfl) rfl (@Tropic.Step.cmp_link q4 q5 q9 q14 q70 q71))) :);
     have q123 := (fun (q121 : Tropic.Good q4 false false (Scale.R.val (B p))) => Tropic.Step.cmp_link _ q5 _ _ (@Tropic.Step.promo_cmp q4 q17 _ _ q113) q73 (@Tropic.Step.prod_left q4 _ _ _ rfl q121) :);
     have q124 := (Tropic.Mag.weak _ _ _ _ _ _ q119 _ _ (Tropic.spot_intro q4 q19 9 q16 23 rfl rfl) q120 q123 (Tropic.Mag.rootMark q4 (Scale.v T)) :); have q125 := (Tropic.Mag.plus _ _ _ _ q89 _ (@Tropic.Mag.plus q4 q19 _ _
     (@Tropic.Mag.weak q4 q19 _ q5 q17 _ (Tropic.spot_intro q4 q19 15 q17 23 rfl rfl) _ _ (@Tropic.spot_intro q4 q19 18 _ 23 rfl rfl) (@Tropic.Step.promo_cmp q4 q17 _ _ q113) q73 (Tropic.Mag.twoMark q4 (Scale.v T))) _ q105) :);
     have q126 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q124 _ q88) _ q125 :); have q127 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q79 _ q118) _ q126 :); have q128 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q4 q19 16 _ 23 rfl rfl) _ _ (Tropic.spot_intro q4 q19 9 q16 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ t)) q116 _ q127 (@Tropic.checked q4 q19 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q128 :) :);
     have q130 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q4 q19 18 _ 23 rfl rfl) q129 :); have q138 := (fun (q51 : ¬Tropic.Promo q4 true q17 q18) => have q131 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q4 q19 20 q18 23 rfl rfl) q51 :); have q132 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 18))) q130 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 20))) q131 :);
     (Tropic.Lin.finish q4 q19 true q17 true (Tropic.Pack.spot (Nat.pow 23 15)) (Tropic.spot_intro q4 q19 15 q17 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 23 14)) (Tropic.Pack.spot (Nat.pow 23 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 19)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 19)) (Tropic.Pack.spot (Nat.pow 23 20))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 15))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 20)))))
     (Tropic.Lin.plus _ _ _ _ _ q112 _ q132) 0 (@Tropic.checked q4 q19 _ 23 rfl rfl) q136 :) :); have q139 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q138) :); have q141 := (fun (q46 : ¬Tropic.Promo q4 true q18
     (Scale.R.val (rent G))) => have q50 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 21))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q45 q46) 2 :); (Tropic.Lin.finish q4 q19 true q18 true (Tropic.Pack.spot
     (Nat.pow 23 20)) (Tropic.spot_intro q4 q19 20 q18 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 20)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 23 21)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 21))) 2)) (Tropic.Lin.plus _ _ _ _ _ q49 _ q50) 0 (@Tropic.checked q4 q19 _ 23 rfl rfl) q139 :) :); have q142 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q141) :); have q143 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q138) :); have q144 := (Tropic.Step.cmp_link _ q5 _ _ q142 (Tropic.Step.cmp_link _ q5 _ _ q143 q73) :);
     have q147 := (Tropic.Mag.plus _ _ _ _ q146 _ (@Tropic.Mag.plus q4 q19 _ _ (@Tropic.Mag.plus q4 q19 _ _ q89 _ (@Tropic.Mag.weak q4 q19 _ q5 q17 _ (Tropic.spot_intro q4 q19 15 q17 23 rfl rfl) q18 _
     (Tropic.spot_intro q4 q19 20 q18 23 rfl rfl) q143 q73 (Tropic.Mag.twoMark q4 (Scale.v T)))) _ (@Tropic.Mag.plus q4 q19 _ _ q105 _ (@Tropic.Mag.weak q4 q19 _ q5 q18 _ (Tropic.spot_intro q4 q19 20 q18 23 rfl rfl) _ _ q45 q142
     (Tropic.Step.cmp_link _ q5 _ _ q143 q73) (Tropic.Mag.twoMark q4 (Scale.v T))))) :); have q148 := (Tropic.Mag.forceOut _ _ _ _ _ _ q45 _ _ (Tropic.spot_intro q4 q19 9 q16 23 rfl rfl) q27 q144 _ q147
     (@Tropic.checked q4 q19 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q148 :) :); have q150 := (Tropic.Step.prod_left q4 q10 q17 q14 rfl (Classical.byContradiction q149) :); have q152 := (fun (q43 : Tropic.Promo q4 true q9 q14) =>
     Tropic.Step.promo_sign _ _ _ _ q43 (Tropic.Step.of_zero q4 q14 true q150) :); have q153 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q19 7 q14 23 rfl rfl) q152 :); have q154 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 7))) q153 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q58 q61) :); have q155 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 3))) q42 _ q154 :); have q157 := (fun (q31 : ¬Tropic.Good q4 true true q9) => Tropic.Lin.finish q4 q19 true q9 true (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.spot_intro q4 q19 5 q9 23 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 7)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 1)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))))) (Tropic.Lin.plus _ _ _ _ _ q37 _ q155) 0 (@Tropic.checked q4 q19 _ 23 rfl rfl) q31 :); have q158 := (Tropic.Step.sign_zero _ q9
     (Tropic.Op.maxY q4 q6 q8) (Classical.byContradiction q157) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q30) q28 q158 :)
   exact Classical.byContradiction q160)

/-- Anchor high by spanning; low by pinching overlap. -/
def strict (a b c) := ((p.span a b c).1,(p.jam a b).2)

set_option maxHeartbeats 4000000 in
theorem channel {a b c}
    (u : p.Label 2 a) (w : p.Label 2 b) (z : p.Label 2 c)
    (ta : T.Tiny (1 - v.mass (a ⊔ b ⊔ c)).val)
    (tb : T.Tiny (v.mass (a ⊓ b)).val)
    (tc : T.Tiny (v.mass ((a ⊔ b) ⊓ c)).val) :
    (p.drop (p.strict a b c)).val ≤ₐ[T.v] 0 := by
  apply p.fair lo hi ((p.span_near u w z).mix (p.jam_near u w))
  have e : p.excess (p.strict a b c) ≤ p.excess (p.span a b c) + p.excess (p.jam a b) := by
    simp only [strict,excess]; (set_option backward.isDefEq.respectTransparency false in
                                let q2 := (P p (span p a b c).1 - P p p.h) ^ 2
                                let q3 := (Qfee p (jam p a b).2 - Qfee p p.l) ^ 2
                                let q4 := q2 + q3
                                let q5 := q2 + (Qfee p (span p a b c).2 - Qfee p p.l) ^ 2 + ((P p (jam p a b).1 - P p p.h) ^ 2 + q3)
                                have q6 := @Scale.instIsStrictOrderedRingR G
                                let q7 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q6 }
                                let q8 := Tropic.Op.sub q7 q4 q5
                                have q9 := Tropic.spot_intro q7 (({ base := 19, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q2) fun h => q3) (Tropic.fork q7 2 (fun h => q4) fun h => (Qfee p
                                                                      (span p a b c).2 - Qfee p p.l) ^ 2)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q2 + (Qfee p (span p a b c).2 - Qfee p p.l) ^ 2) fun h => (P p
                                  (jam p a b).1 - P p p.h) ^ 2) (Tropic.fork q7 6 (fun h => (P p (jam p a b).1 - P p p.h) ^ 2 + q3) (Tropic.fork q7 7 (fun h => q5) fun h => q8))) } : (Tropic.Basis q7)) :) 0 q2 19 rfl rfl
                                have q10 := Tropic.spot_intro q7 (({ base := 19, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q2) fun h => q3) (Tropic.fork q7 2 (fun h => q4) fun h => (Qfee p
                                                                       (span p a b c).2 - Qfee p p.l) ^ 2)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q2 + (Qfee p (span p a b c).2 - Qfee p p.l) ^ 2) fun h => (P p
                                  (jam p a b).1 - P p p.h) ^ 2) (Tropic.fork q7 6 (fun h => (P p (jam p a b).1 - P p p.h) ^ 2 + q3) (Tropic.fork q7 7 (fun h => q5) fun h => q8))) } : (Tropic.Basis q7)) :) 1 q3 19 rfl rfl
                                have q11 := Tropic.spot_intro q7 (({ base := 19, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q2) fun h => q3) (Tropic.fork q7 2 (fun h => q4) fun h => (Qfee p
                                                                       (span p a b c).2 - Qfee p p.l) ^ 2)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q2 + (Qfee p (span p a b c).2 - Qfee p p.l) ^ 2) fun h => (P p
                                  (jam p a b).1 - P p p.h) ^ 2) (Tropic.fork q7 6 (fun h => (P p (jam p a b).1 - P p p.h) ^ 2 + q3) (Tropic.fork q7 7 (fun h => q5) fun h => q8))) } : (Tropic.Basis q7)) :) 2 q4 19 rfl rfl
                                have q12 := Tropic.Lin.radd _ _ _ _ q9 _ _ q10 _ _ q11 (@Eq.refl (Scale.R G) q4)
                                have q13 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q7 _ q2 _ q9 _ _ (@Tropic.spot_intro q7 _ 3 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 4 _ 19 rfl rfl) rfl)
                                have q14 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 _ _ (@Tropic.Lin.radd q7 _ _ _ (@Tropic.spot_intro q7 _ 4 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 6 _ 19 rfl rfl) q5 _
                                  (@Tropic.spot_intro q7 _ 7 q5 19 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q7 _ _ (@Tropic.Lin.radd q7 _ q8 _ (@Tropic.spot_intro q7 _ 8 q8 19 rfl rfl) q5 _ (@Tropic.spot_intro q7 _ 7 q5 19 rfl rfl) q4 _ q11
                                  (@Tropic.Op.subRow q7 q4 q5)))
                                have q15 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 _ _ (@Tropic.Lin.radd q7 _ _ _ (@Tropic.spot_intro q7 _ 5 _ 19 rfl rfl) q3 _ q10 _ _ (@Tropic.spot_intro q7 _ 6 _ 19 rfl rfl) rfl)) _ q14
                                have q16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q12 _ q13) _ q15
                                have q17 := Tropic.spot_intro q7 (({ base := 19, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q2) fun h => q3) (Tropic.fork q7 2 (fun h => q4) fun h => (Qfee p
                                                                       (span p a b c).2 - Qfee p p.l) ^ 2)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q2 + (Qfee p (span p a b c).2 - Qfee p p.l) ^ 2) fun h => (P p
                                  (jam p a b).1 - P p p.h) ^ 2) (Tropic.fork q7 6 (fun h => (P p (jam p a b).1 - P p p.h) ^ 2 + q3) (Tropic.fork q7 7 (fun h => q5) fun h => q8))) } : (Tropic.Basis q7)) :) 3 ((Qfee p
                                  (span p a b c).2 - Qfee p p.l) ^ 2 :) 19 rfl rfl
                                have q18 := Tropic.Step.pow_even q7 (Qfee p (span p a b c).2 - Qfee p p.l) ((Qfee p (span p a b c).2 - Qfee p p.l) ^ 2 :) 1 rfl
                                have q19 := Tropic.spot_intro q7 (({ base := 19, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q2) fun h => q3) (Tropic.fork q7 2 (fun h => q4) fun h => (Qfee p
                                                                       (span p a b c).2 - Qfee p p.l) ^ 2)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q2 + (Qfee p (span p a b c).2 - Qfee p p.l) ^ 2) fun h => (P p
                                  (jam p a b).1 - P p p.h) ^ 2) (Tropic.fork q7 6 (fun h => (P p (jam p a b).1 - P p p.h) ^ 2 + q3) (Tropic.fork q7 7 (fun h => q5) fun h => q8))) } : (Tropic.Basis q7)) :) 5 ((P p
                                  (jam p a b).1 - P p p.h) ^ 2 :) 19 rfl rfl
                                have q20 := Tropic.Step.pow_even q7 (P p (jam p a b).1 - P p p.h) ((P p (jam p a b).1 - P p p.h) ^ 2 :) 1 rfl
                                have q21 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Lin.ofGood _ _ true q8 false _ _ q17 q18) (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Lin.ofGood _ _ true q8 false _ _ q19 q20)
                                have q22 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q16) _ q21
                                have q27 := fun (q1 : ¬q4 ≤ q5) => have q25 := (fun (q23 : Tropic.Good q7 true true q8) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q7 q4 q5) q23) :);
                                  (Tropic.Lin.finish q7 (({ base := 19, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q2) fun h => q3) (Tropic.fork q7 2 (fun h => q4) fun h => (Qfee p
                                                              (span p a b c).2 - Qfee p p.l) ^ 2)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q2 + (Qfee p (span p a b c).2 - Qfee p p.l) ^ 2) fun h => (P p (jam p a b).1 - P p p.h) ^ 2)
                                     (Tropic.fork q7 6 (fun h => (P p (jam p a b).1 - P p p.h) ^ 2 + q3) (Tropic.fork q7 7 (fun h => q5) fun h => q8))) } : (Tropic.Basis q7)) :) true q8 true (Tropic.Pack.spot (Nat.pow 19 8))
                                     (@Tropic.spot_intro _ _ 8 _ 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 1)))
                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap
                                     (Tropic.Pack.spot (Nat.pow 19 4)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap
                                     (Tropic.Pack.spot (Nat.pow 19 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap
                                     (Tropic.Pack.spot (Nat.pow 19 7))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 19 2)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 5)))) q22 0 (@Tropic.checked q7 _ _ 19 rfl rfl) q25 :)
                                exact Classical.byContradiction q27)
  change T.Tiny (p.excess (p.strict a b c)).val
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Scale.R.val (excess p (strict p a b c))
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 4)
   let q6 := @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 6) (Scale.R.val (rent G))
   have q7 := Tropic.Op.scaleMul q4 6 (Scale.R.val (rent G)) q6 1 6 rfl (Tropic.Op.castRow q4 6)
   let q8 := 1 - mass v (a ⊔ b ⊔ c)
   let q9 := mass v ((a ⊔ b) ⊓ c)
   let q10 := A p * q8 + B p * mass v (a ⊓ b) + B p * q9
   let q11 := Tropic.Step.one q4
   let q12 := @Tropic.Basis.mk q4 (nat_lit 19) (@Tropic.fork q4 (nat_lit 7) (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => Scale.R.val (rent G)) (Tropic.fork q4 2 (fun h => Scale.R.val (A p) * Scale.R.val q8)
     fun h => Scale.R.val (B p) * Scale.R.val (mass v (a ⊓ b)))) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Scale.R.val (A p * q8) + Scale.R.val (B p * mass v (a ⊓ b))) fun h => Scale.R.val (B p) * Scale.R.val q9) (Tropic.fork q4 6
     (fun h => Scale.R.val (A p * q8 + B p * mass v (a ⊓ b)) + Scale.R.val (B p * q9)) fun h => Scale.R.val q10 + Scale.R.val (6 * rent G)))) (@Tropic.fork q4 (nat_lit 11) (@Tropic.fork q4 (nat_lit 9) (Tropic.fork q4 8 (fun h =>
     Tropic.Op.sub q4 q2 (Scale.R.val q10 + Scale.R.val (6 * rent G))) fun h => q2) (@Tropic.fork q4 (nat_lit 10) (fun (h : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 1)
     (Scale.R.val (mass v (a ⊔ b ⊔ c)))) (fun h => q11))) (Tropic.fork q4 13 (Tropic.fork q4 12 (fun h => Scale.R.val (A p)) fun h => Scale.R.val (mass v (a ⊓ b))) (Tropic.fork q4 14 (fun h => Scale.R.val (B p)) fun h => Scale.R.val q9))))
   have q13 := Tropic.spot_intro q4 q12 1 (Scale.R.val (rent G)) 19 rfl rfl
   have q14 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q4 q12 0 q6 19 rfl rfl) _ _ q13 _ _ q7
   have q15 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzNeg _ _ _ q14)
   have q17 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v T) q11 (Scale.R.val (rent G))) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@budget G H κ C κ₂ E V O v tokens p T lo hi)))
   have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q4 q12 _ (@Tropic.Lin.radd q4 q12 _ _ (@Tropic.spot_intro q4 q12 2 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q4 q12 3 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q4 q12 4 _ 19 rfl rfl) rfl) _
     (@Tropic.Lin.radd q4 q12 _ _ (@Tropic.spot_intro q4 q12 4 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q4 q12 5 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q4 q12 6 _ 19 rfl rfl) rfl)) _ (@Tropic.Lin.rzPlus q4 q12 _ (@Tropic.Lin.radd q4 q12 _ _
     (@Tropic.spot_intro q4 q12 6 _ 19 rfl rfl) q6 _ (Tropic.spot_intro q4 q12 0 q6 19 rfl rfl) _ _ (@Tropic.spot_intro q4 q12 7 _ 19 rfl rfl) rfl) _ (@Tropic.Lin.radd q4 q12 _ _ (@Tropic.spot_intro q4 q12 8 _ 19 rfl rfl) _ _
     (@Tropic.spot_intro q4 q12 7 _ 19 rfl rfl) q2 _ (Tropic.spot_intro q4 q12 9 q2 19 rfl rfl) (@Tropic.Op.subRow q4 q2 _)))
   let q25 := Tropic.Step.two q4
   have q28 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q12 11 q11 19 rfl rfl)
   have q29 := Tropic.Mag.ofUnit _ _ (Scale.v T) _ (Tropic.Mag.negUnit _ _ _ q28)
   have q32 := Tropic.spot_intro q4 q12 12 (Scale.R.val (A p)) 19 rfl rfl
   have q33 := And.left (@And.right _ _ (@And.right _ _ (@budget G H κ C κ₂ E V O v tokens p T lo hi)))
   have q44 := Tropic.spot_intro q4 q12 13 (Scale.R.val (mass v (a ⊓ b))) 19 rfl rfl
   have q49 := Tropic.spot_intro q4 q12 14 (Scale.R.val (B p)) 19 rfl rfl
   have q50 := And.right (@And.right _ _ (@And.right _ _ (@budget G H κ C κ₂ E V O v tokens p T lo hi)))
   have q63 := Tropic.spot_intro q4 q12 15 (Scale.R.val q9) 19 rfl rfl
   have q78 := @Iff.mp (q2 ≤ Scale.R.val (q10 + 6 * rent G)) (Tropic.Good q4 true true (Tropic.Op.sub q4 q2 (Scale.R.val q10 + Scale.R.val (6 * rent G)))) (@Tropic.Op.leSub q4 q2 _) (@Iff.mp _ _ (@RTrop.le G _ _) (@LE.le.trans _ _ _ _ _ e
     (@protocol G H κ C κ₂ E V O v tokens p a b c u w z)))
   have q79 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (@Tropic.spot_intro q4 q12 8 _ 19 rfl rfl) q78
   have q83 := @excess_nn G H κ C κ₂ E V O v tokens p (strict p a b c)
   have q84 := @Iff.mp _ (Tropic.Good q4 true false q2) (@RTrop.le G 0 (excess p (strict p a b c))) q83
   have q97 := fun (q1 : ¬Scale.Tiny T q2) => have q23 := (fun (q22 : ¬Tropic.Cmp q4 (Scale.v T) q11 q2) => q1 (@Iff.mpr _ _ (@Iff.refl _) q22) :); have q24 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q23)
     (Tropic.Step.cmp_z _ _ _ _ q17) :); have q30 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q12 11 q11 19 rfl rfl) _ _ (Tropic.spot_intro q4 q12 9 q2 19 rfl rfl) (Classical.byContradiction q23) (Tropic.Step.cmp_z _ _ _ _ q17)
     (Tropic.Mag.rootMark q4 (Scale.v T)) :); have q41 := (fun (q20 : Tropic.Promo q4 true q2 (Scale.R.val (A p) * Scale.R.val q8)) => have q27 := (fun (q21 : @Tropic.Good q4 false false (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El
     (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 1) (Scale.R.val (mass v (a ⊔ b ⊔ c))))) => Tropic.Step.cmp_link _ q25 _ _ (@Tropic.Step.promo_cmp q4 q2 _ _ q20) q24 (@Tropic.Step.prod_right q4 _ _ _ rfl q21) :);
     have q31 := (Tropic.Mag.ofUnit _ _ (Scale.v T) _ (@Tropic.Mag.ofMul q4 q12 _ _ (@Tropic.spot_intro q4 q12 12 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q4 q12 10 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q4 q12 2 _ 19 rfl rfl) rfl
     (@Tropic.Step.cmp_link q4 q25 q2 _ (@Tropic.Step.promo_cmp q4 q2 _ _ q20) q24)) :); have q36 := (fun (q34 : Tropic.Good q4 false false (Scale.R.val (A p))) => Tropic.Step.cmp_link _ q25 _ _ (@Tropic.Step.promo_cmp q4 q2 _ _ q20) q24
     (@Tropic.Step.prod_left q4 _ _ _ rfl q34) :); have q37 := (Tropic.Mag.weak _ _ _ _ _ _ q32 _ _ (Tropic.spot_intro q4 q12 11 q11 19 rfl rfl) q33 q36 (Tropic.Mag.rootMark q4 (Scale.v T)) :); have q38 := (Tropic.Mag.plus _ _ _ _ q37 _
     (@Tropic.Mag.weak q4 q12 _ q25 q2 _ (Tropic.spot_intro q4 q12 9 q2 19 rfl rfl) _ _ (@Tropic.spot_intro q4 q12 2 _ 19 rfl rfl) (@Tropic.Step.promo_cmp q4 q2 _ _ q20) q24 (@Tropic.Mag.twoMark q4 _)) :);
     have q39 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q29 _ q30) _ (Tropic.Mag.plus _ _ _ _ q31 _ q38) :); have q40 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 q12 10 _ 19 rfl rfl) _ _
     (Tropic.spot_intro q4 q12 11 q11 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) ta) q27 _ q39 (@Tropic.checked q4 q12 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q40 :) :); have q42 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (@Tropic.spot_intro q4 q12 2 _ 19 rfl rfl) q41 :); have q58 := (fun (q43 : Tropic.Promo q4 true q2 (Scale.R.val (B p) * Scale.R.val (mass v (a ⊓ b)))) => have q47 := (fun (q45 : Tropic.Good q4 false false (Scale.R.val (mass v
     (a ⊓ b)))) => Tropic.Step.cmp_link _ q25 _ _ (@Tropic.Step.promo_cmp q4 q2 _ _ q43) q24 (@Tropic.Step.prod_right q4 _ _ _ rfl q45) :); have q48 := (Tropic.Mag.ofUnit _ _ (Scale.v T) _ (@Tropic.Mag.ofMul q4 q12 _ _
     (@Tropic.spot_intro q4 q12 14 _ 19 rfl rfl) _ _ q44 _ _ (@Tropic.spot_intro q4 q12 3 _ 19 rfl rfl) rfl (@Tropic.Step.cmp_link q4 q25 q2 _ (@Tropic.Step.promo_cmp q4 q2 _ _ q43) q24)) :); have q53 := (fun
     (q51 : Tropic.Good q4 false false (Scale.R.val (B p))) => Tropic.Step.cmp_link _ q25 _ _ (@Tropic.Step.promo_cmp q4 q2 _ _ q43) q24 (@Tropic.Step.prod_left q4 _ _ _ rfl q51) :); have q54 := (Tropic.Mag.weak _ _ _ _ _ _ q49 _ _
     (Tropic.spot_intro q4 q12 11 q11 19 rfl rfl) q50 q53 (Tropic.Mag.rootMark q4 (Scale.v T)) :); have q55 := (Tropic.Mag.plus _ _ _ _ q54 _ (@Tropic.Mag.weak q4 q12 _ q25 q2 _ (Tropic.spot_intro q4 q12 9 q2 19 rfl rfl) _ _
     (@Tropic.spot_intro q4 q12 3 _ 19 rfl rfl) (@Tropic.Step.promo_cmp q4 q2 _ _ q43) q24 (@Tropic.Mag.twoMark q4 _)) :); have q56 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q29 _ q30) _ (Tropic.Mag.plus _ _ _ _ q48 _ q55) :);
     have q57 := (Tropic.Mag.forceOut _ _ _ _ _ _ q44 _ _ (Tropic.spot_intro q4 q12 11 q11 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) tb) q47 _ q56 (@Tropic.checked q4 q12 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q57 :) :);
     have q59 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q4 q12 3 _ 19 rfl rfl) q58 :); have q60 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) q42 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 19 3))) q59 :); have q61 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q2 _ q19) _ q60 :); have q75 := (fun (q62 : Tropic.Promo q4 true q2 (Scale.R.val (B p) * Scale.R.val q9)) => have q66 := (fun
     (q64 : Tropic.Good q4 false false (Scale.R.val q9)) => Tropic.Step.cmp_link _ q25 _ _ (@Tropic.Step.promo_cmp q4 q2 _ _ q62) q24 (@Tropic.Step.prod_right q4 _ _ _ rfl q64) :); have q67 := (Tropic.Mag.ofUnit _ _ (Scale.v T) _
     (@Tropic.Mag.ofMul q4 q12 _ _ q49 _ _ q63 _ _ (@Tropic.spot_intro q4 q12 5 _ 19 rfl rfl) rfl (@Tropic.Step.cmp_link q4 q25 q2 _ (@Tropic.Step.promo_cmp q4 q2 _ _ q62) q24)) :); have q70 := (fun (q68 : Tropic.Good q4 false false
     (Scale.R.val (B p))) => Tropic.Step.cmp_link _ q25 _ _ (@Tropic.Step.promo_cmp q4 q2 _ _ q62) q24 (@Tropic.Step.prod_left q4 _ _ _ rfl q68) :); have q71 := (Tropic.Mag.weak _ _ _ _ _ _ q49 _ _
     (Tropic.spot_intro q4 q12 11 q11 19 rfl rfl) q50 q70 (Tropic.Mag.rootMark q4 (Scale.v T)) :); have q72 := (Tropic.Mag.plus _ _ _ _ q71 _ (@Tropic.Mag.weak q4 q12 _ q25 q2 _ (Tropic.spot_intro q4 q12 9 q2 19 rfl rfl) _ _
     (@Tropic.spot_intro q4 q12 5 _ 19 rfl rfl) (@Tropic.Step.promo_cmp q4 q2 _ _ q62) q24 (@Tropic.Mag.twoMark q4 _)) :); have q73 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q29 _ q30) _ (Tropic.Mag.plus _ _ _ _ q67 _ q72) :);
     have q74 := (Tropic.Mag.forceOut _ _ _ _ _ _ q63 _ _ (Tropic.spot_intro q4 q12 11 q11 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) tc) q66 _ q73 (@Tropic.checked q4 q12 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q74 :) :);
     have q76 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q4 q12 5 _ 19 rfl rfl) q75 :); have q86 := (fun (q82 : Tropic.Good q4 true true q2) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q23)
     (Tropic.Step.cmp_z _ _ _ _ q17) (Tropic.Step.sign_zero _ _ q84 q82) :); have q88 := (fun (q18 : ¬Tropic.Promo q4 true q2 q6) => have q77 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q12 0 q6 19 rfl rfl) q18 :);
     have q80 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) q77 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))) q79 :); have q81 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 19 5))) q76 _ q80 :); (Tropic.Lin.finish q4 q12 true q2 true (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.spot_intro q4 q12 9 q2 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4))
     (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 19 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8)))))) (Tropic.Lin.plus _ _ _ _ _ q61 _ q81) 0 (@Tropic.checked q4 q12 _ 19 rfl rfl) q86 :) :); have q89 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q88) :);
     have q93 := (fun (q16 : Tropic.Promo q4 true q6 (Scale.R.val (rent G))) => have q90 := (Tropic.Step.cmp_link _ q25 _ _ (Tropic.Step.promo_cmp _ _ _ _ q16) (Tropic.Step.cmp_link _ q25 _ _ q89 q24) :);
     have q91 := (Tropic.Mag.plus _ _ _ _ q30 _ (@Tropic.Mag.plus q4 q12 _ _ (@Tropic.Mag.weak q4 q12 _ q25 q2 _ (Tropic.spot_intro q4 q12 9 q2 19 rfl rfl) q6 _ (Tropic.spot_intro q4 q12 0 q6 19 rfl rfl) q89 q24
     (@Tropic.Mag.twoMark q4 _)) _ (@Tropic.Mag.weak q4 q12 _ q25 q6 _ (Tropic.spot_intro q4 q12 0 q6 19 rfl rfl) _ _ q13 (Tropic.Step.promo_cmp _ _ _ _ q16) (Tropic.Step.cmp_link _ q25 _ _ q89 q24) (@Tropic.Mag.twoMark q4 _))) :);
     have q92 := (Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ (Tropic.spot_intro q4 q12 11 q11 19 rfl rfl) q17 q90 _ q91 (@Tropic.checked q4 q12 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q92 :) :); have q94 := (Tropic.Lin.times _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q13 q93) 6 :); have q95 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q88) :);
     (Tropic.Lin.finish q4 q12 true q6 true (Tropic.Pack.spot (Nat.pow 19 0)) (@Tropic.spot_intro _ _ 0 _ 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 0)) 1)
        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 1)) 6)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))) 6)) (Tropic.Lin.plus _ _ _ _ _ q15 _ q94) 0
        (@Tropic.checked q4 q12 _ 19 rfl rfl) q95 :)
   exact Classical.byContradiction q97)

def trimBy (a) := (p.h, p.l ⊔ a)

omit lo hi in
theorem charge_len {a} (u : p.Label 2 a) :
    p.drop (p.trimBy a) ≤ G.res (Q 0) * v.mass a + 6 * rent G := by
  have m := (p.narrow_near u).R
  have n := (p.wide_near u).R
  have z := u.diag.R
  have c := (p.price_comp (a := p.l) (b := a) p.zl z.z₂ m.z₂ n.z₂).2
  have nn : 0 ≤ p.Qfee (p.l ⊓ a) := add_nonneg (p.nn m.z₂) (v.mass_nn _)
  have qa : p.Qfee a = v.mass a := by simp [Qfee,low,u.zero]
  have h : p.Near 5 (p.trimBy a) := (p.idle 5).mix n
  apply (p.pay h).trans
  simp only [trimBy, sub_self, mul_zero, zero_add, mul_add]
  apply add_le_add
  · have b : p.coef * p.B ≤ G.res (Q 0) := by
      apply (mul_le_mul p.coef_range.2 p.Br.2 p.Br.1 (by norm_num)).trans
      have := p.cost_pos
      unfold fineRate at *
      linarith only [this]
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right b (v.mass_nn _)).trans' (by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg p.coef_range.1 p.Br.1)
      linarith only [c,nn,qa])
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [p.coef_range.2]) (rent_nn v.coarse)

set_option maxHeartbeats 4000000 in
theorem len_price {a} (u : p.Label 2 a) :
    (p.drop (p.trimBy a)).val ≤ₐ[T.v] Q 0 * (v.mass a).val := by
  have c := v.coarse; unfold ledgerD at c
  have e : (G.res (Q 0)).val * (v.mass a).val =ₐ[T.v] Q 0 * (v.mass a).val := by
    have e : (G.res (Q 0)).val =ₐ[T.v] Q 0 := by (set_option backward.isDefEq.respectTransparency false in
                                                  let q2 := Q 0
                                                  let q3 := Scale.R.val (Scale.res G q2)
                                                  have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                  let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                  let q7 := Tropic.Step.one q6
                                                  let q9 := q2 - q3
                                                  let q11 := Tropic.Step.two q6
                                                  let q12 := q3 - q2
                                                  let q13 := Scale.v (QS 510000000)
                                                  let q14 := Tropic.Step.cost q6 q13
                                                  let q15 := Q 509999900
                                                  have q16 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                  let q17 := Tropic.Step.cost q6 (Scale.v T)
                                                  let q18 := Tropic.Step.cost q6 (Scale.v (QS 100))
                                                  let q19 : (Tropic.Basis q6) := { base := 11, env := Tropic.fork q6 10 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q14) fun h => q7) (Tropic.fork q6 2 (fun h => q13)
                                                                                     (Tropic.fork q6 3 (fun h => q2) fun h => Tropic.Step.cost q6 q2))) (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h => Q 100) (Tropic.fork q6 6 (fun h =>
                                                                                     Tropic.Step.cost q6 (Q 100)) fun h => q15)) (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 q15) (Tropic.fork q6 9 (fun h => Q 510000000) fun h => 2))))
                                                                                     (Tropic.fork q6 15 (Tropic.fork q6 12 (Tropic.fork q6 11 (fun h => Tropic.Op.sub q6 2 q13) fun h => Tropic.Step.cost q6 (Q 510000000)) (Tropic.fork q6 13
                                                    (fun h => q17) (Tropic.fork q6 14 (fun h => Scale.v T) fun h => q9))) (Tropic.fork q6 18 (Tropic.fork q6 16 (fun h => q12) (Tropic.fork q6 17 (fun h => q18) fun h => Scale.v (QS 100)))
                                                    (Tropic.fork q6 19 (fun h => Tropic.Op.sub q6 2 (Scale.v (QS 100))) (Tropic.fork q6 20 (fun h => Tropic.Op.sub q6 2 (Scale.v T)) fun h => q3)))) }
                                                  have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q19 16 q12 11 rfl rfl) _ _ (Tropic.spot_intro q6 q19 3 q2 11 rfl rfl) _ _ (Tropic.spot_intro q6 q19 21 q3 11 rfl rfl)
                                                    (Tropic.Op.subRow q6 q3 q2)
                                                  have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q19 15 q9 11 rfl rfl) _ _ (Tropic.spot_intro q6 q19 21 q3 11 rfl rfl) _ _ (Tropic.spot_intro q6 q19 3 q2 11 rfl rfl)
                                                    (Tropic.Op.subRow q6 q2 q3)
                                                  have q22 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q20) _ (Tropic.Lin.rzNeg _ _ _ q21)
                                                  have q27 := @Nat.le_of_ble_eq_true (Nat.succ 509999900) 510000000 rfl
                                                  have q28 := @Iff.mp _ (¬Tropic.Cmp q6 q15 (Q 510000000) q7) (@Iff.refl _) (Q_gap q27)
                                                  have q29 := Tropic.Step.cmp_link q6 q13 (Q 510000000) q7 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q28)
                                                  have q34 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q19 1 q7 11 rfl rfl)
                                                  have q35 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q34)
                                                  have q36 := Tropic.spot_intro q6 q19 14 (Scale.v T) 11 rfl rfl
                                                  have q39 := Q_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 100 rfl)
                                                  have q40 := @Iff.mp _ (¬Tropic.Cmp q6 q2 (Q 100) q7) (@Iff.refl _) q39
                                                  have q41 := Tropic.Mag.ofUnit _ _ q11 _ (Tropic.Mag.negUnit _ _ _ q34)
                                                  have q44 := fun (q42 : Tropic.Good q6 false false q18) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q42)
                                                  have q48 := @Iff.mp _ (¬Tropic.Cmp q6 q11 (Q 100) q7) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                                  have q49 := Tropic.checked q6 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus
                                                    (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) 11 rfl rfl
                                                  have q51 := fun (q38 : Tropic.Cmp q6 q11 q18 q7) => have q45 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q19 17 q18 11 rfl rfl) _ _
                                                    (Tropic.spot_intro q6 q19 1 q7 11 rfl rfl) q38 q44 (Tropic.Mag.rootMark q6 q11) :); have q46 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q19 17 q18 11 rfl rfl) _
                                                    (Tropic.Mag.plus _ _ _ _ q41 _ q45) (@Tropic.checked q6 q19 _ 11 rfl rfl) :); have q47 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q19 5 (Q 100) 11 rfl rfl) _ _
                                                    (Tropic.spot_intro q6 q19 1 q7 11 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q40) q46 :); have q50 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                    (Tropic.spot_intro q6 q19 1 q7 11 rfl rfl) _ _ (Tropic.spot_intro q6 q19 5 (Q 100) 11 rfl rfl) q48 q29 _ q47 q49 :); (Tropic.Mag.finish _ _ q50 :)
                                                  have q52 := Tropic.spot_intro q6 q19 18 (Scale.v (QS 100)) 11 rfl rfl
                                                  have q54 := Tropic.Lin.ofZero _ _ true q7 _ (@Tropic.Lin.rzPlus q6 q19 _ (@Tropic.Lin.rscale q6 q19 _ _ (@Tropic.spot_intro q6 q19 10 _ 11 rfl rfl) q7 _
                                                    (Tropic.spot_intro q6 q19 1 q7 11 rfl rfl) 1 2 (@Tropic.Op.castRow q6 2)) _ (@Tropic.Lin.radd q6 q19 _ _ (@Tropic.spot_intro q6 q19 19 _ 11 rfl rfl) _ _ q52 _ _
                                                    (@Tropic.spot_intro q6 q19 10 _ 11 rfl rfl) (@Tropic.Op.subRow q6 _ _)))
                                                  have q55 := Tropic.spot_intro q6 q19 19 (Tropic.Op.sub q6 2 (Scale.v (QS 100))) 11 rfl rfl
                                                  have q56 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 2 (Scale.v (QS 100)))) (Tropic.Op.leSub q6 2 (Scale.v (QS 100))) (Scale.two_le (QS 100))
                                                  have q59 := fun (q53 : ¬Tropic.Promo q6 true q7 (Scale.v (QS 100))) => have q57 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 18)))
                                                    (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q52 q53) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 19))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q55 q56) :);
                                                    (Tropic.Lin.finish q6 q19 true q7 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q6 q19 1 q7 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                       (Tropic.Pack.spot (Nat.pow 11 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 19))
                                                       (Tropic.Pack.spot (Nat.pow 11 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 18))) (Tropic.Pack.swap
                                                       (Tropic.Pack.spot (Nat.pow 11 19))))) (Tropic.Lin.plus _ _ _ _ _ q54 _ q57) 1 (@Tropic.checked q6 q19 _ 11 rfl rfl) (Tropic.Step.pos_one q6) :)
                                                  have q60 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q59)
                                                  have q63 := fun (q61 : Tropic.Good q6 false false q17) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q61)
                                                  have q67 := Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q6 q19 17 q18 11 rfl rfl) _ _ q52 (Tropic.Step.cost_ub _ _ q51) q44 (Tropic.Mag.rootMark q6 q11)
                                                  have q73 := fun (q37 : Tropic.Cmp q6 q11 q17 q7) => have q64 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q19 13 q17 11 rfl rfl) _ _
                                                    (Tropic.spot_intro q6 q19 1 q7 11 rfl rfl) q37 q63 (Tropic.Mag.rootMark q6 q11) :); have q65 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q19 13 q17 11 rfl rfl) _
                                                    (Tropic.Mag.plus _ _ _ _ q41 _ q64) (@Tropic.checked q6 q19 _ 11 rfl rfl) :); have q66 := (Tropic.Mag.weak _ _ _ _ _ _ q52 _ _ (Tropic.spot_intro q6 q19 1 q7 11 rfl rfl) lo
                                                    (Tropic.Step.cmp_link _ q11 _ _ q60 q29) q65 :); have q68 := (Tropic.Mag.plus _ _ _ _ q41 _ (Tropic.Mag.plus _ _ _ _ q66 _ q67) :); have q69 := (Tropic.Mag.forceMark _ _ _ _ _
                                                    (Tropic.spot_intro q6 q19 17 q18 11 rfl rfl) _ q68 (@Tropic.checked q6 q19 _ 11 rfl rfl) :); have q70 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q6 q19 17 q18 11 rfl rfl) q69 :);
                                                    have q71 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q11 _ q34) _ q70 :); have q72 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q19 1 q7 11 rfl rfl) _ _
                                                    (Tropic.spot_intro q6 q19 17 q18 11 rfl rfl) q51 q29 _ q71 (@Tropic.checked q6 q19 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q72 :)
                                                  have q74 := Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q6 q19 13 q17 11 rfl rfl) _ _ q36 (Tropic.Step.cost_ub _ _ q73) q63 (Tropic.Mag.twoMark q6 (Scale.v G))
                                                  have q76 := Tropic.Lin.ofZero _ _ true q7 _ (@Tropic.Lin.rzPlus q6 q19 _ (@Tropic.Lin.rscale q6 q19 _ _ (@Tropic.spot_intro q6 q19 10 _ 11 rfl rfl) q7 _
                                                    (Tropic.spot_intro q6 q19 1 q7 11 rfl rfl) 1 2 (@Tropic.Op.castRow q6 2)) _ (@Tropic.Lin.radd q6 q19 _ _ (@Tropic.spot_intro q6 q19 20 _ 11 rfl rfl) _ _ q36 _ _
                                                    (@Tropic.spot_intro q6 q19 10 _ 11 rfl rfl) (@Tropic.Op.subRow q6 _ _)))
                                                  have q77 := Tropic.spot_intro q6 q19 20 (Tropic.Op.sub q6 2 (Scale.v T)) 11 rfl rfl
                                                  have q78 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 2 (Scale.v T))) (Tropic.Op.leSub q6 2 (Scale.v T)) (Scale.two_le T)
                                                  have q81 := fun (q75 : ¬Tropic.Promo q6 true q7 (Scale.v T)) => have q79 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 14)))
                                                    (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q36 q75) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 20))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q77 q78) :);
                                                    (Tropic.Lin.finish q6 q19 true q7 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q6 q19 1 q7 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                       (Tropic.Pack.spot (Nat.pow 11 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 20))
                                                       (Tropic.Pack.spot (Nat.pow 11 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 14))) (Tropic.Pack.swap
                                                       (Tropic.Pack.spot (Nat.pow 11 20))))) (Tropic.Lin.plus _ _ _ _ _ q76 _ q79) 1 (@Tropic.checked q6 q19 _ 11 rfl rfl) (Tropic.Step.pos_one q6) :)
                                                  have q82 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q81)
                                                  have q83 := Tropic.Mag.weak _ _ _ _ _ _ q36 _ _ (Tropic.spot_intro q6 q19 1 q7 11 rfl rfl) (@And.left _ _ (@budget G H κ C κ₂ E V O v tokens p T lo hi))
                                                    (Tropic.Step.cmp_link _ q11 _ _ q82 q29) (Tropic.Mag.rootMark q6 (Scale.v G))
                                                  have q84 := Tropic.Mag.plus _ _ _ _ q35 _ (Tropic.Mag.plus _ _ _ _ q74 _ q83)
                                                  have q85 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q19 13 q17 11 rfl rfl) _ q84 (@Tropic.checked q6 q19 _ 11 rfl rfl)
                                                  have q92 := Tropic.spot_intro q6 q19 4 (Tropic.Step.cost q6 q2) 11 rfl rfl
                                                  have q93 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v G) q2) (Q 100)) q15)
                                                  have q94 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q93)
                                                  have q95 := Tropic.Mag.marked _ _ _ _ _ q92 (Tropic.Mag.rightMark _ _ _ _ q94)
                                                  have q98 := fun (q96 : Tropic.Good q6 false false q2) => @Iff.mp (0 < q2) (¬Tropic.Good q6 true true q2) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q2) (@And.left _ _ (@Q_large _))
                                                    (Tropic.Step.of_zero q6 q2 true q96)
                                                  have q99 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v G) q2) (Q 100)) q15)
                                                  have q100 := Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q6 q19 3 q2 11 rfl rfl) _ _ q92 (Tropic.Step.cost_lb q6 q2) q98 q99
                                                  have q101 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q19 _ _ q34) _ (Tropic.Mag.plus _ _ _ _ q95 _ q100)
                                                  have q103 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q19 _ _ q34) _ (@Tropic.Mag.plus q6 q19 _ _ (@Tropic.Mag.marked q6 q19 _ _ _ (@Tropic.spot_intro q6 q19 6 _ 11 rfl rfl)
                                                    (@Tropic.Mag.rightMark q6 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q93))) _ (@Tropic.Mag.weak q6 q19 _ q11 _ _ (Tropic.spot_intro q6 q19 5 (Q 100) 11 rfl rfl) _ _
                                                    (@Tropic.spot_intro q6 q19 6 _ 11 rfl rfl) (@Tropic.Step.cost_lb q6 _) (Tropic.Step.cmp_z _ _ _ _ q40) q99))
                                                  have q104 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q19 1 q7 11 rfl rfl) _ _ (Tropic.spot_intro q6 q19 5 (Q 100) 11 rfl rfl) q40 q29 _ q103
                                                    (@Tropic.checked q6 q19 _ 11 rfl rfl)
                                                  have q105 := @Nat.le_of_ble_eq_true (Nat.succ 100) 509999900 rfl
                                                  have q106 := @Iff.mp _ (¬Tropic.Cmp q6 (Q 100) q15 q7) (@Iff.refl _) (Q_gap q105)
                                                  have q107 := Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q6 q19 7 q15 11 rfl rfl) _ _ (@Tropic.spot_intro q6 q19 8 _ 11 rfl rfl) (Tropic.Step.cost_lb q6 q15)
                                                    (Tropic.Step.cmp_z _ _ _ _ q106) q99
                                                  have q108 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q19 _ q15 _ (@Tropic.spot_intro q6 q19 8 _ 11 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ q15 q93)) _ q107
                                                  have q109 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q19 _ _ q34) _ q108
                                                  have q110 := Tropic.checked q6 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus
                                                    (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 8)) (Tropic.Pack.swap
                                                    (Tropic.Pack.spot (Nat.pow 11 7))))))) 11 rfl rfl
                                                  have q111 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q19 1 q7 11 rfl rfl) _ _ (Tropic.spot_intro q6 q19 7 q15 11 rfl rfl) q106 q29 _ q109 q110
                                                  have q113 := Tropic.spot_intro q6 q19 9 (Q 510000000) 11 rfl rfl
                                                  have q115 := Tropic.Lin.ofZero _ _ true q7 _ (@Tropic.Lin.rzPlus q6 q19 _ (@Tropic.Lin.rscale q6 q19 _ _ (@Tropic.spot_intro q6 q19 10 _ 11 rfl rfl) q7 _
                                                    (Tropic.spot_intro q6 q19 1 q7 11 rfl rfl) 1 2 (@Tropic.Op.castRow q6 2)) _ (@Tropic.Lin.radd q6 q19 _ _ (@Tropic.spot_intro q6 q19 11 _ 11 rfl rfl) q13 _
                                                    (Tropic.spot_intro q6 q19 2 q13 11 rfl rfl) _ _ (@Tropic.spot_intro q6 q19 10 _ 11 rfl rfl) (@Tropic.Op.subRow q6 _ q13)))
                                                  have q117 := Tropic.spot_intro q6 q19 11 (Tropic.Op.sub q6 2 q13) 11 rfl rfl
                                                  have q118 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 2 q13)) (Tropic.Op.leSub q6 2 q13) (Scale.two_le (QS 510000000))
                                                  have q121 := fun (q114 : ¬Tropic.Promo q6 true q7 q13) => have q116 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q19 2 q13 11 rfl rfl) q114 :);
                                                    have q119 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q116 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 11)))
                                                    (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q117 q118) :); (Tropic.Lin.finish q6 q19 true q7 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q6 q19 1 q7 11 rfl rfl) (Tropic.Pack.plus
                                                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                        (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 11)) (Tropic.Pack.spot
                                                                                                        (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                        (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 11))))) (Tropic.Lin.plus _ _ _ _ _ q115 _ q119) 1
                                                                                                        (@Tropic.checked q6 q19 _ 11 rfl rfl) (Tropic.Step.pos_one q6) :)
                                                  have q122 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q121)
                                                  have q123 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q19 2 q13 11 rfl rfl) _ _ (Tropic.spot_intro q6 q19 1 q7 11 rfl rfl) c (Tropic.Step.cmp_link _ q11 _ _ q122 q29)
                                                    (@Tropic.Mag.leftMark q6 _ _ q2 q94)
                                                  have q125 := Tropic.Mag.ofUnit _ _ q15 _ (Tropic.Mag.negUnit _ _ _ q34)
                                                  have q131 := Tropic.Mag.ofUnit _ _ q15 _ q34
                                                  have q133 := fun (q126 : Tropic.Cmp q6 q11 (Tropic.Step.cost q6 (Q 510000000)) q7) => have q127 := (Tropic.Mag.plus _ _ _ _ q125 _ (@Tropic.Mag.weak q6 q19 q15 q11 _ _
                                                    (@Tropic.spot_intro q6 q19 12 _ 11 rfl rfl) q7 _ (Tropic.spot_intro q6 q19 1 q7 11 rfl rfl) q126 (@Tropic.Step.cmp_link q6 q11 _ _ (@Tropic.Step.cost_lb q6 _)
                                                    (Tropic.Step.cmp_z _ _ _ _ q28)) (@Tropic.Mag.twoMark q6 q15)) :); have q128 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 q19 12 _ 11 rfl rfl) _ q127
                                                    (@Tropic.checked q6 q19 _ 11 rfl rfl) :); have q129 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q19 12 _ 11 rfl rfl) q128 :); have q130 := (Tropic.Mag.plus _ _ _ _ q129 _
                                                    (@Tropic.Mag.weak q6 q19 q15 q11 _ _ q113 _ _ (@Tropic.spot_intro q6 q19 12 _ 11 rfl rfl) (@Tropic.Step.cost_lb q6 _) (Tropic.Step.cmp_z _ _ _ _ q28) (@Tropic.Mag.twoMark q6 q15)) :);
                                                    have q132 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q19 1 q7 11 rfl rfl) _ _ q113 q28 q29 _ (Tropic.Mag.plus _ _ _ _ q131 _ q130) (@Tropic.checked q6 q19 _ 11 rfl rfl) :);
                                                    (Tropic.Mag.finish _ _ q132 :)
                                                  have q134 := Tropic.Mag.weak _ _ _ q11 _ _ (@Tropic.spot_intro q6 q19 12 _ 11 rfl rfl) _ _ q113 (Tropic.Step.cost_ub _ _ q133) (@Tropic.Step.cmp_link q6 q11 _ _ (@Tropic.Step.cost_lb q6 _)
                                                    (Tropic.Step.cmp_z _ _ _ _ q28)) (Tropic.Mag.twoMark q6 q15)
                                                  have q137 := fun (q135 : Tropic.Good q6 false false q14) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q135)
                                                  have q146 := fun (q124 : Tropic.Cmp q6 q11 q14 q7) => have q138 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q19 0 q14 11 rfl rfl) _ _
                                                    (Tropic.spot_intro q6 q19 1 q7 11 rfl rfl) q124 q137 (Tropic.Mag.twoMark q6 q15) :); have q139 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q19 0 q14 11 rfl rfl) _
                                                    (Tropic.Mag.plus _ _ _ _ q125 _ q138) (@Tropic.checked q6 q19 _ 11 rfl rfl) :); have q140 := (Tropic.Mag.weak _ _ _ _ _ _ q113 _ _ (Tropic.spot_intro q6 q19 1 q7 11 rfl rfl)
                                                    (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q28) q139 :); have q141 := (Tropic.Mag.plus _ _ _ _ q125 _ (Tropic.Mag.plus _ _ _ _ q134 _ q140) :);
                                                    have q142 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 q19 12 _ 11 rfl rfl) _ q141 (@Tropic.checked q6 q19 _ 11 rfl rfl) :); have q143 := (Tropic.Mag.marked _ _ _ _ _
                                                    (@Tropic.spot_intro q6 q19 12 _ 11 rfl rfl) q142 :); have q144 := (Tropic.Mag.plus _ _ _ _ q143 _ (@Tropic.Mag.weak q6 q19 q15 q11 _ _ q113 _ _ (@Tropic.spot_intro q6 q19 12 _ 11 rfl rfl)
                                                    (@Tropic.Step.cost_lb q6 _) (Tropic.Step.cmp_z _ _ _ _ q28) (Tropic.Mag.twoMark q6 q15)) :); have q145 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                    (Tropic.spot_intro q6 q19 1 q7 11 rfl rfl) _ _ q113 q28 q29 _ (Tropic.Mag.plus _ _ _ _ q131 _ q144) (@Tropic.checked q6 q19 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q145 :)
                                                  have q147 := Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q6 q19 0 q14 11 rfl rfl) _ _ (Tropic.spot_intro q6 q19 2 q13 11 rfl rfl) (Tropic.Step.cost_ub _ _ q146) q137 q99
                                                  have q148 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q19 _ _ (Tropic.Mag.negUnit _ _ _ q34)) _ (Tropic.Mag.plus _ _ _ _ q123 _ q147)
                                                  have q149 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q19 0 q14 11 rfl rfl) _ q148 (@Tropic.checked q6 q19 _ 11 rfl rfl)
                                                  have q150 := Tropic.Mag.weak _ _ _ _ _ _ q113 _ _ (Tropic.spot_intro q6 q19 1 q7 11 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q28) q149
                                                  have q151 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q19 1 q7 11 rfl rfl) _ _ q113 q28 q29 _ q150 (@Tropic.checked q6 q19 _ 11 rfl rfl)
                                                  have q153 := fun (q1 : ¬AlmostEq (Scale.v T) q3 q2) => have q26 := (fun (q25 : ¬Tropic.Cmp q6 (Scale.v T) q7 q12) => q1 (@Iff.mpr _ _ (@Iff.refl _) q25) :);
                                                    have q30 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q26) q29 :); have q32 := (fun (q10 : ¬Tropic.Cmp q6 q11 q12 q9) =>
                                                    have q23 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q19 15 q9 11 rfl rfl) q10 :); have q24 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q12 _ q22)
                                                    (Tropic.Pack.spot (Nat.pow 11 15)) q23 :); (Tropic.Lin.finish q6 q19 false q12 true (Tropic.Pack.spot (Nat.pow 11 16)) (@Tropic.spot_intro q6 _ 16 q12 11 rfl rfl) (Tropic.Pack.plus
                                                    (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 16)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 11 21))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 15)) (Tropic.Pack.spot (Nat.pow 11 21))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 11 3)))))) (Tropic.Pack.spot (Nat.pow 11 15))) q24 0 (@Tropic.checked q6 q19 _ 11 rfl rfl) q30 :) :); have q33 := (Tropic.Step.cmp_link _ _ _ _
                                                    (Classical.byContradiction q32) q30 :); have q86 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q19 1 q7 11 rfl rfl) _ _ (Tropic.spot_intro q6 q19 16 q12 11 rfl rfl)
                                                    (Classical.byContradiction q26) q29 q85 :); have q87 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q19 16 q12 11 rfl rfl) _ _ (Tropic.spot_intro q6 q19 15 q9 11 rfl rfl)
                                                    (Classical.byContradiction q32) q30 (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q89 := (fun (q8 : ¬Tropic.Cmp q6 (Scale.v G) q7 q9) => have q88 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                    (@Tropic.spot_intro q6 _ 15 q9 11 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 1 q7 11 rfl rfl) q8 q33 _ (Tropic.Mag.plus _ _ _ _ q86 _ q87) (@Tropic.checked q6 q19 _ 11 rfl rfl) :);
                                                    (Tropic.Mag.finish _ _ q88 :) :); have q91 := (fun (q4 : Tropic.Cmp q6 (Scale.v G) q2 q7) => @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 q9) (@Iff.refl _) (@Tropic.Op.impApp _ _
                                                    (@Scale.res_approx G q2) q4) (Classical.byContradiction q89) :); have q102 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) _ _
                                                    (@Tropic.spot_intro _ _ 3 q2 11 rfl rfl) q91 q29 _ q101 (@Tropic.checked q6 q19 _ 11 rfl rfl) :); have q112 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q102 q104) q111 :);
                                                    (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q112 q151) :)
                                                  exact Classical.byContradiction q153)
    change T.Tiny (_ - _)
    rw [← sub_mul]
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := Scale.R.val (Scale.res G (Q 0)) - Q 0
     let q3 := Scale.R.val (mass v a)
     let q4 := q2 * q3
     have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
     let q9 := Tropic.Step.one q7
     have q11 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v T) q9 q2) (@Iff.refl _) e
     have q14 := Tropic.spot_intro q7 ({ base := 11, env := Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q2) fun h => q9) (Tropic.fork q7 2 (fun h => q3) (Tropic.fork q7 3 (fun h => q4) fun h => Tropic.Op.sub q7 q3 q9)) }) 1 q9 11 rfl rfl
     have q15 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q14)
     have q18 := Tropic.spot_intro q7 ({ base := 11, env := Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q2) fun h => q9) (Tropic.fork q7 2 (fun h => q3) (Tropic.fork q7 3 (fun h => q4) fun h => Tropic.Op.sub q7 q3 q9)) }) 4
       (Tropic.Op.sub q7 q3 q9) 11 rfl rfl
     have q19 := Iff.mp (@RTrop.le G (mass v a) 1) (@mass_le G H ledgerD κ C κ₂ E V O v a)
     have q20 := @Iff.mp (@LE.le (NSA.Obj.El (fixed ℝ)) _ q3 (@Scale.R.val G 1)) (Tropic.Good q7 true true (Tropic.Op.sub q7 q3 q9)) (Tropic.Op.leSub q7 q3 q9) q19
     have q24 := @Iff.mp _ (Tropic.Good q7 true false q3) (@RTrop.le G 0 (mass v a)) (@mass_nn G H ledgerD κ C κ₂ E V O v a)
     have q35 := Tropic.spot_intro q7 ({ base := 11, env := Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q2) fun h => q9) (Tropic.fork q7 2 (fun h => q3) (Tropic.fork q7 3 (fun h => q4) fun h => Tropic.Op.sub q7 q3 q9)) }) 0 q2 11 rfl rfl
     have q36 := Tropic.checked q7 ({ base := 11, env := Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q2) fun h => q9) (Tropic.fork q7 2 (fun h => q3) (Tropic.fork q7 3 (fun h => q4) fun h => Tropic.Op.sub q7 q3 q9)) }) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))))) 11 rfl rfl
     have q38 := fun (q1 : ¬Scale.Tiny T q4) => have q10 := (fun (q8 : ¬Tropic.Cmp q7 (Scale.v T) q9 q4) => q1 (@Iff.mpr _ _ (@Iff.refl _) q8) :); have q13 := (fun (q5 : Tropic.Good q7 false false q2) => Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q10) (Tropic.Step.cmp_z _ _ _ _ q11) (Tropic.Step.prod_left q7 q2 q3 q4 rfl q5) :); have q16 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v T) _ q15) _ (@Tropic.Mag.ofUnit q7 _ _ _
       (@Tropic.Mag.ofMul q7 _ q2 _ (@Tropic.spot_intro q7 _ 0 q2 11 rfl rfl) q3 _ (@Tropic.spot_intro q7 _ 2 q3 11 rfl rfl) q4 _ (@Tropic.spot_intro q7 _ 3 q4 11 rfl rfl) rfl (@Tropic.Step.cmp_link q7 _ q9 q4
       (Classical.byContradiction q10) (Tropic.Step.cmp_z _ _ _ _ q11)))) :); have q27 := (fun (q23 : Tropic.Good q7 true true q3) => have q25 := (Tropic.Step.prod_right q7 q2 q3 q4 rfl (Tropic.Step.sign_zero _ _ q24 q23) :);
       (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q10) (Tropic.Step.cmp_z _ _ _ _ q11) q25 :) :); have q29 := (fun (q17 : ¬Tropic.Cmp q7 (Tropic.Step.two q7) q3 q9) => have q21 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q14 q17) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q18 q20) :); have q22 := (Tropic.Lin.plus _ _ _ _ _
       (@Tropic.Lin.ofZero q7 _ _ q3 _ (@Tropic.Lin.radd q7 _ _ _ (@Tropic.spot_intro q7 _ 4 _ 11 rfl rfl) q9 _ q14 q3 _ (@Tropic.spot_intro q7 _ 2 q3 11 rfl rfl) (@Tropic.Op.subRow q7 q3 q9))) _ q21 :); (Tropic.Lin.finish q7
       ({ base := 11, env := Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q2) fun h => q9) (Tropic.fork q7 2 (fun h => q3) (Tropic.fork q7 3 (fun h => q4) fun h => Tropic.Op.sub q7 q3 q9)) }) true q3 true (Tropic.Pack.spot (Nat.pow 11 2))
       (@Tropic.spot_intro q7 _ 2 q3 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) q22 0 (@Tropic.checked q7 _ _ 11 rfl rfl) q27 :) :); have q32 := (fun
       (q30 : Tropic.Good q7 false false q3) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q10) (Tropic.Step.cmp_z _ _ _ _ q11) (Tropic.Step.prod_right q7 q2 q3 q4 rfl q30) :); have q33 := (Tropic.Mag.weak _ _ _ _ _ _
       (@Tropic.spot_intro q7 _ 2 q3 11 rfl rfl) _ _ q14 (Classical.byContradiction q29) q32 (Tropic.Mag.twoMark q7 (Scale.v T)) :); have q34 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 _ _ _ q9 _ q14 q4 _
       (@Tropic.spot_intro q7 _ 3 q4 11 rfl rfl) (Classical.byContradiction q10) (Tropic.Step.cmp_z _ _ _ _ q11) (@Tropic.Mag.rootMark q7 _)) _ q33 :); have q37 := (Tropic.Mag.forceOut _ _ _ _ _ _ q35 _ _ q14 q11 q13 _
       (Tropic.Mag.plus _ _ _ _ q16 _ q34) q36 :); (Tropic.Mag.finish _ _ q37 :)
     exact Classical.byContradiction q38)
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Q 0 * Scale.R.val (mass v a)
   let q3 := Scale.R.val (drop p (trimBy p a)) - q2
   let q4 := max q3 0
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := Tropic.Op.sub q6 q4 (Tropic.Step.zero q6)
   let q8 := Tropic.Step.one q6
   have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 4)
   let q10 := @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 6) (Scale.R.val (rent G))
   let q11 : (Tropic.Basis q6) := { base := 25, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Tropic.Step.zero q6) fun h => q4)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h =>
                                      Scale.R.val (Scale.res G (Q 0)) * Scale.R.val (mass v a) - q2) fun h => q8) (Tropic.fork q6 5 (fun h => q3) fun h => q2))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Scale.R.val (drop p
     (trimBy p a))) (Tropic.fork q6 8 (fun h => Tropic.Op.sub q6 q4 q3) fun h => Scale.R.val (Scale.res G (Q 0)) * Scale.R.val (mass v a))) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => q10) fun h => Scale.R.val (Scale.res G
     (Q 0) * mass v a) + Scale.R.val (6 * rent G)) (Tropic.fork q6 12 (fun h => Tropic.Op.sub q6 (Scale.R.val (drop p (trimBy p a))) (Scale.R.val (Scale.res G (Q 0) * mass v a) + Scale.R.val (6 * rent G))) fun h => Scale.R.val (rent G)))) }
   have q12 := Tropic.spot_intro q6 q11 1 (Tropic.Step.zero q6) 25 rfl rfl
   have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q11 0 q7 25 rfl rfl) _ _ q12 _ _ (Tropic.spot_intro q6 q11 2 q4 25 rfl rfl) (Tropic.Op.subRow q6 q4 (Tropic.Step.zero q6))
   have q14 := Tropic.Lin.ofZero _ _ false q4 _ (Tropic.Lin.rzNeg _ _ _ q13)
   let q16 := Tropic.Step.two q6
   have q17 := Tropic.spot_intro q6 q11 13 (Scale.R.val (rent G)) 25 rfl rfl
   have q18 := Tropic.Op.scaleMul q6 6 (Scale.R.val (rent G)) q10 1 6 rfl (Tropic.Op.castRow q6 6)
   have q19 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q6 q11 10 q10 25 rfl rfl) _ _ q17 _ _ q18
   have q20 := Tropic.Lin.ofZero _ _ true q10 _ (Tropic.Lin.rzNeg _ _ _ q19)
   have q22 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v T) q8 (Scale.R.val (rent G))) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@budget G H κ C κ₂ E V O v tokens p T lo hi)))
   have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q11 _ (@Tropic.Lin.radd q6 q11 q3 _ (@Tropic.spot_intro q6 q11 5 q3 25 rfl rfl) q2 _ (@Tropic.spot_intro q6 q11 6 q2 25 rfl rfl) _ _ (@Tropic.spot_intro q6 q11 7 _ 25 rfl rfl)
     (@Tropic.Op.subRow q6 _ q2))) _ (@Tropic.Lin.rzPlus q6 q11 _ (@Tropic.Lin.radd q6 q11 _ _ (@Tropic.spot_intro q6 q11 8 _ 25 rfl rfl) q3 _ (@Tropic.spot_intro q6 q11 5 q3 25 rfl rfl) q4 _ (Tropic.spot_intro q6 q11 2 q4 25 rfl rfl)
     (@Tropic.Op.subRow q6 q4 q3)) _ (Tropic.Lin.rzNeg _ _ _ q13))
   have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q11 _ _ (@Tropic.spot_intro q6 q11 3 _ 25 rfl rfl) q2 _ (@Tropic.spot_intro q6 q11 6 q2 25 rfl rfl) _ _ (@Tropic.spot_intro q6 q11 9 _ 25 rfl rfl) (@Tropic.Op.subRow q6 _ q2)) _
     (@Tropic.Lin.rzPlus q6 q11 _ (@Tropic.Lin.radd q6 q11 _ _ (@Tropic.spot_intro q6 q11 9 _ 25 rfl rfl) q10 _ (Tropic.spot_intro q6 q11 10 q10 25 rfl rfl) _ _ (@Tropic.spot_intro q6 q11 11 _ 25 rfl rfl) rfl) _ (@Tropic.Lin.radd q6 q11 _ _
     (@Tropic.spot_intro q6 q11 12 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q6 q11 11 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q6 q11 7 _ 25 rfl rfl) (@Tropic.Op.subRow q6 _ _)))
   have q26 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzPlus _ _ _ q24 _ q25)
   have q27 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q6))
   have q31 := @Nat.le_of_ble_eq_true (Nat.succ 100) 510000000 rfl
   have q32 := @Iff.mp _ (¬Tropic.Cmp q6 (Q 100) (Q 510000000) q8) (@Iff.refl _) (Q_gap q31)
   have q33 := Tropic.Step.cmp_link q6 (Scale.v (QS 510000000)) (Q 510000000) q8 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q32)
   have q47 := Tropic.spot_intro q6 q11 12 (Tropic.Op.sub q6 (Scale.R.val (drop p (trimBy p a))) (Scale.R.val (Scale.res G (Q 0) * mass v a) + Scale.R.val (6 * rent G))) 25 rfl rfl
   have q48 := @Iff.mp (Scale.R.val (drop p (trimBy p a)) ≤ Scale.R.val (Scale.res G (Q 0) * mass v a + 6 * rent G)) (Tropic.Good q6 true true (Tropic.Op.sub q6 (Scale.R.val (drop p (trimBy p a))) (Scale.R.val (Scale.res G
     (Q 0) * mass v a) + Scale.R.val (6 * rent G)))) (@Tropic.Op.leSub q6 _ _) (@Iff.mp _ _ (@RTrop.le G _ _) (@charge_len G H κ C κ₂ E V O v tokens p a u))
   have q70 := fun (q1 : ¬AlmostLE (Scale.v T) (Scale.R.val (drop p (trimBy p a))) q2) => have q30 := (fun (q29 : ¬Tropic.Cmp q6 (Scale.v T) q8 q4) => q1 (@Iff.mpr _ _ (@Iff.refl _) q29) :); have q34 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q30) q33 :); have q41 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q11 4 q8 25 rfl rfl) _ _ (Tropic.spot_intro q6 q11 2 q4 25 rfl rfl) (Classical.byContradiction q30) q33 (Tropic.Mag.rootMark q6
     (Scale.v T)) :); have q66 := (fun (q15 : Tropic.Cmp q6 q16 q4 q7) => have q36 := (fun (q28 : ¬Tropic.Good q6 false false (Tropic.Op.sub q6 q4 q3)) => have q35 := (Tropic.Op.maxComp q6 q3 (Tropic.Step.zero q6) q28 :);
     (Tropic.Step.cmp_link _ _ _ _ q15 q34 q35 :) :); have q37 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q36) :); have q38 := (Tropic.Lin.ofGood _ _ _ q7 _ _ _ (@Tropic.spot_intro q6 q11 8 _ 25 rfl rfl) q37 :);
     have q39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q12 q27) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))) q38 :); have q44 := (fun (q40 : Tropic.Promo q6 true q7 (Scale.R.val
     (Scale.res G (Q 0)) * Scale.R.val (mass v a) - q2)) => have q42 := (Tropic.Mag.plus _ _ _ _ q41 _ (@Tropic.Mag.plus q6 q11 _ _ (@Tropic.Mag.weak q6 q11 _ q16 q4 _ (Tropic.spot_intro q6 q11 2 q4 25 rfl rfl) q7 _
     (Tropic.spot_intro q6 q11 0 q7 25 rfl rfl) q15 q34 (@Tropic.Mag.twoMark q6 _)) _ (@Tropic.Mag.weak q6 q11 _ q16 q7 _ (Tropic.spot_intro q6 q11 0 q7 25 rfl rfl) _ _ (@Tropic.spot_intro q6 q11 3 _ 25 rfl rfl)
     (@Tropic.Step.promo_cmp q6 q7 _ _ q40) (@Tropic.Step.cmp_link q6 q16 q4 q7 q15 q34) (@Tropic.Mag.twoMark q6 _))) :); have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 q11 3 _ 25 rfl rfl) _ _
     (Tropic.spot_intro q6 q11 4 q8 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) e) (@Tropic.Step.cmp_link q6 q16 q7 _ (@Tropic.Step.promo_cmp q6 q7 _ _ q40) (@Tropic.Step.cmp_link q6 q16 q4 q7 q15 q34)) _ q42
     (@Tropic.checked q6 q11 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q43 :) :); have q45 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q6 q11 3 _ 25 rfl rfl) q44 :); have q54 := (fun (q52 : Tropic.Good q6 true true q7) =>
     have q53 := (Tropic.Step.sign_zero _ q7 (Tropic.Op.maxY q6 q3 (Tropic.Step.zero q6)) q52 :); (Tropic.Step.cmp_link _ _ _ _ q15 q34 q53 :) :); have q56 := (fun (q23 : ¬Tropic.Promo q6 true q7 q10) =>
     have q46 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q11 10 q10 25 rfl rfl) q23 :); have q49 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))) q46 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 12))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q47 q48) :); have q50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))) q45 _ q49 :); have q51 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.plus _ _ _ _ _ q26 _ q39) _ q50 :); (Tropic.Lin.finish q6 q11 true q7 true (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.spot_intro q6 q11 0 q7 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot
     (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 25 12)) (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8)))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12)))))) q51 0
     (@Tropic.checked q6 q11 _ 25 rfl rfl) q54 :) :); have q57 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q56) :); have q58 := (Tropic.Step.cmp_link _ q16 _ _ q57 (Tropic.Step.cmp_link _ _ _ _ q15 q34) :); have q62 := (fun
     (q21 : Tropic.Promo q6 true q10 (Scale.R.val (rent G))) => have q59 := (Tropic.Step.cmp_link _ q16 _ _ (Tropic.Step.promo_cmp _ _ _ _ q21) q58 :); have q60 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q11 _ _ q41 _
     (@Tropic.Mag.weak q6 q11 _ q16 q4 _ (Tropic.spot_intro q6 q11 2 q4 25 rfl rfl) q7 _ (Tropic.spot_intro q6 q11 0 q7 25 rfl rfl) q15 q34 (@Tropic.Mag.twoMark q6 _))) _ (@Tropic.Mag.plus q6 q11 _ _ (@Tropic.Mag.weak q6 q11 _ q16 q7 _
     (Tropic.spot_intro q6 q11 0 q7 25 rfl rfl) q10 _ (Tropic.spot_intro q6 q11 10 q10 25 rfl rfl) q57 (Tropic.Step.cmp_link _ _ _ _ q15 q34) (@Tropic.Mag.twoMark q6 _)) _ (@Tropic.Mag.weak q6 q11 _ q16 q10 _
     (Tropic.spot_intro q6 q11 10 q10 25 rfl rfl) _ _ q17 (Tropic.Step.promo_cmp _ _ _ _ q21) q58 (@Tropic.Mag.twoMark q6 _))) :); have q61 := (Tropic.Mag.forceOut _ _ _ _ _ _ q17 _ _ (Tropic.spot_intro q6 q11 4 q8 25 rfl rfl) q22 q59 _ q60
     (@Tropic.checked q6 q11 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q61 :) :); have q63 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 13))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q17 q62) 6 :);
     have q64 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q56) :); (Tropic.Lin.finish q6 q11 true q10 true (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.spot_intro q6 q11 10 q10 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 13)) 6)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 13))) 6))
     (Tropic.Lin.plus _ _ _ _ _ q20 _ q63) 0 (@Tropic.checked q6 q11 _ 25 rfl rfl) q64 :) :); have q67 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q11 0 q7 25 rfl rfl) q66 :); have q68 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Lin.ofGood _ _ false q4 false _ _ q12 rfl) (Tropic.Pack.spot (Nat.pow 25 0)) q67 :);
     (Tropic.Lin.finish q6 q11 false q4 false (Tropic.Pack.spot (Nat.pow 25 2)) (@Tropic.spot_intro _ _ 2 _ 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0))
        (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Lin.plus _ _ _ _ _ q14 _ q68) 0
        (@Tropic.checked q6 q11 _ 25 rfl rfl) q34 :)
   exact Classical.byContradiction q70)

end Plateau
end OAI.NumberTheory.RankCircuits.XTR.Vertical
