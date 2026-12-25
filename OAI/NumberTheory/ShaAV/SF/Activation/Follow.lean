-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.SF.Activation.Shift
public import OAI.NumberTheory.ShaAV.SF.Activation.Quiet
public import OAI.NumberTheory.ShaAV.SF.Activation.Interface

/- Modified from ShaFiniteness.Activation.Follow; see also credits in ShaFiniteness. -/

/-!
# Following the target

Combine the pointwise shift approximation with quietness for
the reading-dependent ripple. The small error exceptional set
budget survives conditioning on our event.
-/

@[expose] public section
noncomputable section

open scoped BigOperators
namespace OAI.NumberTheory.ShaFiniteness.Activation.SceneV

private lemma conditional {ι : Type*} [Fintype ι] {e : Finset ι} {f : ι → ℝ} {k b : ℝ}
    (he : e.Nonempty) (hf : ∀ i, 0 ≤ f i) (hb : 0 ≤ b) (h : (𝔼 i, f i) ≤ b)
    (w : (Nat.card ι : ℝ) ≤ e.card * k) :
    (𝔼 i ∈ e, f i) ≤ k * b := by
  haveI : Nonempty ι := ⟨he.choose⟩
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, div_le_iff₀ (by positivity),
    ← Nat.card_eq_fintype_card] at h
  rw [Finset.expect_eq_sum_div_card, div_le_iff₀ (by positivity)]
  calc
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hf i)
    _ ≤ _ := h
    _ ≤ _ := mul_le_mul_of_nonneg_left w hb
    _ = _ := by ring

open OAI.NumberTheory.RankCircuits EC Jets ParamV Stage OAI.NumberTheory.HeckeWeil.AR

variable [TapeTheory] [FlagTheory.{1}]
variable {u : ParamV} {d : ActDataV u} (c : SceneV d)
variable (w : WorkshopV d (scale c.q)) (N : ℕ) [NeZero N]

variable {c w N} {J : ArchKitV d.arena} {s : SwitchV d.arena c.M}
  {T : d.script.Bop} {m : FinEmb d.K d.arena.p}
local notation "iris" => Board.Eye.iris (c.day m)

namespace Primer

variable [PriceTheory] {Y Z : c.Flag} (h : c.Primer w J N Y Z)
include h
local notation "Yc" => clip Y (-C0) C0

private lemma follow (fine : u.P ^ (100*A) ≤ N) (spec : SpecsV w J c.l s T)
    {ev sh} (hit : s.Realizes ev sh c.tag) (hm : m ∈ ev) {r : ℝ}
    (quiet : ∀ a, dist (iris (c.P.route (c.ripple m a) Y)) (iris Y) ^ 2 ≤ r) :
    dist (iris (c.printFlag N T Z)) (iris (c.targetFlag (sh m) (c.baseFlag N Z))) ^ 2 ≤
      2 * (8 * c.mist) ^ 2 + 2 * r := by
  obtain ⟨g,a,safe,gate,bound⟩ := h.shift fine spec hit hm
  rw [targetFlag, baseFlag, ← c.P.route_mul, gate]
  let b := c.ripple m a
  let δ := dist (iris (c.P.route b Y)) (iris Y)
  have err : dist (iris (c.P.route g Yc)) (iris (c.P.route (g*b) Yc)) ≤ δ := by
    rw [c.P.route_mul, (c.day m).iris_route safe, (c.day m).iris_route safe, dist_warp, dist_comm]
    have push (x : c.Flag) : iris (clip x (-C0) C0) = clip (iris x) (-C0) C0 :=
      (c.day m).grade.toPush.push_clip ..
    rw [c.P.route_clip, push, push]
    exact dist_clip_le ..
  have back : dist (iris (c.P.route (g*b) Yc)) (iris (c.P.route (g*b) (c.work N Z))) ≤
      c.mist := by
    apply iris_small
    rw [c.P.dist_route]
    exact h.close_work
  calc
    _ ≤ (7*c.mist + δ + c.mist)^2 := by
      apply pow_le_pow_left₀ dist_nonneg
      exact (dist_triangle4 ..).trans (add_le_add (add_le_add bound err) back)
    _ ≤ 2 * (8 * c.mist) ^ 2 + 2 * δ^2 := by linarith only [sq_nonneg (8*c.mist - δ)]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left (quiet a) zero_le_two)

set_option maxHeartbeats 4000000 in
/-- On any realized shift, the printed flag tracks that shift of the base
flag through charge, on the full bar. -/
lemma tracks (fine : u.P ^ (100*A) ≤ N) (spec : SpecsV w J c.l s T) (quiet : c.Quiet Y) :
    c.Tracks (c.baseFlag N Z) s (c.printFlag N T Z) := by
  intro ev sh hit
  rcases ev.eq_empty_or_nonempty with rfl|he
  · rw [Finset.expect_empty]; (set_option backward.isDefEq.respectTransparency false in
                               rename_i qqi1 qqi2 _ _
                               let qq2 := scale c.q
                               let qq3 : ℝ := Nat.cast (Param.r u.base)
                               let qq4 := Real.log qq3
                               let qq5 := HeckeWeil.Money.NormLemma.qp 99 0 * qq4
                               let qq6 := HeckeWeil.Money.scale 1 qq5
                               let qq7 : ℝ := Nat.cast u.base.t
                               let qq8 := HeckeWeil.Money.scale 100 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * qq7) + HeckeWeil.Money.scale 100 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ qq7))
                               let qq9 := HeckeWeil.Money.scale 0 qq4 + qq6 + qq8
                               have qq10 := HeckeWeil.Money.payScale 1 100 qq9 (HeckeWeil.Money.scale 100 qq4 + qq6 + qq8) qq4 (@HeckeWeil.Money.payLeft 100 _ _ _ _ (@HeckeWeil.Money.payLeft 100 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 100 _)))
                               have qq11 := HeckeWeil.Money.payScale 1 1 qq9 (HeckeWeil.Money.scale 0 qq4 + HeckeWeil.Money.scale 2 qq5 + qq8) qq5 (@HeckeWeil.Money.payLeft 1 _ _ qq8 qq5 (@HeckeWeil.Money.payRight 1 qq6 _ _ qq5
                                 (@HeckeWeil.Money.payLeaf 1 1 qq5)))
                               have qq12 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulScale 99 0 qq4)
                               have qq13 := HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.rpLog _ qq7 _ (@HeckeWeil.Money.NormLemma.ticomm qq7 _) (@HeckeWeil.Money.relax _ _ (@HeckeWeil.Money.NormLemma.qp_pos 1 0)))
                               have qq14 := HeckeWeil.Money.payLeaf 0 100 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * qq7)
                               have qq15 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 100 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ qq7)) :) _ qq14
                               have qq16 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq4 + HeckeWeil.Money.scale 2 qq5) _ qq15
                               have qq17 := HeckeWeil.Money.payLeaf 100 100 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ qq7) :)
                               have qq18 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * qq7)) _ qq17
                               have qq19 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq4 + HeckeWeil.Money.scale 2 qq5) _ qq18
                               have qq20 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ qq10 qq11 qq12) (HeckeWeil.Money.payLe _ _ _ _ _ _ qq16 qq19 qq13)
                               have qq21 := HeckeWeil.Money.DB.rpPos _ qq7 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                               have qq22 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _)
                                 (@HeckeWeil.Money.NormLemma.co₂ _ _ _ qq7 qq7 (@HeckeWeil.Money.NormLemma.qp_nat 1) (@HeckeWeil.Money.NormLemma.rr qq7)))
                               have qq23 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq3) qq22
                               have qq24 := HeckeWeil.Money.Translate.yes _ _ qq23 (Param.r_eq u.base)
                               have qq25 := HeckeWeil.Money.DB.logPosLe _ _ qq21 (HeckeWeil.Money.flipEq _ _ qq24)
                               have qq26 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq19 (@HeckeWeil.Money.payLeft 100 _ _ _ qq4 (@HeckeWeil.Money.payLeft 100 _ _ _ qq4 (@HeckeWeil.Money.payLeaf 0 100 qq4))) qq25
                               let qq28 := qq5 ^ HeckeWeil.Money.NormLemma.qp 0 99
                               have qq32 := fun (qq27 : qq28 < 0) => have qq31 := (fun (qq29 : 0 ≤ qq5) => have qq30 := (HeckeWeil.Money.DB.rpNN _ (HeckeWeil.Money.NormLemma.qp 0 99) qq29 :); (HeckeWeil.Money.absurdLe _ _ qq30 qq27 :) :);
                                 (HeckeWeil.Money.refuteLe _ _ qq31 :)
                               let qq34 := qq28⁻¹
                               have qq38 := fun (qq33 : qq34 < 0) => have qq37 := (fun (qq35 : 0 ≤ qq28) => have qq36 := (HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame qq28) qq35 :); (HeckeWeil.Money.absurdLe _ _ qq36 qq33 :) :);
                                 (HeckeWeil.Money.refuteLe _ _ qq37 :)
                               have qq44 := fun (qq39 : qq34 * (ParamV.P u * qq2) < 0) (qq40 : 0 ≤ ParamV.P u * qq2) => have qq43 := (fun (qq41 : 0 ≤ qq34) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNN _ _ qq41 qq40) qq39 :);
                                 (HeckeWeil.Money.refuteLe _ _ qq43 :)
                               have qq45 := HeckeWeil.Money.NormLemma.ticomm qq2 (ParamV.P u)
                               have qq46 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                               have qq47 := HeckeWeil.Money.Translate.rdiv (Nat.cast 1) ((10 ^ 2 : ℝ) :)
                               have qq48 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 1)
                               have qq49 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 1
                               have qq50 := HeckeWeil.Money.NormLemma.tr _ _ _ qq49 (HeckeWeil.Money.NormLemma.qp_pow 9 0 2 99 0 rfl)
                               have qq51 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 2) (HeckeWeil.Money.NormLemma.tr _ _ _ qq48 qq50)
                               have qq52 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq51) (HeckeWeil.Money.NormLemma.qp_inv 99 0)
                               have qq53 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq52
                               have qq54 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 99)
                               have qq55 := HeckeWeil.Money.NormLemma.tr _ _ _ qq47 (HeckeWeil.Money.NormLemma.tr _ _ _ qq53 qq54)
                               have qq56 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 1 2) qq55
                               have qq57 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ qq5 (@HeckeWeil.Money.NormLemma.co₂ _ qq4 qq4 _ _ (@HeckeWeil.Money.NormLemma.rr qq4)
                                 (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.ticomm qq4 _)) qq56
                               have qq58 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq45 (HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq57)
                               have qq59 := HeckeWeil.Money.NormLemma.ticomm (ParamV.P u * qq2) qq34
                               have qq60 := HeckeWeil.Money.Translate.rdiv (qq2 * ParamV.P u) (@HPow.hPow ℝ ℝ ℝ _ (L u) 0.01)
                               have qq61 := HeckeWeil.Money.NormLemma.tr _ (@HMul.hMul ℝ ℝ ℝ _ (qq2 * ParamV.P u) (@Inv.inv ℝ _ (@HPow.hPow ℝ ℝ ℝ _ (qq4 * 100) 0.01))) _ qq60 (HeckeWeil.Money.NormLemma.tr _ _ _ qq58 qq59)
                               have qq62 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr 0) qq61
                               have qq64 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) qq3 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (X u) 100) (@HeckeWeil.Money.NormLemma.tr _ _ _
                                 (@HeckeWeil.Money.NormLemma.co₂ _ qq3 qq3 _ _ (HeckeWeil.Money.NormLemma.rr qq3) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.rpnat qq3 99))
                               have qq65 := HeckeWeil.Money.Translate.r_le _ _ _ _ qq64 (HeckeWeil.Money.NormLemma.rr (ParamV.P u))
                               have qq66 := HeckeWeil.Money.Translate.yes _ _ qq65 (@And.left _ _ (@P_bounds u))
                               have qq67 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.DB.evenNN qq3 50) qq66
                               have qq68 := HeckeWeil.Money.DB.mulNN _ _ qq67 (HeckeWeil.Money.relax _ _ (scale_pos c.q))
                               have qq70 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 100 qq4) _ (HeckeWeil.Money.payLeaf 1 1 qq5)
                               have qq71 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * qq7) + HeckeWeil.Money.scale 100 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ qq7)) :) _ qq70
                               have qq72 := HeckeWeil.Money.payZero 1 (HeckeWeil.Money.scale 100 qq4 + qq6 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * qq7) + HeckeWeil.Money.scale 100 (Real.log
                                 (HeckeWeil.Money.NormLemma.qp 1 0 ^ qq7))) :)
                               have qq82 := fun (qq74 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq75 : HeckeWeil.Money.scale 10000 (Real.log
                                 (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have qq77 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
                                 (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) qq74 :);
                                 have qq78 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _)))
                                 (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) qq75 :); have qq81 := (fun (qq76 : Real.log
                                 (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have qq79 := (HeckeWeil.Money.stepTL _ _ _ qq78 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _
                                 (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) qq76) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ qq77 qq79) :) :); (HeckeWeil.Money.refuteLe _ _ qq81 :)
                               have qq83 := HeckeWeil.Money.protectCut _ qq82 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                               have qq84 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9)
                                 (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                 (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                               have qq85 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq84
                               have qq86 := HeckeWeil.Money.NormLemma.tr _ _ _ qq85 (@HeckeWeil.Money.NormLemma.ti1' _)
                               have qq87 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) qq86
                               have qq88 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ qq87) (HeckeWeil.Money.NormLemma.rr qq7)
                               have qq89 := HeckeWeil.Money.Translate.yes _ _ qq88 (Param.t_big u.base)
                               have qq90 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) qq89
                               have qq91 := HeckeWeil.Money.payZero 100 (HeckeWeil.Money.scale 100 qq4 + qq6 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * qq7) + HeckeWeil.Money.scale 100 (Real.log
                                 (HeckeWeil.Money.NormLemma.qp 1 0 ^ qq7))) :)
                               have qq92 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 100 qq4 + qq6) _ qq15
                               have qq93 := HeckeWeil.Money.payLt _ _ _ _ _ _ qq91 qq92 (HeckeWeil.Money.DB.mulPP _ _ qq83 qq90)
                               have qq96 := fun (qq1 : @Not (@LE.le ℝ _ 0 (@HDiv.hDiv ℝ ℝ ℝ _ (qq2 * ParamV.P u) (@HPow.hPow ℝ ℝ ℝ _ (L u) 0.01)))) => have qq63 := (HeckeWeil.Money.refuteLe _ _
                                 (HeckeWeil.Money.Translate.no _ _ qq62 qq1) :); have qq69 := (HeckeWeil.Money.protectCut _ qq38 (HeckeWeil.Money.protectCut _ qq44 qq63 qq68) :); have qq73 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq71 qq72
                                 (HeckeWeil.Money.protectCut _ qq32 qq69) :); have qq94 := (HeckeWeil.Money.stepLT _ _ _ qq26 (HeckeWeil.Money.stepTT _ _ _ qq73 qq93) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq20 qq94) :)
                               exact Classical.byContradiction qq96)
  obtain ⟨ε,p,av,bd⟩ := quiet
  calc
    _ ≤ 𝔼 m ∈ ev, (2 * (8*c.mist)^2 + 2 * (scale c.q * u.P / u.L ^ (0.1:ℝ) + ε m)) :=
      Finset.expect_le_expect fun m hm => h.follow fine spec hit hm (bd m)
    _ ≤ _ := by
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1 qi2 _ _
       let q1 := scale c.q
       let q2 := q1 * ParamV.P u
       have q3 := @ActDataV.nf u d
       have q4 := @ActDataV.gal u d
       have q5 := @FloorSemiring.instCharZero ℝ Real.semiring Real.partialOrder FloorRing.toFloorSemiring
       have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
       have q8 := @Finset.expect_add_distrib (FinEmb (↥d.K) d.arena.p) ℝ Real.instAddCommMonoid Algebra.toModule ev ((fun m => 2 * (8 * mist c) ^ 2 : (FinEmb (↥d.K) d.arena.p → ℝ)) :) (fun (m : FinEmb (↥d.K) d.arena.p) =>
         @HMul.hMul ℝ ℝ ℝ _ 2 (@HAdd.hAdd ℝ ℝ ℝ _ (@HDiv.hDiv ℝ ℝ ℝ _ q2 (@HPow.hPow ℝ ℝ ℝ _ (L u) 0.1)) (ε m)))
       have q9 := @congrArg _ Prop _ _ (fun (_a : ℝ) => @LE.le ℝ _ _a (@HDiv.hDiv ℝ ℝ ℝ _ q2 (@HPow.hPow ℝ ℝ ℝ _ (L u) 0.01))) q8
       have q10 := @Finset.expect_const _ ℝ Real.instAddCommMonoid Algebra.toModule _ he (2 * (8 * mist c) ^ 2 :)
       have q11 := @congrArg _ Prop _ _ (fun (_a : ℝ) => @LE.le ℝ _ (@HAdd.hAdd ℝ ℝ ℝ _ _a (@Finset.expect (FinEmb (↥d.K) d.arena.p) ℝ _ _ ev (fun (i : FinEmb (↥d.K) d.arena.p) => @HMul.hMul ℝ ℝ ℝ _ 2 (@HAdd.hAdd ℝ ℝ ℝ _
         (@HDiv.hDiv ℝ ℝ ℝ _ q2 (@HPow.hPow ℝ ℝ ℝ _ (L u) 0.1)) (ε i))))) (@HDiv.hDiv ℝ ℝ ℝ _ q2 (@HPow.hPow ℝ ℝ ℝ _ (L u) 0.01))) q10
       have q12 := @Algebra.to_smulCommClass (ℚ≥0) ℝ instCommSemiringNNRat Field.toSemifield.toDivisionSemiring.toSemiring DivisionSemiring.toNNRatAlgebra
       have q13 := @Finset.mul_expect (FinEmb (↥d.K) d.arena.p) _ _ _ q12 ev (fun (i : FinEmb (↥d.K) d.arena.p) => @HAdd.hAdd ℝ ℝ ℝ _ (@HDiv.hDiv ℝ ℝ ℝ _ q2 (@HPow.hPow ℝ ℝ ℝ _ (L u) 0.1)) (ε i)) 2
       have q14 := @congrArg _ Prop _ _ (fun (_a : ℝ) => @LE.le ℝ _ (2 * (8 * mist c) ^ 2 + _a) (@HDiv.hDiv ℝ ℝ ℝ _ q2 (@HPow.hPow ℝ ℝ ℝ _ (L u) 0.01)) :) (Eq.symm q13)
       have q15 := @Finset.expect_add_distrib (FinEmb (↥d.K) d.arena.p) ℝ Real.semiring.toAddCommMonoid Algebra.toModule ev (fun (i : FinEmb (↥d.K) d.arena.p) => @HDiv.hDiv ℝ ℝ ℝ _ q2 (@HPow.hPow ℝ ℝ ℝ _ (L u) 0.1)) ε
       have q16 := @congrArg _ Prop _ _ (fun (_a : ℝ) => @LE.le ℝ _ (2 * (8 * mist c) ^ 2 + 2 * _a) (@HDiv.hDiv ℝ ℝ ℝ _ q2 (@HPow.hPow ℝ ℝ ℝ _ (L u) 0.01)) :) q15
       have q17 := @Finset.expect_const _ ℝ Real.semiring.toAddCommMonoid Algebra.toModule _ he (@HDiv.hDiv ℝ ℝ ℝ _ q2 (@HPow.hPow ℝ ℝ ℝ _ (L u) 0.1))
       have q18 := @congrArg _ Prop _ _ (fun (_a : ℝ) => @LE.le ℝ _ (2 * (8 * mist c) ^ 2 + 2 * (_a + 𝔼 i ∈ ev, ε i)) (@HDiv.hDiv ℝ ℝ ℝ _ q2 (@HPow.hPow ℝ ℝ ℝ _ (L u) 0.01)) :) q17
       have q19 := @IsOrderedAddMonoid.toAddLeftMono _ _ _ Real.instIsOrderedAddMonoid
       have q20 := @IsOrderedRing.toPosMulMono _ _ _ Real.instIsOrderedRing
       let q22 := q1 * X u ^ 10
       let q24 : ℝ := Nat.cast (Param.r u.base)
       let q25 := q24 ^ 10
       have q30 := fun (q23 : q25 * q1 < 0) (q26 : 0 ≤ q25) => have q29 := (fun (q27 : 0 ≤ q1) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNN _ _ q26 q27) q23 :); (HeckeWeil.Money.refuteLe _ _ q29 :)
       have q31 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q24 (Nat.cast (OfNat.ofNat (nat_lit 10)))) _ (HeckeWeil.Money.Translate.rpowN (X u) 10) (@HeckeWeil.Money.NormLemma.tr _ _ q25
         (@HeckeWeil.Money.NormLemma.co₂ _ q24 q24 _ _ (@HeckeWeil.Money.NormLemma.rr q24) (@HeckeWeil.Money.NormLemma.qp_nat 9)) (@HeckeWeil.Money.NormLemma.rpnat q24 9))
       have q32 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q1) q31
       have q33 := HeckeWeil.Money.NormLemma.tr _ _ _ q32 (HeckeWeil.Money.NormLemma.ticomm q1 q25)
       have q34 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr 0) q33
       have q38 := fun (q21 : ¬0 ≤ q22) => have q35 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q34 q21) :); have q36 := (HeckeWeil.Money.protectCut _ q30 q35 (HeckeWeil.Money.DB.evenNN q24 5) :);
         (HeckeWeil.Money.badPair _ _ q36 (HeckeWeil.Money.relax _ _ (scale_pos c.q)) :)
       have q39 := @SwitchV.Realizes.mass _ _ q3 q4 _ _ _ _ _ _ _ hit
       have q40 := conditional he p (Classical.byContradiction q38) av q39
       have q41 := @le_rfl ℝ Real.instPreorder (@HDiv.hDiv ℝ ℝ ℝ _ q2 (@HPow.hPow ℝ ℝ ℝ _ (L u) 0.1))
       have q42 := @add_le_add _ _ _ q19 (@covariant_swap_add_of_covariant_add _ _ _ q19) _ _ _ _ q41 q40
       have q43 := @mul_le_mul_of_nonneg_left _ _ _ _ _ _ _ q20 q42 (@zero_le_two _ _ _ Real.instZeroLEOneClass q19)
       have q44 := @le_rfl ℝ Real.instPreorder (2 * (8 * mist c) ^ 2 :)
       have q45 := @add_le_add _ _ _ q19 (@covariant_swap_add_of_covariant_add _ _ _ q19) _ _ _ _ q44 q43
       let q48 := Real.log q24
       let q49 := HeckeWeil.Money.NormLemma.qp 99 0 * q48
       let q50 := HeckeWeil.Money.scale 1 q49
       let q51 := HeckeWeil.Money.scale 100 q48
       let q52 : ℝ := Nat.cast u.base.t
       let q53 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q52)
       let q54 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q52
       let q56 := Real.log (q24 ^ 100)
       let q57 := Real.log (ParamV.P u)
       let q60 := q49 ^ HeckeWeil.Money.NormLemma.qp 0 9
       let q61 := q60⁻¹
       let q62 := ParamV.P u * q1
       let q63 := q61 * q62
       let q64 := Real.log q63
       let q65 := q24 ^ 60
       let q66 := q65⁻¹ * q62
       let q67 := q25 * q66
       let q68 := HeckeWeil.Money.NormLemma.qp 1 0 * q67
       let q69 := q63 + q68
       let q70 := Real.log q69
       let q71 := Real.log q48
       let q72 := q71 + 1 + -HeckeWeil.Money.scale 128 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
       let q73 := HeckeWeil.Money.scale 340282366920938463463374607431768211456 q72
       let q74 := HeckeWeil.Money.scale 6 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q71
       let q75 := Real.log q57
       let q76 := q49 ^ HeckeWeil.Money.NormLemma.qp 1000000 999999
       let q77 := Real.log q76
       let q78 := Real.log q54
       let q79 := Real.log q52
       let q80 := Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q79
       let q81 := Real.log q61
       let q82 := Real.log q62
       let q83 := q81 + q82
       let q84 := Real.log q49
       let q85 := Real.log (HeckeWeil.Money.NormLemma.qp 99 0) + q71
       let q86 := HeckeWeil.Money.scale 1000000 q77
       let q87 := HeckeWeil.Money.scale 1000001 q84
       let q88 := Real.log q60
       let q89 := HeckeWeil.Money.scale 10 q88
       let q90 := HeckeWeil.Money.scale 1 q84
       let q91 := Real.log q68
       let q92 := Real.log q67
       let q93 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) + q92
       let q94 := Real.log q25
       let q95 := Real.log q66
       let q96 := q94 + q95
       let q97 := Real.log q65⁻¹
       let q98 := q97 + q82
       let q99 := Real.log q65
       let q100 := -q99
       let q101 := HeckeWeil.Money.scale 60 q48
       let q102 := HeckeWeil.Money.scale 10 q48
       let q103 := -q88
       let q104 := HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q91
       let q106 := HeckeWeil.Money.scale 2 q68
       let q107 := HeckeWeil.Money.scale 2 q63
       let q109 := HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q64
       let q111 := HeckeWeil.Money.NormLemma.qp 1 0 * q69
       let q112 := Real.log q111
       let q113 := q49 ^ HeckeWeil.Money.NormLemma.qp 0 99
       let q114 := Real.log q113
       let q115 := q113⁻¹
       let q116 := q115 * q62
       let q117 := Real.log q116
       let q118 := Real.log q115
       let q119 := q118 + q82
       let q120 := -q114
       let q121 := HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q112
       let q123 := q49 ^ HeckeWeil.Money.NormLemma.qp 2 99
       let q124 := q123⁻¹
       let q125 := √q62
       let q126 := q124 * q125
       let q127 := HeckeWeil.Money.NormLemma.qp 7 0 * q126
       let q128 := q127 ^ 2
       let q129 := HeckeWeil.Money.NormLemma.qp 1 0 * q128
       let q130 := q129 + q111
       let q131 := HeckeWeil.Money.scale 2 q111
       let q132 := HeckeWeil.Money.scale 2 q129
       let q146 := Real.log q125
       let q171 := Real.log q128
       let q172 := Real.log q127
       let q174 := Real.log q124
       let q175 := Real.log q123
       let q181 := HeckeWeil.Money.scale 709836800 q82
       let q182 := q181 + HeckeWeil.Money.scale 709836800 q117
       let q183 := HeckeWeil.Money.scale 1419673600 q175
       let q184 := q183 + HeckeWeil.Money.scale 1419673600 q174
       let q185 := q182 + q184
       let q186 := HeckeWeil.Money.scale 709836800 q118
       have q187 := HeckeWeil.Money.payLeft _ _ _ q186 _ (HeckeWeil.Money.payLeaf 709836800 709836800 q114)
       have q188 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 35491840 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ q187
       let q189 := HeckeWeil.Money.scale 35491840 q71
       let q190 := HeckeWeil.Money.scale 42590208 q84
       let q191 := q189 + q190
       let q192 := HeckeWeil.Money.scale 1419673600 (Real.log 1) + q191
       let q193 := HeckeWeil.Money.scale 354918400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 35491840
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000235800645
         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q192
       have q194 := HeckeWeil.Money.payRight _ _ _ q193 _ (HeckeWeil.Money.payLeft _ _ _ q185 _ q188)
       let q195 := HeckeWeil.Money.scale 1419673600 q146
       let q196 := Real.log q126
       let q197 := HeckeWeil.Money.scale 1419673600 q196
       let q198 := HeckeWeil.Money.scale 1419673600 q172
       let q199 := q195 + (q197 + q198)
       let q200 := HeckeWeil.Money.scale 1419673600 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0)) + HeckeWeil.Money.scale 709836800 q171
       let q201 := Real.log q129
       let q202 := HeckeWeil.Money.scale 511999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999994486122565 q64
       let q203 := HeckeWeil.Money.scale 709836800 q201 + q202
       let q204 := HeckeWeil.Money.scale 511999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999994486122565 q70
       let q205 := HeckeWeil.Money.scale 35491840 q78
       let q206 := q204 + (HeckeWeil.Money.scale 35491840 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q205)
       let q207 := HeckeWeil.Money.scale 35491840 q79 + HeckeWeil.Money.scale 35491840 (Real.log (Real.exp
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 35491840 (Real.log
         (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 35491840 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))
       let q208 := q206 + q207
       let q209 := q199 + (q200 + q203) + q208
       have q210 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q209 _ q194)
       let q211 := HeckeWeil.Money.scale 1419673600 q114
       have q212 := HeckeWeil.Money.payRight _ _ _ q211 _ (HeckeWeil.Money.payLeaf 709836800 709836800 q118)
       have q213 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 35491840 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ q212
       have q214 := HeckeWeil.Money.payRight _ _ _ q193 _ (HeckeWeil.Money.payLeft _ _ _ q185 _ q213)
       let q216 := HeckeWeil.Money.scale 1419673600 q118
       let q217 := q211 + q216
       let q218 := HeckeWeil.Money.scale 35491840 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q217
       have q219 := HeckeWeil.Money.payRight _ _ _ q218 _ (@HeckeWeil.Money.payRight 1419673600 _ q184 q182 q174 (@HeckeWeil.Money.payRight 1419673600 _ _ q183 q174 (@HeckeWeil.Money.payLeaf 0 1419673600 q174)))
       have q220 := HeckeWeil.Money.payLeft _ _ _ q209 _ (HeckeWeil.Money.payRight _ _ _ q193 _ q219)
       let q221 := HeckeWeil.Money.scale 0 q174
       have q222 := HeckeWeil.Money.payLeft _ _ _ q221 _ (HeckeWeil.Money.payLeaf 0 1419673600 q175)
       have q223 := HeckeWeil.Money.payRight _ _ _ q218 _ (HeckeWeil.Money.payRight _ _ _ q182 _ q222)
       have q224 := HeckeWeil.Money.payLeft _ _ _ q209 _ (HeckeWeil.Money.payRight _ _ _ q193 _ q223)
       have q226 := HeckeWeil.Money.payRight _ _ _ q199 _ (@HeckeWeil.Money.payLeft 709836800 _ q200 q203 q171 (@HeckeWeil.Money.payRight 709836800 _ _ _ q171 (@HeckeWeil.Money.payLeaf 0 709836800 q171)))
       let q227 := HeckeWeil.Money.scale 0 q175 + q221
       let q228 := q182 + q227
       let q229 := q218 + q228
       let q230 := q193 + q229
       have q231 := HeckeWeil.Money.payRight _ _ _ q230 _ (HeckeWeil.Money.payLeft _ _ _ q208 _ q226)
       let q232 := HeckeWeil.Money.scale 0 q171
       let q233 := HeckeWeil.Money.scale 1419673600 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0)) + q232
       let q234 := q233 + q203
       have q235 := HeckeWeil.Money.payLeft _ _ _ q234 _ (@HeckeWeil.Money.payRight 1419673600 _ _ q195 q172 (@HeckeWeil.Money.payRight 1419673600 q198 _ q197 q172 (@HeckeWeil.Money.payLeaf 1419673600 1419673600 q172)))
       have q236 := HeckeWeil.Money.payRight _ _ _ q230 _ (HeckeWeil.Money.payLeft _ _ _ q208 _ q235)
       let q237 := HeckeWeil.Money.scale 2839347200 q172
       let q238 := q197 + q237
       let q239 := q195 + q238
       let q240 := q239 + q234
       let q241 := q240 + q208
       let q242 := q230 + q241
       have q243 := HeckeWeil.Money.payScale 709836800 2 (q230 + (q199 + q234 + q208)) q242 q172 q236
       have q246 := HeckeWeil.Money.payLeaf 0 354918400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
       have q247 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 35491840
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000235800645
         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q246
       have q248 := HeckeWeil.Money.payLeft _ _ _ q229 _ (HeckeWeil.Money.payLeft _ _ _ q192 _ q247)
       let q249 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 35491840
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000235800645
         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q192
       let q250 := q249 + q229
       let q251 := q250 + q241
       have q252 := HeckeWeil.Money.payScale 35491840 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q251 q242 1 (HeckeWeil.Money.payLeft _ _ _ q241 _ q248)
       have q253 := HeckeWeil.Money.payLeaf 35491840 35491840 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
       have q254 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000235800645 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q253
       have q255 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q254
       have q256 := HeckeWeil.Money.payLeft _ _ _ q229 _ (HeckeWeil.Money.payLeft _ _ _ q192 _ q255)
       have q257 := HeckeWeil.Money.payScale 35491840 1 q251 (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 70983680
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000235800645
         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q192 + q229 + q241) (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
         (HeckeWeil.Money.payLeft _ _ _ q241 _ q256)
       have q259 := HeckeWeil.Money.payLeaf 35491840 35491840 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
       have q260 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 35491840 q79) _ q259
       have q261 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 35491840 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 35491840 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q260
       have q262 := HeckeWeil.Money.payRight _ _ _ q240 _ (HeckeWeil.Money.payRight _ _ _ q206 _ q261)
       have q264 := HeckeWeil.Money.payLeaf 70983680 1348689920 (Real.log 1)
       have q265 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 35491840
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000235800645
         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q191 _ q264)
       let q266 := HeckeWeil.Money.scale 35491840 q79 + HeckeWeil.Money.scale 70983680 (Real.log (Real.exp
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
       let q267 := q206 + (q266 + (HeckeWeil.Money.scale 35491840 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 35491840 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
       have q268 := HeckeWeil.Money.payLeft _ _ _ (q240 + q267) _ (HeckeWeil.Money.payLeft _ _ _ q229 _ q265)
       have q271 := HeckeWeil.Money.payRight _ _ _ q239 _ (@HeckeWeil.Money.payLeft 1419673600 _ q233 q203 _ (@HeckeWeil.Money.payLeft 1419673600 _ _ q232 _ (@HeckeWeil.Money.payLeaf 0 1419673600 _)))
       let q272 := HeckeWeil.Money.scale 70983680 (Real.log 1) + q191
       let q273 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 35491840
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000235800645
         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q272 + q229
       have q274 := HeckeWeil.Money.payRight _ _ _ q273 _ (HeckeWeil.Money.payLeft _ _ _ q267 _ q271)
       have q275 := HeckeWeil.Money.payLeaf 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000235800645 4259020800 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
       have q276 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 35491840 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q275
       have q277 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q276
       have q278 := HeckeWeil.Money.payLeft _ _ _ q229 _ (HeckeWeil.Money.payLeft _ _ _ q272 _ q277)
       let q279 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0)) + q232 + q203
       let q280 := q239 + q279
       let q281 := q280 + q267
       have q282 := HeckeWeil.Money.payScale 1419673600 3 (q273 + q281) (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 35491840
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004494821445
         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q272 + q229 + q281) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q281 _ q278)
       have q283 := HeckeWeil.Money.payLeaf 70983680 1419673600 (Real.log 1)
       have q284 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 35491840
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004494821445
         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q191 _ q283)
       have q285 := HeckeWeil.Money.payLeft _ _ _ q281 _ (HeckeWeil.Money.payLeft _ _ _ q229 _ q284)
       have q287 := HeckeWeil.Money.payLeaf 0 35491840 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
       have q288 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q287
       have q289 := HeckeWeil.Money.payRight _ _ _ q206 _ (HeckeWeil.Money.payRight _ _ _ q266 _ q288)
       let q290 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 35491840
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004494821445
         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 1490657280 (Real.log 1) + q191)
       let q291 := q290 + q229
       have q292 := HeckeWeil.Money.payRight _ _ _ q291 _ (HeckeWeil.Money.payRight _ _ _ q280 _ q289)
       let q293 := q280 + (q206 + (q266 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
       have q294 := HeckeWeil.Money.payScale 35491840 1 (q291 + q293) (q291 + (q280 + (q206 + (q266 + (HeckeWeil.Money.scale 35491840 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 0 (Real.log
         (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) q292
       have q295 := HeckeWeil.Money.payLeaf 0 35491840 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
       have q296 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 35491840 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q295
       have q297 := HeckeWeil.Money.payRight _ _ _ q206 _ (HeckeWeil.Money.payRight _ _ _ q266 _ q296)
       have q298 := HeckeWeil.Money.payRight _ _ _ q291 _ (HeckeWeil.Money.payRight _ _ _ q280 _ q297)
       have q299 := HeckeWeil.Money.payRight _ _ _ q290 _ (@HeckeWeil.Money.payLeft 35491840 q218 _ q228 _ (@HeckeWeil.Money.payLeft 35491840 _ _ q217 _ (@HeckeWeil.Money.payLeaf 35491840 35491840 _)))
       let q301 := HeckeWeil.Money.scale 1455165440 (Real.log 1) + q191
       have q302 := HeckeWeil.Money.payLeaf 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004423837765 70983680 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
       have q303 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 35491840 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q302
       have q304 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q303
       let q305 := HeckeWeil.Money.scale 70983680 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q217
       let q306 := q305 + q228
       have q307 := HeckeWeil.Money.payLeft _ _ _ q306 _ (HeckeWeil.Money.payLeft _ _ _ q301 _ q304)
       let q308 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 35491840
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004423837765
         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q301
       let q309 := q308 + q306
       have q310 := HeckeWeil.Money.payScale 35491840 2 (q309 + q293) (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 35491840
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004494821445
         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q301 + q306 + q293) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q293 _ q307)
       have q311 := HeckeWeil.Money.payLeaf 1455165440 35491840 (Real.log 1)
       have q312 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 35491840
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004494821445
         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q191 _ q311)
       have q313 := HeckeWeil.Money.payLeft _ _ _ q293 _ (HeckeWeil.Money.payLeft _ _ _ q306 _ q312)
       have q314 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q295
       have q315 := HeckeWeil.Money.payRight _ _ _ q206 _ (HeckeWeil.Money.payRight _ _ _ q266 _ q314)
       have q316 := HeckeWeil.Money.payRight _ _ _ q309 _ (HeckeWeil.Money.payRight _ _ _ q280 _ q315)
       let q319 := q206 + (q266 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 35491840 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
       have q320 := HeckeWeil.Money.payLeft _ _ _ q319 _ (@HeckeWeil.Money.payLeft 1419673600 _ q239 q279 q146 (@HeckeWeil.Money.payLeft 1419673600 _ q195 q238 q146 (@HeckeWeil.Money.payLeaf 0 1419673600 q146)))
       let q321 := HeckeWeil.Money.scale 0 q146
       let q322 := q321 + q238 + q279 + q319
       have q323 := HeckeWeil.Money.payScale 709836800 2 (q309 + q322) (q309 + (q280 + q319)) q146 (HeckeWeil.Money.payRight _ _ _ q309 _ q320)
       have q324 := HeckeWeil.Money.payRight _ _ _ q305 _ (@HeckeWeil.Money.payLeft 709836800 q182 _ q227 q82 (@HeckeWeil.Money.payLeft 709836800 q181 _ _ q82 (@HeckeWeil.Money.payLeaf 709836800 709836800 q82)))
       have q325 := HeckeWeil.Money.payLeft _ _ _ q322 _ (HeckeWeil.Money.payRight _ _ _ q308 _ q324)
       have q327 := HeckeWeil.Money.payLeft _ _ _ q322 _ (@HeckeWeil.Money.payRight 709836800 _ q306 q308 q118 (@HeckeWeil.Money.payLeft 709836800 _ q305 q228 q118 (@HeckeWeil.Money.payRight 709836800 _ q217 _ q118 q212)))
       let q328 := HeckeWeil.Money.scale 70983680 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + (q211 + q186)
       have q329 := HeckeWeil.Money.payRight _ _ _ q328 _ (@HeckeWeil.Money.payLeft 709836800 q182 _ q227 q117 (@HeckeWeil.Money.payRight 709836800 _ _ q181 q117 (@HeckeWeil.Money.payLeaf 709836800 709836800 q117)))
       have q330 := HeckeWeil.Money.payLeft _ _ _ q322 _ (HeckeWeil.Money.payRight _ _ _ q308 _ q329)
       let q332 := HeckeWeil.Money.scale 1419673600 q117
       let q333 := q181 + q332
       let q334 := q333 + q227
       have q335 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 70983680 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ q187
       have q336 := HeckeWeil.Money.payRight _ _ _ q308 _ (HeckeWeil.Money.payLeft _ _ _ q334 _ q335)
       let q337 := HeckeWeil.Money.scale 709836800 q114
       let q338 := q337 + q186
       let q339 := HeckeWeil.Money.scale 70983680 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q338
       let q340 := q339 + q334
       let q341 := q308 + q340 + q322
       have q342 := HeckeWeil.Money.payScale 7098368 100 q341 (q308 + (q328 + q334) + q322) q114 (HeckeWeil.Money.payLeft _ _ _ q322 _ q336)
       have q343 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1455165440 (Real.log 1)) _ (@HeckeWeil.Money.payRight 7098368 q190 _ q189 q84 (@HeckeWeil.Money.payLeaf 42590208 7098368 q84))
       have q344 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 35491840
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004423837765
         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q343
       have q345 := HeckeWeil.Money.payLeft _ _ _ q322 _ (HeckeWeil.Money.payLeft _ _ _ q340 _ q344)
       let q346 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 35491840
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004423837765
         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 1455165440 (Real.log 1) + (q189 + HeckeWeil.Money.scale 49688576 q84)) + q340 + q322
       have q347 := HeckeWeil.Money.payScale 7098368 1 q341 q346 q84 q345
       have q349 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1455165440 (Real.log 1)) _ (@HeckeWeil.Money.payRight 42590208 _ _ q189 q84 (@HeckeWeil.Money.payLeaf 7098368 42590208 q84))
       have q350 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 35491840
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004423837765
         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q349
       have q351 := HeckeWeil.Money.payLeft _ _ _ q322 _ (HeckeWeil.Money.payLeft _ _ _ q340 _ q350)
       let q352 := HeckeWeil.Money.scale 7098368 q84
       let q353 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 35491840
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004423837765
         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 1455165440 (Real.log 1) + (q189 + q352))
       let q354 := q353 + q340 + q322
       have q355 := HeckeWeil.Money.payScale 14196736 3 q354 q346 q84 q351
       have q356 := HeckeWeil.Money.payLeft _ _ _ q322 _ (@HeckeWeil.Money.payRight 1419673600 q340 _ q353 q175 (@HeckeWeil.Money.payRight 1419673600 q334 _ q339 q175 (@HeckeWeil.Money.payRight 1419673600 q227 _ q333 q175 q222)))
       let q357 := q333 + (q183 + q221)
       let q358 := q339 + q357
       have q359 := HeckeWeil.Money.payScale 14196736 100 q354 (q353 + q358 + q322) q175 q356
       let q363 := HeckeWeil.Money.scale 0 q71
       have q364 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 35491840
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004423837765
         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 1455165440 (Real.log 1) + (q363 + q352))) _ (@HeckeWeil.Money.payLeft 35491840 _ q339 q357 _ (@HeckeWeil.Money.payLeft 35491840 _ _ q338 _
         (@HeckeWeil.Money.payLeaf 35491840 35491840 _)))
       have q365 := HeckeWeil.Money.payLeft _ _ _ q352 _ (HeckeWeil.Money.payLeaf 0 35491840 q71)
       have q366 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1455165440 (Real.log 1)) _ q365
       have q367 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 35491840
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004423837765
         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q366
       have q368 := HeckeWeil.Money.payLeft _ _ _ q322 _ (HeckeWeil.Money.payLeft _ _ _ q358 _ q367)
       have q369 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q322 _ q364) q368
       have q370 := HeckeWeil.Money.payRight _ _ _ q363 _ (HeckeWeil.Money.payLeaf 7098368 35491840 q84)
       have q371 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1455165440 (Real.log 1)) _ q370
       have q372 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 35491840
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004423837765
         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q371
       let q373 := HeckeWeil.Money.scale 35491840 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q338
       let q374 := q373 + q357
       have q375 := HeckeWeil.Money.payLeft _ _ _ q322 _ (HeckeWeil.Money.payLeft _ _ _ q374 _ q372)
       have q382 := fun (q376 : 0 < q113) (q377 : 0 < HeckeWeil.Money.NormLemma.qp 0 99) (q378 : 0 ≤ q49) => have q381 := (fun (q379 : q49 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.rpZeroPos _ _ q377 q378 q379) q376 :);
         (HeckeWeil.Money.refuteLe _ _ q381 :)
       have q385 := HeckeWeil.Money.payLeft _ _ _ q279 _ (@HeckeWeil.Money.payRight 1419673600 _ q238 q321 q196 (@HeckeWeil.Money.payLeft 1419673600 _ q197 q237 q196 (@HeckeWeil.Money.payLeaf 0 1419673600 q196)))
       let q386 := HeckeWeil.Money.scale 1455165440 (Real.log 1) + (q363 + q190)
       let q387 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 35491840
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004423837765
         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q386
       have q388 := HeckeWeil.Money.payRight _ _ _ (q387 + q374) _ (HeckeWeil.Money.payLeft _ _ _ q319 _ q385)
       have q389 := HeckeWeil.Money.payRight _ _ _ q373 _ (@HeckeWeil.Money.payRight 1419673600 _ q184 q333 q174 (@HeckeWeil.Money.payRight 1419673600 q221 _ q183 q174 (@HeckeWeil.Money.payLeaf 0 1419673600 q174)))
       let q390 := HeckeWeil.Money.scale 0 q196
       have q391 := HeckeWeil.Money.payLeft _ _ _ (q321 + (q390 + q237) + q279 + q319) _ (HeckeWeil.Money.payRight _ _ _ q387 _ q389)
       have q392 := HeckeWeil.Money.payLeft _ _ _ (q390 + q237) _ (HeckeWeil.Money.payLeaf 0 1419673600 q146)
       have q393 := HeckeWeil.Money.payLeft _ _ _ q319 _ (HeckeWeil.Money.payLeft _ _ _ q279 _ q392)
       let q394 := q373 + (q333 + q184)
       let q395 := q387 + q394
       have q396 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q391 (HeckeWeil.Money.payRight _ _ _ q395 _ q393)
       have q401 := HeckeWeil.Money.payLeft _ _ _ q279 _ (@HeckeWeil.Money.payRight 1419673600 _ _ q195 q172 (@HeckeWeil.Money.payRight 1419673600 q198 q237 q390 q172 (@HeckeWeil.Money.payLeaf 1419673600 1419673600 q172)))
       have q402 := HeckeWeil.Money.payRight _ _ _ q395 _ (HeckeWeil.Money.payLeft _ _ _ q319 _ q401)
       have q403 := HeckeWeil.Money.payRight _ _ _ (q195 + (q390 + q198)) _ (@HeckeWeil.Money.payLeft 1419673600 _ q233 q203 _ (@HeckeWeil.Money.payLeft 1419673600 _ _ q232 _ (@HeckeWeil.Money.payLeaf 0 1419673600 _)))
       have q404 := HeckeWeil.Money.payRight _ _ _ q395 _ (HeckeWeil.Money.payLeft _ _ _ q319 _ q403)
       have q405 := HeckeWeil.Money.payLeft _ _ _ q234 _ (@HeckeWeil.Money.payRight 1419673600 _ _ q195 q196 (@HeckeWeil.Money.payLeft 1419673600 q390 q197 q198 q196 (@HeckeWeil.Money.payLeaf 0 1419673600 q196)))
       have q406 := HeckeWeil.Money.payRight _ _ _ q395 _ (HeckeWeil.Money.payLeft _ _ _ q319 _ q405)
       have q411 := HeckeWeil.Money.payRight _ _ _ q199 _ (@HeckeWeil.Money.payRight 709836800 _ q203 q233 q201 (@HeckeWeil.Money.payLeft 709836800 _ _ q202 q201 (@HeckeWeil.Money.payLeaf 0 709836800 q201)))
       have q412 := HeckeWeil.Money.payRight _ _ _ q395 _ (HeckeWeil.Money.payLeft _ _ _ q319 _ q411)
       have q413 := HeckeWeil.Money.payLeaf 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004423837765 709836800 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
       have q414 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 35491840 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q413
       have q415 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q414
       have q416 := HeckeWeil.Money.payLeft _ _ _ q394 _ (HeckeWeil.Money.payLeft _ _ _ q386 _ q415)
       let q417 := HeckeWeil.Money.scale 0 q201
       let q418 := q417 + q202
       have q419 := HeckeWeil.Money.payLeft _ _ _ (q199 + (q233 + q418) + q319) _ q416
       have q420 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1419673600 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0))) _ (HeckeWeil.Money.payLeaf 0 709836800 q171)
       have q421 := HeckeWeil.Money.payRight _ _ _ q199 _ (HeckeWeil.Money.payLeft _ _ _ q418 _ q420)
       let q422 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 35491840
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005133674565
         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q386 + q394
       have q423 := HeckeWeil.Money.payRight _ _ _ q422 _ (HeckeWeil.Money.payLeft _ _ _ q319 _ q421)
       let q427 := HeckeWeil.Money.scale 0 q79
       let q428 := q427 + HeckeWeil.Money.scale 70983680 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
       let q429 := q428 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 35491840 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))
       have q430 := HeckeWeil.Money.payLeaf 0 35491840 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
       have q431 := HeckeWeil.Money.payRight _ _ _ q204 _ (HeckeWeil.Money.payLeft _ _ _ q205 _ q430)
       let q432 := q199 + (q200 + q418)
       have q433 := HeckeWeil.Money.payRight _ _ _ q432 _ (HeckeWeil.Money.payLeft _ _ _ q429 _ q431)
       have q434 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 70983680 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _
         (HeckeWeil.Money.payLeaf 0 35491840 q79)
       have q435 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 35491840 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q434
       have q436 := HeckeWeil.Money.payRight _ _ _ q432 _ (HeckeWeil.Money.payRight _ _ _ q206 _ q435)
       have q437 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q422 _ q433) (HeckeWeil.Money.payRight _ _ _ q422 _ q436)
       have q438 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeaf 35491840 35491840 q78)
       have q439 := HeckeWeil.Money.payLeft _ _ _ q429 _ (HeckeWeil.Money.payRight _ _ _ q204 _ q438)
       have q440 := HeckeWeil.Money.payRight _ _ _ q422 _ (HeckeWeil.Money.payRight _ _ _ q432 _ q439)
       have q443 := HeckeWeil.Money.payLeaf 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004968857600 164816965 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
       have q444 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 35491840 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q443
       have q445 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q444
       have q446 := HeckeWeil.Money.payLeft _ _ _ q394 _ (HeckeWeil.Money.payLeft _ _ _ q386 _ q445)
       let q447 := q204 + (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 70983680 q78)
       let q448 := q432 + (q447 + q429)
       let q449 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 35491840
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004968857600
         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q386 + q394
       let q450 := q449 + q448
       have q451 := HeckeWeil.Money.payScale 8665 19021 q450 (q422 + q448) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q448 _ q446)
       have q452 := HeckeWeil.Money.payRight _ _ _ q432 _ (@HeckeWeil.Money.payRight 35491840 q429 _ q447 _ (@HeckeWeil.Money.payRight 35491840 _ _ q428 _ (@HeckeWeil.Money.payLeft 35491840 _ _ _ _ q287)))
       have q453 := HeckeWeil.Money.payScale 8665 4096 q450 (q449 + (q432 + (q447 + (q428 + (HeckeWeil.Money.scale 35491840 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 35491840 (Real.log
         (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q449 _ q452)
       have q456 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 35491840 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 35491840 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _
         (@HeckeWeil.Money.payRight 35491840 _ _ q427 _ q259)
       have q457 := HeckeWeil.Money.payRight _ _ _ q432 _ (HeckeWeil.Money.payRight _ _ _ q447 _ q456)
       have q458 := HeckeWeil.Money.payRight _ _ _ q432 _ (@HeckeWeil.Money.payRight 35491840 _ q207 q447 q79 (@HeckeWeil.Money.payLeft 35491840 _ _ _ q79 (@HeckeWeil.Money.payLeft 35491840 q427 _ _ q79
         (HeckeWeil.Money.payLeaf 0 35491840 q79))))
       have q460 := HeckeWeil.Money.payLeft _ _ _ q190 _ (HeckeWeil.Money.payLeaf 0 35491840 q71)
       have q461 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1455165440 (Real.log 1)) _ q460
       have q462 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 35491840
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004968857600
         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q461
       let q463 := q204 + (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q205) + q207
       let q464 := q432 + q463
       have q465 := HeckeWeil.Money.payLeft _ _ _ q464 _ (HeckeWeil.Money.payLeft _ _ _ q394 _ q462)
       have q467 := HeckeWeil.Money.payRight _ _ _ q199 _ (@HeckeWeil.Money.payRight 511999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999994486122565 _ q418 q200 q64
         (@HeckeWeil.Money.payRight 511999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999994486122565 _ q202 q417 q64
         (@HeckeWeil.Money.payLeaf 0 511999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999994486122565 q64)))
       let q468 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 35491840
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004968857600
         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q301 + q394
       have q469 := HeckeWeil.Money.payRight _ _ _ q468 _ (HeckeWeil.Money.payLeft _ _ _ q463 _ q467)
       let q470 := HeckeWeil.Money.scale 0 q64
       let q471 := q199 + (q200 + (q417 + q470))
       have q472 := HeckeWeil.Money.payLeaf 511999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999994486122565 511999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999994486122565 q70
       have q473 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q205) _ q472
       have q474 := HeckeWeil.Money.payRight _ _ _ q471 _ (HeckeWeil.Money.payLeft _ _ _ q207 _ q473)
       have q480 := HeckeWeil.Money.payLeaf 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004968857600 511999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999994486122565
         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
       have q481 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 35491840 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q480
       have q482 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q481
       have q483 := HeckeWeil.Money.payLeft _ _ _ q394 _ (HeckeWeil.Money.payLeft _ _ _ q301 _ q482)
       let q484 := q471 + q463
       have q485 := HeckeWeil.Money.payScale 511999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999994486122565 1 (q468 + q484) (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 35491840
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1023999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999454980165
         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q301 + q394 + q484) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q484 _ q483)
       have q486 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q485 (@HeckeWeil.Money.payRight 511999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999994486122565 q484 q464 _ q64
         (HeckeWeil.Money.payLeft _ _ _ q463 _ q467))
       have q495 := fun (q490 : q104 < q70) (q491 : 0 < q69) => have q494 := (fun (q492 : q69 ≤ q106) => HeckeWeil.Money.absurdLe _ _ (@HeckeWeil.Money.Bridge.cmpLe _ q69 q70 (HeckeWeil.Money.Bridge.right q69) _ q106 q104
         (@HeckeWeil.Money.Bridge.dyadic _ q68 q91 (@HeckeWeil.Money.Bridge.right q68) 1) q491 q492) q490 :); (HeckeWeil.Money.refuteLe _ _ q494 :)
       have q500 := fun (q496 : 0 < q49) => have q499 := (fun (q497 : q48 ≤ 0) => have q498 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 99 0 q48) q497 :); (HeckeWeil.Money.absurdLe _ _ q498 q496 :) :);
         (HeckeWeil.Money.refuteLe _ _ q499 :)
       have q512 := HeckeWeil.Money.payLeaf 1419673600 35491840 (Real.log 1)
       have q513 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 35491840
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1023999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999454980165
         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q191 _ q512)
       have q514 := HeckeWeil.Money.payLeft _ _ _ q464 _ (HeckeWeil.Money.payLeft _ _ _ q394 _ q513)
       have q515 := HeckeWeil.Money.payLeaf 1023999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999454980165 70983680 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
       have q516 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 35491840 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q515
       have q517 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q516
       have q518 := HeckeWeil.Money.payLeft _ _ _ q394 _ (HeckeWeil.Money.payLeft _ _ _ q192 _ q517)
       let q519 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 35491840
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1023999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999525963845
         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q192
       let q520 := q519 + q394
       have q521 := HeckeWeil.Money.payScale 35491840 2 (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 35491840
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1023999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999454980165
         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q192 + q394 + q464) (q520 + q464) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q464 _ q518)
       have q522 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q521 (@HeckeWeil.Money.payRight 35491840 q464 _ q520 _ (@HeckeWeil.Money.payRight 35491840 q463 q208 q432 _ (@HeckeWeil.Money.payLeft 35491840 _ q206 q207 _ q431)))
       have q523 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
       have q526 := HeckeWeil.Money.payLeft _ _ _ q184 _ (@HeckeWeil.Money.payRight 709836800 _ q332 q181 q117 (@HeckeWeil.Money.payLeaf 709836800 709836800 q117))
       have q527 := HeckeWeil.Money.payRight _ _ _ q519 _ (HeckeWeil.Money.payRight _ _ _ q373 _ q526)
       let q528 := q432 + q208
       have q529 := HeckeWeil.Money.payLeaf 1023999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999525963845 709836800 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
       have q530 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 35491840 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q529
       have q531 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q530
       let q532 := q373 + q185
       have q533 := HeckeWeil.Money.payLeft _ _ _ q532 _ (HeckeWeil.Money.payLeft _ _ _ q192 _ q531)
       let q534 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 35491840
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1024000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000235800645
         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q192 + q532
       have q535 := HeckeWeil.Money.payScale 709836800 1 (q519 + q532 + q528) (q534 + q528) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q528 _ q533)
       have q536 := HeckeWeil.Money.payRight _ _ _ q200 _ (@HeckeWeil.Money.payLeft 709836800 q417 _ q202 q201 (@HeckeWeil.Money.payLeaf 0 709836800 q201))
       have q537 := HeckeWeil.Money.payLeft _ _ _ q208 _ (HeckeWeil.Money.payRight _ _ _ q199 _ q536)
       have q538 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q535 (HeckeWeil.Money.payRight _ _ _ q534 _ q537)
       have q544 := fun (q539 : q121 < q117) (q540 : 0 < q116) => have q543 := (fun (q541 : q116 ≤ q131) => HeckeWeil.Money.absurdLe _ _ (@HeckeWeil.Money.Bridge.cmpLe _ q116 q117 (HeckeWeil.Money.Bridge.right q116) _ q131 q121
         (@HeckeWeil.Money.Bridge.dyadic _ q111 q112 (@HeckeWeil.Money.Bridge.right q111) 1) q540 q541) q539 :); (HeckeWeil.Money.refuteLe _ _ q543 :)
       have q550 := HeckeWeil.Money.payLeaf 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000235800645 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
       have q551 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 35491840 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q550
       have q552 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q551
       have q553 := HeckeWeil.Money.payLeft _ _ _ q532 _ (HeckeWeil.Money.payLeft _ _ _ q192 _ q552)
       let q554 := q249 + q532 + q209
       have q555 := HeckeWeil.Money.payScale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 10000 q554 (q534 + q209) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
         (HeckeWeil.Money.payLeft _ _ _ q209 _ q553)
       have q561 := fun (q47 : q50 = q51 → q53 = q54 → 0 < q49 → q48 ≤ q53 → 0 < q54) (q55 : q50 = q51 → q56 = q51 → q56 ≤ q57 → 0 < q49 → HeckeWeil.Money.scale 32 q48 ≤ q57)
         (q58 : q50 = q51 → q56 = q51 → q56 ≤ q57 → 0 < q49 → HeckeWeil.Money.scale 64 q48 < q57)
         (q59 : (q64 < q70) → (q73 ≤ q48) → (q74 < q75) → (q75 ≤ q77) → (q78 ≤ q71) → (q78 = q80) → (q64 = q83) → (q84 = q85) → (q86 = q87) → (q89 = q90) → (q91 = q93) → (q92 = q96) → (q95 = q98) → (Real.log (Real.exp
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q79) → (HeckeWeil.Money.scale 4096 (Real.log
         (HeckeWeil.Money.NormLemma.qp 24 0)) ≤ HeckeWeil.Money.scale 19022 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) → (Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log
         (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) → (Real.log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log
         (HeckeWeil.Money.NormLemma.qp 3 0)) → (HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) → (HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log
         (HeckeWeil.Money.NormLemma.qp 1 0))) → (Real.log 1 = 0) → (Real.log (Real.exp
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) → (HeckeWeil.Money.scale 1
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1) → (q97 = q100) → (q99 = q101) → (q94 = q102) → (q81 = q103) → (@LT.lt ℝ _ 0 1) → q104 < q70)
         (q105 : q69 = q69 → q106 < q69 → q69 < q107) (q108 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) → q64 < q70 → q70 < q109 → 1 ≤ HeckeWeil.Money.scale 4 (Real.log
         (HeckeWeil.Money.NormLemma.qp 1 0))) (q110 : Real.log 1 ≤ HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log
         (HeckeWeil.Money.NormLemma.qp 1 0)) → q70 < q109 → q64 < q70 → q78 ≤ q71 → q78 = q80 → q112 = Real.log
         (HeckeWeil.Money.NormLemma.qp 1 0) + q70 → q64 = q83 → q84 = q85 → q89 = q90 → HeckeWeil.Money.scale 100 q114 = q90 → q117 = q119 → Real.log (Real.exp
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q79 → HeckeWeil.Money.scale 19021 (Real.log
         (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) → Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log
         (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1 → Real.log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log
         (HeckeWeil.Money.NormLemma.qp 3 0) → HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1 → Real.log 1 = 0 → Real.log (Real.exp
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 → HeckeWeil.Money.scale 1
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 → q81 = q103 → q118 = q120 → q121 < q117)
         (q122 : q130 = q130 → q116 < q130 → q131 < q116 → q116 ≤ q132) (q133 : q63 < q69) (q134 : q54 ≤ q48) (q135 : 0 < q113) (q136 : q117 = q119) (q137 : 0 < q116) (q138 : q91 = q93) (q139 : 0 < q68) (q140 : q92 = q96) (q141 : q95 = q98)
         (q142 : 0 < q125) (q143 : 0 < q62) (q144 : q56 ≤ q57) (q145 : HeckeWeil.Money.scale 2 q146 = q82) (q147 : q48 ≤ q53) (q148 : 0 ≤ q62) (q149 : q53 = q54) (q150 : Real.log (Real.exp
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q79) (q151 : HeckeWeil.Money.scale 4096 (Real.log
         (HeckeWeil.Money.NormLemma.qp 24 0)) ≤ HeckeWeil.Money.scale 19022 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q152 : HeckeWeil.Money.scale 19021 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 4096
         (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) (q153 : Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q154 : Real.log
         (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) (q155 : Real.log
         (HeckeWeil.Money.NormLemma.qp 7 0) = HeckeWeil.Money.scale 3 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q156 : HeckeWeil.Money.scale 10000 (Real.log
         (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q157 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q158 : Real.log 1 = 0) (q159 : q57 ≤ q76)
         (q160 : q116 < q130) (q161 : Real.log (Real.exp
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
         (q162 : HeckeWeil.Money.scale 1
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
         (q163 : q56 = q51) (q164 : q130 = q130) (q165 : q69 = q69) (q166 : q97 = q100) (q167 : q99 = q101) (q168 : q94 = q102) (q169 : q81 = q103) (q170 : q171 = HeckeWeil.Money.scale 2 q172) (q173 : q174 = -q175) (q176 : q118 = q120)
         (q177 : 0 < HeckeWeil.Money.NormLemma.qp 0 99) (q178 : q50 = q51) (q179 : @LT.lt ℝ _ 0 1) => have q215 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q210 (HeckeWeil.Money.payLeft _ _ _ q209 _ q214) (HeckeWeil.Money.flipEq _ _ q176) :);
         have q225 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q220 (HeckeWeil.Money.payNeg _ _ _ _ q224) (@HeckeWeil.Money.weakenEq q174 _ q173) :); have q244 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q231 q243
         (@HeckeWeil.Money.weakenEq q171 _ q170) :); have q245 := (HeckeWeil.Money.stepLL _ _ _ q215 (HeckeWeil.Money.stepLL _ _ _ q225 q244) :); have q258 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q252 q257
         (@HeckeWeil.Money.flipEq _ _ q162) :); have q263 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q241 _ q256) (HeckeWeil.Money.payRight _ _ _ q250 _ q262) (@HeckeWeil.Money.flipEq _ _ q161) :);
         have q269 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q268 (@HeckeWeil.Money.payZero 1348689920 _) (HeckeWeil.Money.weakenEq _ _ q158) :); have q270 := (HeckeWeil.Money.stepLL _ _ _ q258 (HeckeWeil.Money.stepLL _ _ _ q263 q269) :);
         have q286 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q274 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q282 q285) (@HeckeWeil.Money.weakenEq _ _ q155) :); have q300 := (HeckeWeil.Money.payLe _ _ _ _ _ _
         (HeckeWeil.Money.payPlus _ _ _ _ _ _ q294 q298) (HeckeWeil.Money.payLeft _ _ _ q293 _ q299) (@HeckeWeil.Money.flipEq _ _ q154) :); have q317 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q310 q313) q316
         (@HeckeWeil.Money.flipEq _ _ q153) :); have q318 := (HeckeWeil.Money.stepLL _ _ _ q286 (HeckeWeil.Money.stepLL _ _ _ q300 q317) :); have q326 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q323 q325
         (@HeckeWeil.Money.weakenEq _ q82 q145) :); have q331 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q327 q325) q330 (HeckeWeil.Money.flipEq _ _ q136) :); have q459 := (HeckeWeil.Money.payLe _ _ _ _ _ _
         (HeckeWeil.Money.payRight _ _ _ q449 _ q457) (HeckeWeil.Money.payRight _ _ _ q449 _ q458) q150 :); have q556 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q555
         (@HeckeWeil.Money.payScale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 6932 q554 _ _
         (@HeckeWeil.Money.payLeft 354918400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q209 _
         (@HeckeWeil.Money.payLeft 354918400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q249 q193 q532 _ (HeckeWeil.Money.payLeft _ _ _ q192 _ q247)))) q156 :); have q560 := (fun
         (q180 : 0 ≤ q49) => have q348 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q342 q347 (@HeckeWeil.Money.weakenEq _ q90 (@HeckeWeil.Money.DB.rpQ q49 0 99 q180)) :); have q360 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q355 q359
         (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.rpQ q49 2 99 q180)) :); have q361 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q326 q331) (HeckeWeil.Money.stepLL _ _ _ q348 q360) :);
         have q362 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q245 q270) (HeckeWeil.Money.stepLL _ _ _ q318 q361) :); have q383 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.protectCut _ q382 q135 q177 q180) :);
         have q384 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q369 q375 (HeckeWeil.Money.flipEq _ _ q383) :); have q397 := (HeckeWeil.Money.DB.rpPos _ (HeckeWeil.Money.NormLemma.qp 2 99) (HeckeWeil.Money.protectCut _ q382 q135 q177 q180) :);
         have q398 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q123) q397 :); have q399 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q398 q142) :);
         have q400 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q388 q396 (HeckeWeil.Money.weakenEq _ _ q399) :); have q407 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 7 0 q126) (HeckeWeil.Money.DB.mulPP _ _ q398 q142) :);
         have q408 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q407) :); have q409 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q402 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q404 q406) q408 :);
         have q410 := (HeckeWeil.Money.stepLL _ _ _ q384 (HeckeWeil.Money.stepLL _ _ _ q400 q409) :); have q424 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 1 0 q128) (HeckeWeil.Money.DB.evenPos _ 2 q407) :);
         have q425 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q424) :); have q426 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q412 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q419 q423) q425 :); have q441 := (q47 q178 q149
         (HeckeWeil.Money.protectCut _ q382 q135 q177 q180) q147 :); have q442 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q441) :); have q454 := (HeckeWeil.Money.stepLL _ _ _
         (HeckeWeil.Money.payLe _ _ _ _ _ _ q437 q440 q442) (HeckeWeil.Money.payLe _ _ _ _ _ _ q451 q453 q152) :); have q455 := (HeckeWeil.Money.stepLL _ _ _ q410 (HeckeWeil.Money.stepLL _ _ _ q426 q454) :);
         have q466 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 35491840 _ _ q449 q78 (@HeckeWeil.Money.payRight 35491840 _ _ q432 q78 (@HeckeWeil.Money.payLeft 35491840 _ q447 q207 q78
         (HeckeWeil.Money.payRight _ _ _ q204 _ q438)))) q465 (@HeckeWeil.Money.Bridge.cmpLe _ q54 q78 (@HeckeWeil.Money.Bridge.right q54) _ q48 q71 (@HeckeWeil.Money.Bridge.right q48) q441 q134) :); have q475 := (HeckeWeil.Money.DB.rpPos _
         (HeckeWeil.Money.NormLemma.qp 0 9) (HeckeWeil.Money.protectCut _ q382 q135 q177 q180) :); have q476 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q60) q475 :); have q477 := (HeckeWeil.Money.Bridge.cmpLt _ _ _
         (HeckeWeil.Money.Bridge.right q63) _ _ _ (HeckeWeil.Money.Bridge.right q69) (HeckeWeil.Money.DB.mulPP _ _ q476 q143) q133 :); have q478 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q469
         (HeckeWeil.Money.payRight _ _ _ q468 _ q474) q477 :); have q479 := (HeckeWeil.Money.stepLT _ _ _ q459 (HeckeWeil.Money.stepLT _ _ _ q466 q478) :); have q487 := (HeckeWeil.Money.DB.rpNN _ (HeckeWeil.Money.NormLemma.qp 0 9) q180 :);
         have q488 := (HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q60) q487 :); have q489 := (HeckeWeil.Money.DB.addNP _ _ (HeckeWeil.Money.DB.mulNN _ _ q488 q148) q139 :); have q501 := (HeckeWeil.Money.protectCut _ q500
         (HeckeWeil.Money.protectCut _ q382 q135 q177 q180) :); have q502 := (HeckeWeil.Money.Bridge.tangent _ _ _ (HeckeWeil.Money.Bridge.right q48) 128 q501 :); have q503 := (q58 q178 q163 q144
         (HeckeWeil.Money.protectCut _ q382 q135 q177 q180) :); have q504 := (HeckeWeil.Money.Bridge.cmpLt _ (HeckeWeil.Money.scale 64 q48) _ (@HeckeWeil.Money.Bridge.dyadic _ q48 q71 (HeckeWeil.Money.Bridge.right q48) 6) _ _ _
         (HeckeWeil.Money.Bridge.right q57) q501 q503 :); have q505 := (q55 q178 q163 q144 (HeckeWeil.Money.protectCut _ q382 q135 q177 q180) :); have q506 := (HeckeWeil.Money.Bridge.pay _ (HeckeWeil.Money.scale 32 q48) _
         (@HeckeWeil.Money.Bridge.dyadic _ q48 q71 (HeckeWeil.Money.Bridge.right q48) 5) _ _ _ (HeckeWeil.Money.Bridge.right q57) q501 q505 :); have q507 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q476 q143) :);
         have q508 := (q59 q477 q502 q504 (HeckeWeil.Money.DB.logPosLe _ _ q506 q159) (@HeckeWeil.Money.Bridge.cmpLe _ q54 q78 (@HeckeWeil.Money.Bridge.right q54) _ q48 q71 (HeckeWeil.Money.Bridge.right q48) q441 q134)
         (HeckeWeil.Money.DB.mulLogP _ _ q441) q507 q383 (HeckeWeil.Money.DB.rpQ _ 1000000 999999 q180) (HeckeWeil.Money.DB.rpQ _ 0 9 q180) q138 q140 q141 q150 q151 q153 q154 q156 q157 q158 q161 q162 q166 q167 q168 q169 q179 :);
         have q509 := (q105 q165 (HeckeWeil.Money.protectCut _ q495 q508 q489) :); have q510 := (HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right q69) _ q107 _ (@HeckeWeil.Money.Bridge.dyadic _ q63 q64
         (HeckeWeil.Money.Bridge.right q63) 1) q489 q509 :); have q511 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q468 _ q474) q486 q510 :); have q524 := (HeckeWeil.Money.Bridge.cmpLe _ _ _
         (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q523 2) q179 (q108 q157 q477 q510) :);
         have q525 := (HeckeWeil.Money.stepTL _ _ _ q511 (HeckeWeil.Money.payLe _ _ _ _ _ _ q514 q522 q524) :); have q545 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 1 0 q69) q489 :); have q546 := (q110 q524 q510 q477
         (@HeckeWeil.Money.Bridge.cmpLe _ q54 q78 (@HeckeWeil.Money.Bridge.right q54) _ q48 q71 (HeckeWeil.Money.Bridge.right q48) q441 q134) (HeckeWeil.Money.DB.mulLogP _ _ q441) (HeckeWeil.Money.DB.mulLogP _ _ q545) q507 q383
         (HeckeWeil.Money.DB.rpQ _ 0 9 q180) (HeckeWeil.Money.DB.rpQ _ 0 99 q180) q136 q150 q152 q153 q154 q156 q158 q161 q162 q169 q176 :); have q547 := (q122 q164 q160 (HeckeWeil.Money.protectCut _ q544 q546 q137) :);
         have q548 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q116) _ q132 _ (@HeckeWeil.Money.Bridge.dyadic _ q129 q201 (@HeckeWeil.Money.Bridge.right q129) 1) q137 q547 :);
         have q549 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q528 _ q527) q538 q548 :); have q557 := (HeckeWeil.Money.stepTT _ _ _ q525 (HeckeWeil.Money.stepLT _ _ _ q549 q556) :);
         have q558 := (HeckeWeil.Money.stepLT _ _ _ q455 (HeckeWeil.Money.stepTT _ _ _ q479 q557) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q362 q558) :) :); (HeckeWeil.Money.refuteLe _ _ q560 :)
       let q567 := HeckeWeil.Money.scale 0 q49
       let q568 := HeckeWeil.Money.scale 100 q54 + HeckeWeil.Money.scale 100 q53
       let q569 := q51 + q567 + q568
       have q570 := HeckeWeil.Money.payScale 1 1 q569 (q51 + q50 + q568) q49 (@HeckeWeil.Money.payLeft 1 _ _ _ q49 (@HeckeWeil.Money.payRight 1 _ q50 q51 q49 (@HeckeWeil.Money.payLeaf 0 1 q49)))
       have q571 := HeckeWeil.Money.payScale 1 100 q569 (HeckeWeil.Money.scale 200 q48 + q567 + q568) q48 (@HeckeWeil.Money.payLeft 100 _ _ q568 q48 (@HeckeWeil.Money.payLeft 100 q51 _ q567 q48 (@HeckeWeil.Money.payLeaf 100 100 q48)))
       have q573 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 100 q54) _ (HeckeWeil.Money.payLeaf 0 100 q53)
       have q574 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 q48 + q567) _ q573
       have q575 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q53) _ (HeckeWeil.Money.payLeaf 100 100 q54)
       have q576 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 q48 + q567) _ q575
       have q578 := HeckeWeil.Money.payZero 1 (HeckeWeil.Money.scale 200 q48 + q567 + (HeckeWeil.Money.scale 200 q54 + HeckeWeil.Money.scale 0 q53))
       have q579 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 q48) _ (HeckeWeil.Money.payLeaf 0 1 q49)
       have q580 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 200 q54 + HeckeWeil.Money.scale 0 q53) _ q579
       have q586 := fun (q562 : q50 = q51) (q563 : q53 = q54) (q564 : 0 < q49) (q565 : q48 ≤ q53) => have q572 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q570 q571 (HeckeWeil.Money.weakenEq _ _ q562) :);
         have q577 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q574 q576 (HeckeWeil.Money.weakenEq _ _ q563) :); have q581 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 100 _ _ _ q48 (@HeckeWeil.Money.payLeft 100 q51 _ q50 q48
         (@HeckeWeil.Money.payLeaf 100 100 q48))) (@HeckeWeil.Money.payRight 100 _ q568 _ q53 q573) q565 :); have q585 := (fun (q566 : q54 ≤ 0) => have q582 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 100 _ _ _ q54 _
         (@HeckeWeil.Money.payRight 100 _ _ _ q54 q575) (@HeckeWeil.Money.payZero 100 _) q566) q581 :); have q583 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q578 q580 q564) q582 :);
         have q584 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q572 q577) q583 :); (HeckeWeil.Money.crash _ q584 :) :); (HeckeWeil.Money.refuteLe _ _ q585 :)
       let q592 := HeckeWeil.Money.scale 2500 q48
       let q593 := HeckeWeil.Money.scale 25 q57 + HeckeWeil.Money.scale 25 q56
       let q594 := q592 + q567 + q593
       let q595 := HeckeWeil.Money.scale 17 q49
       let q596 := q592 + q595 + q593
       have q597 := HeckeWeil.Money.payScale 17 1 q594 q596 q49 (@HeckeWeil.Money.payLeft 17 _ _ _ q49 (@HeckeWeil.Money.payRight 17 q567 _ _ q49 (@HeckeWeil.Money.payLeaf 0 17 q49)))
       let q598 := HeckeWeil.Money.scale 4200 q48 + q567 + q593
       have q599 := HeckeWeil.Money.payScale 17 100 q594 q598 q48 (@HeckeWeil.Money.payLeft 1700 _ _ q593 q48 (@HeckeWeil.Money.payLeft 1700 q592 _ q567 q48 (@HeckeWeil.Money.payLeaf 2500 1700 q48)))
       have q601 := HeckeWeil.Money.payScale 25 100 (HeckeWeil.Money.scale 1700 q48 + q567 + q593) q598 q48 (@HeckeWeil.Money.payLeft 2500 _ _ q593 q48 (@HeckeWeil.Money.payLeft 2500 _ _ q567 q48 (@HeckeWeil.Money.payLeaf 1700 2500 q48)))
       have q603 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 25 q57) _ (HeckeWeil.Money.payLeaf 25 25 q56)
       have q604 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1700 q48 + q567) _ q603
       have q605 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 25 q56) _ (HeckeWeil.Money.payLeaf 25 25 q57)
       have q606 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1700 q48 + q567) _ q605
       have q607 := HeckeWeil.Money.payZero 17 (HeckeWeil.Money.scale 1700 q48 + q567 + (HeckeWeil.Money.scale 50 q57 + HeckeWeil.Money.scale 25 q56))
       have q608 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1700 q48) _ (HeckeWeil.Money.payLeaf 0 17 q49)
       have q609 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 50 q57 + HeckeWeil.Money.scale 25 q56) _ q608
       have q610 := HeckeWeil.Money.payScale 25 32 (HeckeWeil.Money.scale 1700 q48 + q595 + q593) q596 q48 (@HeckeWeil.Money.payLeft 800 _ _ q593 q48 (@HeckeWeil.Money.payLeft 800 _ q592 q595 q48 (@HeckeWeil.Money.payLeaf 1700 800 q48)))
       have q616 := fun (q587 : q50 = q51) (q588 : q56 = q51) (q589 : q56 ≤ q57) (q590 : 0 < q49) => have q600 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q597 q599 (HeckeWeil.Money.weakenEq _ _ q587) :);
         have q602 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q601 (@HeckeWeil.Money.payRight 25 q593 _ _ q56 (@HeckeWeil.Money.payRight 25 _ _ _ q56 (@HeckeWeil.Money.payLeaf 25 25 q56))) (HeckeWeil.Money.flipEq _ _ q588) :); have q615 := (fun
         (q591 : q57 < HeckeWeil.Money.scale 32 q48) => have q611 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payRight 25 q593 _ _ q57 q605) q610 q591 :); have q612 := (HeckeWeil.Money.stepTT _ _ _
         (HeckeWeil.Money.payLt _ _ _ _ _ _ q607 q609 q590) q611 :); have q613 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q604 q606 q589) q612 :); have q614 := (HeckeWeil.Money.stepLT _ _ _
         (HeckeWeil.Money.stepLL _ _ _ q600 q602) q613 :); (HeckeWeil.Money.crash _ q614 :) :); (HeckeWeil.Money.refuteLt _ _ q615 :)
       let q622 := HeckeWeil.Money.scale 9 q49
       let q623 := q592 + q622 + q593
       have q624 := HeckeWeil.Money.payScale 9 1 q594 q623 q49 (@HeckeWeil.Money.payLeft 9 _ _ q593 q49 (@HeckeWeil.Money.payRight 9 q567 _ q592 q49 (@HeckeWeil.Money.payLeaf 0 9 q49)))
       let q625 := HeckeWeil.Money.scale 3400 q48 + q567 + q593
       have q626 := HeckeWeil.Money.payScale 9 100 q594 q625 q48 (@HeckeWeil.Money.payLeft 900 _ _ q593 q48 (@HeckeWeil.Money.payLeft 900 q592 _ q567 q48 (@HeckeWeil.Money.payLeaf 2500 900 q48)))
       have q628 := HeckeWeil.Money.payScale 25 100 (HeckeWeil.Money.scale 900 q48 + q567 + q593) q625 q48 (@HeckeWeil.Money.payLeft 2500 _ _ q593 q48 (@HeckeWeil.Money.payLeft 2500 _ _ q567 q48 (@HeckeWeil.Money.payLeaf 900 2500 q48)))
       have q630 := HeckeWeil.Money.payZero 9 (HeckeWeil.Money.scale 900 q48 + q567 + (HeckeWeil.Money.scale 50 q57 + HeckeWeil.Money.scale 25 q56))
       have q631 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 900 q48) _ (HeckeWeil.Money.payLeaf 0 9 q49)
       have q632 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 50 q57 + HeckeWeil.Money.scale 25 q56) _ q631
       have q633 := HeckeWeil.Money.payScale 25 64 (HeckeWeil.Money.scale 900 q48 + q622 + q593) q623 q48 (@HeckeWeil.Money.payLeft 1600 _ _ q593 q48 (@HeckeWeil.Money.payLeft 1600 _ q592 q622 q48 (@HeckeWeil.Money.payLeaf 900 1600 q48)))
       have q639 := fun (q617 : q50 = q51) (q618 : q56 = q51) (q619 : q56 ≤ q57) (q620 : 0 < q49) => have q627 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q624 q626 (HeckeWeil.Money.weakenEq _ _ q617) :);
         have q629 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q628 (@HeckeWeil.Money.payRight 25 q593 _ _ q56 q603) (HeckeWeil.Money.flipEq _ _ q618) :); have q638 := (fun (q621 : q57 ≤ HeckeWeil.Money.scale 64 q48) =>
         have q634 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 25 q593 _ _ q57 q605) q633 q621 :); have q635 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q630 q632 q620) q634 :);
         have q636 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 25 _ _ _ q56 q57 (@HeckeWeil.Money.payRight 25 q593 _ _ q56 q603) (@HeckeWeil.Money.payRight 25 q593 _ _ q57 q605) q619) q635 :);
         have q637 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q627 q629) q636 :); (HeckeWeil.Money.crash _ q637 :) :); (HeckeWeil.Money.refuteLe _ _ q638 :)
       let q669 := HeckeWeil.Money.scale 8711237304404617840687054612643216466539762073599999999999999999999999999999999999999999999999999922368937638067807650933244113968712136783714850499256320 q84
       let q670 := HeckeWeil.Money.scale 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022858434825630 q82
       let q671 := q669 + (HeckeWeil.Money.scale 8711237304404617840687054612643216466539762073599999999999999999999999999999999999999999999999999922368937638067807650933244113968712136783714850499256320 (Real.log
         (HeckeWeil.Money.NormLemma.qp 99 0)) + q670)
       let q672 := HeckeWeil.Money.scale 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022858434825630 q64
       let q673 := HeckeWeil.Money.scale 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022858434825630 q94
       let q674 := q672 + q673
       have q675 := HeckeWeil.Money.payLeaf 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022858434825630 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022858434825630 q88
       have q676 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022858434825630 q81) _ q675
       have q677 := HeckeWeil.Money.payRight _ _ _ q671 _ (HeckeWeil.Money.payLeft _ _ _ q674 _ q676)
       let q678 := HeckeWeil.Money.scale 30720000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001371506089537800 q48 + HeckeWeil.Money.scale 388993746313400231765070778880328691944974339678607680
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
       let q679 := HeckeWeil.Money.scale 8711237304404617840687054612643216466539762073599999999999999999999999999999999999999999999999999922757931384381207882698314892849040828728689190177864000 q71
       let q680 := HeckeWeil.Money.scale 8711237304404617840687054612643216466539762073599999999999999999999999999999999999999999999999999922368937638067807650933244113968712136783714850499256320 (Real.log 1) + q679
       let q681 := HeckeWeil.Money.scale 57878949998702131100604709654193049634973024869223999999999999999999999999999999999999999999999999534775136212308118613310270700135948825817796590062000000 (Real.log
         (HeckeWeil.Money.NormLemma.qp 1 0)) + q680
       let q682 := HeckeWeil.Money.scale 3889946174362595493675372451193237172715956670386076800000000000000000000000000000000000000000000000388916115328669284303669173526048014937790416420864000 1 + q678 + q681
       let q683 := HeckeWeil.Money.scale 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022858434825630 q99
       let q684 := HeckeWeil.Money.scale 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022858434825630 q97
       let q685 := HeckeWeil.Money.scale 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022858434825630 q95
       let q686 := q683 + (q684 + q685)
       let q687 := HeckeWeil.Money.scale 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022858434825630 q92
       let q688 := HeckeWeil.Money.scale 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022858434825630 q91
       let q689 := HeckeWeil.Money.scale 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022858434825630 q70
       let q690 := q689 + HeckeWeil.Money.scale 8711228593176024664662389950253266213273548799999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790898773757000000 q75
       let q691 := q687 + q688 + q690
       let q692 := q686 + q691
       let q693 := HeckeWeil.Money.scale 8711228593176024664662389950253266213273548799999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790898773757000000 q77
       let q694 := HeckeWeil.Money.scale 388993746313400231765070778880328691944974339678607680 q78
       let q695 := HeckeWeil.Money.scale 388993746313400231765070778880328691944974339678607680 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q694
       let q696 := q693 + q695
       let q697 := HeckeWeil.Money.scale 388993746313400231765070778880328691944974339678607680 q79
       let q698 := q697 + HeckeWeil.Money.scale 388993746313400231765070778880328691944974339678607680 (Real.log (Real.exp
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 8711237304404617840687054612643216466539762073599999999999999999999999999999999999999999999999999922368937638067807650933244113968712136783714850499256320
         (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 8711237304404617840687054612643216466539762073599999999999999999999999999999999999999999999999999922368937638067807650933244113968712136783714850499256320
         (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))
       let q699 := q696 + q698
       let q700 := q692 + q699
       have q701 := HeckeWeil.Money.payLeft _ _ _ q700 _ (HeckeWeil.Money.payRight _ _ _ q682 _ q677)
       have q702 := HeckeWeil.Money.payLeaf 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022858434825630 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022858434825630 q81
       have q703 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1024000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045716869651260 q88) _ q702
       have q704 := HeckeWeil.Money.payRight _ _ _ q671 _ (HeckeWeil.Money.payLeft _ _ _ q674 _ q703)
       have q705 := HeckeWeil.Money.payLeft _ _ _ q700 _ (HeckeWeil.Money.payRight _ _ _ q682 _ q704)
       let q707 := HeckeWeil.Money.scale 1024000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045716869651260 q81
       let q708 := HeckeWeil.Money.scale 1024000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045716869651260 q88 + q707
       have q709 := HeckeWeil.Money.payRight _ _ _ q708 _ (@HeckeWeil.Money.payRight 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022858434825630 _ q673 q672 q94
         (@HeckeWeil.Money.payLeaf 0 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022858434825630 q94))
       have q710 := HeckeWeil.Money.payRight _ _ _ q682 _ (HeckeWeil.Money.payRight _ _ _ q671 _ q709)
       have q711 := HeckeWeil.Money.payLeaf 30720000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001371506089537800 5120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000228584348256300 q48
       have q712 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 388993746313400231765070778880328691944974339678607680
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q711
       have q713 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3889946174362595493675372451193237172715956670386076800000000000000000000000000000000000000000000000388916115328669284303669173526048014937790416420864000 1) _ q712
       let q714 := q708 + (q672 + HeckeWeil.Money.scale 0 q94)
       let q715 := q671 + q714
       have q716 := HeckeWeil.Money.payLeft _ _ _ q715 _ (HeckeWeil.Money.payLeft _ _ _ q681 _ q713)
       let q717 := HeckeWeil.Money.scale 3889946174362595493675372451193237172715956670386076800000000000000000000000000000000000000000000000388916115328669284303669173526048014937790416420864000 1 + (HeckeWeil.Money.scale 35840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001600090437794100 q48 + HeckeWeil.Money.scale 388993746313400231765070778880328691944974339678607680
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + q681 + q715 + q700
       have q718 := HeckeWeil.Money.payScale 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022858434825630 10 (q682 + q715 + q700) q717 q48 (HeckeWeil.Money.payLeft _ _ _ q700 _ q716)
       have q720 := HeckeWeil.Money.payLeaf 5120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000228584348256300 30720000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001371506089537800 q48
       have q721 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 388993746313400231765070778880328691944974339678607680
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q720
       have q722 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3889946174362595493675372451193237172715956670386076800000000000000000000000000000000000000000000000388916115328669284303669173526048014937790416420864000 1) _ q721
       have q723 := HeckeWeil.Money.payLeft _ _ _ q715 _ (HeckeWeil.Money.payLeft _ _ _ q681 _ q722)
       let q724 := HeckeWeil.Money.scale 5120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000228584348256300 q48
       let q725 := q724 + HeckeWeil.Money.scale 388993746313400231765070778880328691944974339678607680 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
       let q726 := HeckeWeil.Money.scale 3889946174362595493675372451193237172715956670386076800000000000000000000000000000000000000000000000388916115328669284303669173526048014937790416420864000 1 + q725 + q681 + q715
       have q727 := HeckeWeil.Money.payScale 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022858434825630 60 (q726 + q700) q717 q48 (HeckeWeil.Money.payLeft _ _ _ q700 _ q723)
       have q728 := HeckeWeil.Money.payLeft _ _ _ q699 _ (@HeckeWeil.Money.payLeft 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022858434825630 q686 _ q691 q99
         (@HeckeWeil.Money.payLeft 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022858434825630 q683 _ _ q99
         (@HeckeWeil.Money.payLeaf 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022858434825630 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022858434825630 q99)))
       have q731 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1024000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045716869651260 q99) _
         (@HeckeWeil.Money.payLeft 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022858434825630 _ q684 q685 q97
         (@HeckeWeil.Money.payLeaf 0 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022858434825630 q97))
       have q732 := HeckeWeil.Money.payLeft _ _ _ q699 _ (HeckeWeil.Money.payLeft _ _ _ q691 _ q731)
       have q733 := HeckeWeil.Money.payLeaf 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022858434825630 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022858434825630 q99
       let q734 := HeckeWeil.Money.scale 0 q97
       have q735 := HeckeWeil.Money.payLeft _ _ _ (q734 + q685) _ q733
       have q736 := HeckeWeil.Money.payLeft _ _ _ q699 _ (HeckeWeil.Money.payLeft _ _ _ q691 _ q735)
       have q737 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q726 _ q736)
       have q739 := HeckeWeil.Money.payLeaf 8711228593176024664662389950253266213273600000000000000000000000000000000000000000000000000000388916115328669284303669173526048014937790416420864000 3889937463134002317650707788803286919449743396786076800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
       have q740 := HeckeWeil.Money.payLeft _ _ _ q681 _ (HeckeWeil.Money.payLeft _ _ _ q725 _ q739)
       let q741 := q683 + (q734 + q685) + q691
       let q742 := q741 + q699
       have q743 := HeckeWeil.Money.payLeft _ _ _ q742 _ (HeckeWeil.Money.payLeft _ _ _ q715 _ q740)
       let q744 := HeckeWeil.Money.scale 8711228593176024664662389950253266213273600000000000000000000000000000000000000000000000000000388916115328669284303669173526048014937790416420864000 1 + q725
       let q745 := q744 + q681 + q715
       let q746 := q745 + q742
       have q747 := HeckeWeil.Money.payScale 388993746313400231765070778880328691944974339678607680 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q746 (q726 + q742) 1 q743
       have q748 := HeckeWeil.Money.payLeaf 388993746313400231765070778880328691944974339678607680 388993746313400231765070778880328691944974339678607680
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
       have q749 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8711228593176024664662389950253266213273600000000000000000000000000000000000000000000000000000388916115328669284303669173526048014937790416420864000 1) _
         (HeckeWeil.Money.payRight _ _ _ q724 _ q748)
       have q750 := HeckeWeil.Money.payLeft _ _ _ q715 _ (HeckeWeil.Money.payLeft _ _ _ q681 _ q749)
       have q751 := HeckeWeil.Money.payScale 388993746313400231765070778880328691944974339678607680 1 q746
         (HeckeWeil.Money.scale 8711228593176024664662389950253266213273600000000000000000000000000000000000000000000000000000388916115328669284303669173526048014937790416420864000 1 + (q724 + HeckeWeil.Money.scale 777987492626800463530141557760657383889948679357215360
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + q681 + q715 + q742)
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ q742 _ q750)
       have q753 := HeckeWeil.Money.payLeaf 388993746313400231765070778880328691944974339678607680 388993746313400231765070778880328691944974339678607680 (Real.log (Real.exp
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
       have q754 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8711237304404617840687054612643216466539762073599999999999999999999999999999999999999999999999999922368937638067807650933244113968712136783714850499256320 (Real.log
         (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 8711237304404617840687054612643216466539762073599999999999999999999999999999999999999999999999999922368937638067807650933244113968712136783714850499256320 (Real.log
         (HeckeWeil.Money.NormLemma.qp 3 0))) _ (HeckeWeil.Money.payRight _ _ _ q697 _ q753)
       have q755 := HeckeWeil.Money.payRight _ _ _ q741 _ (HeckeWeil.Money.payRight _ _ _ q696 _ q754)
       have q758 := HeckeWeil.Money.payLeaf 388993746313400231765070778880328691944974339678607680 8711237304404617840687054612643216466539762073599999999999999999999999999999999999999999999999999921979943891754407419168173335088383444838740510820648640
         (Real.log 1)
       have q759 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 57878949998702131100604709654193049634973024869223999999999999999999999999999999999999999999999999534775136212308118613310270700135948825817796590062000000 (Real.log
         (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q679 _ q758)
       have q760 := HeckeWeil.Money.payLeft _ _ _ q715 _ (HeckeWeil.Money.payRight _ _ _ q744 _ q759)
       let q761 := q697 + HeckeWeil.Money.scale 777987492626800463530141557760657383889948679357215360 (Real.log (Real.exp
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
       let q762 := q741 + (q696 + (q761 + (HeckeWeil.Money.scale 8711237304404617840687054612643216466539762073599999999999999999999999999999999999999999999999999922368937638067807650933244113968712136783714850499256320 (Real.log
         (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 8711237304404617840687054612643216466539762073599999999999999999999999999999999999999999999999999922368937638067807650933244113968712136783714850499256320 (Real.log
         (HeckeWeil.Money.NormLemma.qp 3 0)))))
       have q764 := HeckeWeil.Money.payLeaf 0 8711237304404617840687054612643216466539762073599999999999999999999999999999999999999999999999999922368937638067807650933244113968712136783714850499256320 (Real.log
         (HeckeWeil.Money.NormLemma.qp 99 0))
       have q765 := HeckeWeil.Money.payRight _ _ _ q669 _ (HeckeWeil.Money.payLeft _ _ _ q670 _ q764)
       let q766 := HeckeWeil.Money.scale 388993746313400231765070778880328691944974339678607680 (Real.log 1) + q679
       let q767 := q744 + (HeckeWeil.Money.scale 57878949998702131100604709654193049634973024869223999999999999999999999999999999999999999999999999534775136212308118613310270700135948825817796590062000000 (Real.log
         (HeckeWeil.Money.NormLemma.qp 1 0)) + q766)
       have q768 := HeckeWeil.Money.payRight _ _ _ q767 _ (HeckeWeil.Money.payLeft _ _ _ q714 _ q765)
       have q769 := HeckeWeil.Money.payLeaf 8711237304404617840687054612643216466539762073599999999999999999999999999999999999999999999999999922368937638067807650933244113968712136783714850499256320 8711237304404617840687054612643216466539762073599999999999999999999999999999999999999999999999999922368937638067807650933244113968712136783714850499256320
         (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
       have q770 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8711237304404617840687054612643216466539762073599999999999999999999999999999999999999999999999999922368937638067807650933244113968712136783714850499256320 (Real.log
         (HeckeWeil.Money.NormLemma.qp 3 0))) _ q769
       have q771 := HeckeWeil.Money.payRight _ _ _ q696 _ (HeckeWeil.Money.payRight _ _ _ q761 _ q770)
       let q772 := q669 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q670) + q714
       let q773 := q767 + q772
       have q774 := HeckeWeil.Money.payRight _ _ _ q773 _ (HeckeWeil.Money.payRight _ _ _ q741 _ q771)
       let q775 := q761 + (HeckeWeil.Money.scale 17422474608809235681374109225286432933079524147199999999999999999999999999999999999999999999999999844737875276135615301866488227937424273567429700998512640 (Real.log
         (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 8711237304404617840687054612643216466539762073599999999999999999999999999999999999999999999999999922368937638067807650933244113968712136783714850499256320 (Real.log
         (HeckeWeil.Money.NormLemma.qp 3 0)))
       let q776 := q696 + q775
       let q777 := q741 + q776
       let q778 := q773 + q777
       have q779 := HeckeWeil.Money.payScale 8711237304404617840687054612643216466539762073599999999999999999999999999999999999999999999999999922368937638067807650933244113968712136783714850499256320 1 (q773 + q762) q778 (Real.log
         (HeckeWeil.Money.NormLemma.qp 24 0)) q774
       have q780 := HeckeWeil.Money.payLeaf 8711237304404617840687054612643216466539762073599999999999999999999999999999999999999999999999999922368937638067807650933244113968712136783714850499256320 8711237304404617840687054612643216466539762073599999999999999999999999999999999999999999999999999922368937638067807650933244113968712136783714850499256320
         (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
       have q781 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17422474608809235681374109225286432933079524147199999999999999999999999999999999999999999999999999844737875276135615301866488227937424273567429700998512640 (Real.log
         (HeckeWeil.Money.NormLemma.qp 24 0))) _ q780
       have q782 := HeckeWeil.Money.payRight _ _ _ q696 _ (HeckeWeil.Money.payRight _ _ _ q761 _ q781)
       have q783 := HeckeWeil.Money.payRight _ _ _ q773 _ (HeckeWeil.Money.payRight _ _ _ q741 _ q782)
       have q785 := HeckeWeil.Money.payLeaf 57878949998702131100604709654193049634973024869223999999999999999999999999999999999999999999999999534775136212308118613310270700135948825817796590062000000 17422474608809235681374109225286432933079524147199999999999999999999999999999999999999999999999999844737875276135615301866488227937424273567429700998512640
         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
       have q786 := HeckeWeil.Money.payRight _ _ _ q744 _ (HeckeWeil.Money.payLeft _ _ _ q766 _ q785)
       have q787 := HeckeWeil.Money.payLeft _ _ _ q777 _ (HeckeWeil.Money.payLeft _ _ _ q772 _ q786)
       have q788 := HeckeWeil.Money.payScale 8711237304404617840687054612643216466539762073599999999999999999999999999999999999999999999999999922368937638067807650933244113968712136783714850499256320 2 q778
         (q744 + (HeckeWeil.Money.scale 75301424607511366781978818879479482568052549016423999999999999999999999999999999999999999999999999379513011488443733915176758928073373099385226291060512640 (Real.log
         (HeckeWeil.Money.NormLemma.qp 1 0)) + q766) + q772 + q777) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q787
       have q789 := HeckeWeil.Money.payLeaf 388993746313400231765070778880328691944974339678607680 8711237304404617840687054612643216466539762073599999999999999999999999999999999999999999999999999922368937638067807650933244113968712136783714850499256320
         (Real.log 1)
       have q790 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 75301424607511366781978818879479482568052549016423999999999999999999999999999999999999999999999999379513011488443733915176758928073373099385226291060512640 (Real.log
         (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q679 _ q789)
       have q791 := HeckeWeil.Money.payLeft _ _ _ q772 _ (HeckeWeil.Money.payRight _ _ _ q744 _ q790)
       have q792 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q788 (HeckeWeil.Money.payLeft _ _ _ q777 _ q791)
       have q795 := HeckeWeil.Money.payLeft _ _ _ q691 _ (@HeckeWeil.Money.payRight 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022858434825630 _ _ q683 q95
         (@HeckeWeil.Money.payRight 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022858434825630 _ q685 q734 q95
         (@HeckeWeil.Money.payLeaf 0 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022858434825630 q95)))
       let q796 := HeckeWeil.Money.scale 8711237304404617840687054612643216466539762073599999999999999999999999999999999999999999999999999922757931384381207882698314892849040828728689190177864000 (Real.log 1) + q679
       let q797 := q744 + (HeckeWeil.Money.scale 75301424607511366781978818879479482568052549016423999999999999999999999999999999999999999999999999379513011488443733915176758928073373099385226291060512640 (Real.log
         (HeckeWeil.Money.NormLemma.qp 1 0)) + q796)
       let q798 := q797 + q772
       have q799 := HeckeWeil.Money.payRight _ _ _ q798 _ (HeckeWeil.Money.payLeft _ _ _ q776 _ q795)
       have q800 := HeckeWeil.Money.payLeaf 0 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022858434825630 q97
       let q801 := HeckeWeil.Money.scale 0 q95
       have q802 := HeckeWeil.Money.payRight _ _ _ q683 _ (HeckeWeil.Money.payLeft _ _ _ q801 _ q800)
       have q803 := HeckeWeil.Money.payLeft _ _ _ q776 _ (HeckeWeil.Money.payLeft _ _ _ q691 _ q802)
       have q804 := HeckeWeil.Money.payLeaf 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022858434825630 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022858434825630 q82
       have q805 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ q804
       have q806 := HeckeWeil.Money.payLeft _ _ _ q714 _ (HeckeWeil.Money.payRight _ _ _ q669 _ q805)
       let q807 := q683 + (q684 + q801)
       have q808 := HeckeWeil.Money.payLeft _ _ _ (q807 + q691 + q776) _ (HeckeWeil.Money.payRight _ _ _ q797 _ q806)
       have q809 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q798 _ q803) q808
       have q811 := HeckeWeil.Money.payRight _ _ _ q807 _ (@HeckeWeil.Money.payLeft 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022858434825630 _ _ q690 q92
         (@HeckeWeil.Money.payLeft 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022858434825630 _ q687 q688 q92
         (@HeckeWeil.Money.payLeaf 0 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022858434825630 q92)))
       let q812 := HeckeWeil.Money.scale 1024000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045716869651260 q82
       let q813 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q812
       let q814 := q669 + q813
       have q815 := HeckeWeil.Money.payRight _ _ _ (q797 + (q814 + q714)) _ (HeckeWeil.Money.payLeft _ _ _ q776 _ q811)
       let q816 := HeckeWeil.Money.scale 0 q92
       let q817 := q816 + q688 + q690
       have q818 := HeckeWeil.Money.payLeft _ _ _ q817 _ (@HeckeWeil.Money.payRight 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022858434825630 _ _ q683 q95
         (@HeckeWeil.Money.payRight 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022858434825630 q801 q685 q684 q95
         (@HeckeWeil.Money.payLeaf 0 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022858434825630 q95)))
       let q819 := q814 + (q708 + q674)
       let q820 := q797 + q819
       have q821 := HeckeWeil.Money.payRight _ _ _ q820 _ (HeckeWeil.Money.payLeft _ _ _ q776 _ q818)
       have q822 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022858434825630 _ _ _ q94
         (@HeckeWeil.Money.payRight 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022858434825630 _ _ q797 q94
         (@HeckeWeil.Money.payRight 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022858434825630 q714 _ q814 q94 q709))) q821
       have q824 := HeckeWeil.Money.payRight _ _ _ q686 _ (@HeckeWeil.Money.payLeft 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022858434825630 _ _ q690 q91
         (@HeckeWeil.Money.payRight 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022858434825630 _ q688 q816 q91
         (@HeckeWeil.Money.payLeaf 0 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022858434825630 q91)))
       have q825 := HeckeWeil.Money.payRight _ _ _ q820 _ (HeckeWeil.Money.payLeft _ _ _ q776 _ q824)
       have q826 := HeckeWeil.Money.payLeaf 75301424607511366781978818879479482568052549016423999999999999999999999999999999999999999999999999379513011488443733915176758928073373099385226291060512640 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022858434825630
         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
       have q827 := HeckeWeil.Money.payRight _ _ _ q744 _ (HeckeWeil.Money.payLeft _ _ _ q796 _ q826)
       let q828 := HeckeWeil.Money.scale 0 q91
       have q829 := HeckeWeil.Money.payLeft _ _ _ (q686 + (q816 + q828 + q690) + q776) _ (HeckeWeil.Money.payLeft _ _ _ q819 _ q827)
       have q830 := HeckeWeil.Money.payRight _ _ _ q686 _ (@HeckeWeil.Money.payLeft 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022858434825630 _ _ q690 q92
         (@HeckeWeil.Money.payLeft 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022858434825630 q816 q687 q828 q92
         (@HeckeWeil.Money.payLeaf 0 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022858434825630 q92)))
       let q831 := q744 + (HeckeWeil.Money.scale 75301424607511366781978818879479482568052549016935999999999999999999999999999999999999999999999999379513011488443733915176758928073373099385249149495338270 (Real.log
         (HeckeWeil.Money.NormLemma.qp 1 0)) + q796)
       let q832 := q831 + q819
       have q833 := HeckeWeil.Money.payRight _ _ _ q832 _ (HeckeWeil.Money.payLeft _ _ _ q776 _ q830)
       have q835 := HeckeWeil.Money.payRight _ _ _ q831 _ (@HeckeWeil.Money.payRight 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022858434825630 _ _ q814 q88
         (@HeckeWeil.Money.payLeft 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022858434825630 _ q708 q674 q88
         (@HeckeWeil.Money.payLeft 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022858434825630 _ _ q707 q88 q675)))
       let q836 := q687 + q828
       let q837 := q686 + (q836 + q690)
       let q838 := q837 + q776
       let q839 := HeckeWeil.Money.scale 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022858434825630 q88
       let q840 := q839 + q707 + q674
       let q841 := q831 + (q814 + q840) + q838
       have q842 := HeckeWeil.Money.payScale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 10 q841 (q832 + q838) q88 (HeckeWeil.Money.payLeft _ _ _ q838 _ q835)
       have q843 := HeckeWeil.Money.payRight _ _ _ q831 _ (@HeckeWeil.Money.payLeft 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q814 _ q840 q84
         (@HeckeWeil.Money.payLeft 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q669 _ q813 q84
         (@HeckeWeil.Money.payLeaf 8711237304404617840687054612643216466539762073599999999999999999999999999999999999999999999999999922368937638067807650933244113968712136783714850499256320 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q84)))
       let q844 := q831 + (HeckeWeil.Money.scale 8711237304404617840687054612643216466539762073651199999999999999999999999999999999999999999999999922368937638067807650933244113968712136783717136342738883 q84 + q813 + q840)
       let q845 := q844 + q838
       have q846 := HeckeWeil.Money.payScale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 1 q841 q845 q84 (HeckeWeil.Money.payLeft _ _ _ q838 _ q843)
       have q850 := HeckeWeil.Money.payRight _ _ _ q837 _
         (@HeckeWeil.Money.payLeft 8711228593176024664662389950253266213273548799999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790898773757000000 _ q696 q775 q77
         (@HeckeWeil.Money.payLeft 8711228593176024664662389950253266213273548799999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790898773757000000 _ q693 q695 q77
         (@HeckeWeil.Money.payLeaf 0 8711228593176024664662389950253266213273548799999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790898773757000000 q77)))
       let q851 := HeckeWeil.Money.scale 0 q77
       let q852 := q851 + q695
       let q853 := q837 + (q852 + q775)
       let q854 := q844 + q853
       have q855 := HeckeWeil.Money.payScale 8711228593176024664662389950253266213273548799999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790898773757 1000000 q854 q845 q77
         (HeckeWeil.Money.payRight _ _ _ q844 _ q850)
       have q856 := HeckeWeil.Money.payRight _ _ _ q831 _
         (@HeckeWeil.Money.payLeft 8711237304404617840687054612643216466539762073548799999999999999999999999999999999999999999999999922368937638067807650933244113968712136783712564655773757 _ _ q840 q84
         (@HeckeWeil.Money.payLeft 8711237304404617840687054612643216466539762073548799999999999999999999999999999999999999999999999922368937638067807650933244113968712136783712564655773757 _ _ q813 q84
         (@HeckeWeil.Money.payLeaf 8711237304404617840687054612643216466539762073651199999999999999999999999999999999999999999999999922368937638067807650933244113968712136783717136342738883 8711237304404617840687054612643216466539762073548799999999999999999999999999999999999999999999999922368937638067807650933244113968712136783712564655773757 q84)))
       have q857 := HeckeWeil.Money.payScale 8711228593176024664662389950253266213273548799999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790898773757 1000001 q854
         (q831 + (HeckeWeil.Money.scale 17422474608809235681374109225286432933079524147199999999999999999999999999999999999999999999999999844737875276135615301866488227937424273567429700998512640 q84 + q813 + q840) + q853) q84
         (HeckeWeil.Money.payLeft _ _ _ q853 _ q856)
       have q859 := HeckeWeil.Money.payRight _ _ _ q831 _
         (@HeckeWeil.Money.payLeft 8711237304404617840687054612643216466539762073599999999999999999999999999999999999999999999999999922368937638067807650933244113968712136783714850499256320 q814 _ q840 q84
         (@HeckeWeil.Money.payLeft 8711237304404617840687054612643216466539762073599999999999999999999999999999999999999999999999999922368937638067807650933244113968712136783714850499256320 q669 _ q813 q84
         (@HeckeWeil.Money.payLeaf 8711237304404617840687054612643216466539762073599999999999999999999999999999999999999999999999999922368937638067807650933244113968712136783714850499256320 8711237304404617840687054612643216466539762073599999999999999999999999999999999999999999999999999922368937638067807650933244113968712136783714850499256320 q84)))
       have q860 := HeckeWeil.Money.payRight _ _ _ q831 _
         (@HeckeWeil.Money.payLeft 8711237304404617840687054612643216466539762073599999999999999999999999999999999999999999999999999922368937638067807650933244113968712136783714850499256320 q814 _ q840 _
         (@HeckeWeil.Money.payRight 8711237304404617840687054612643216466539762073599999999999999999999999999999999999999999999999999922368937638067807650933244113968712136783714850499256320 q813 _ q669 _
         (@HeckeWeil.Money.payLeft 8711237304404617840687054612643216466539762073599999999999999999999999999999999999999999999999999922368937638067807650933244113968712136783714850499256320 _ _ q812 _ q764)))
       have q861 := HeckeWeil.Money.payLeaf 8711237304404617840687054612643216466539762073599999999999999999999999999999999999999999999999999922757931384381207882698314892849040828728689190177864000 8711237304404617840687054612643216466539762073599999999999999999999999999999999999999999999999999922368937638067807650933244113968712136783714850499256320 q71
       have q862 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8711237304404617840687054612643216466539762073599999999999999999999999999999999999999999999999999922757931384381207882698314892849040828728689190177864000
         (Real.log 1)) _ q861
       have q863 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 75301424607511366781978818879479482568052549016935999999999999999999999999999999999999999999999999379513011488443733915176758928073373099385249149495338270 (Real.log
         (HeckeWeil.Money.NormLemma.qp 1 0))) _ q862
       have q864 := HeckeWeil.Money.payLeft _ _ _ (q669 + (HeckeWeil.Money.scale 8711237304404617840687054612643216466539762073599999999999999999999999999999999999999999999999999922368937638067807650933244113968712136783714850499256320
         (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q812) + q840) _ (HeckeWeil.Money.payRight _ _ _ q744 _ q863)
       have q865 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q853 _ q860) (HeckeWeil.Money.payLeft _ _ _ q853 _ q864)
       let q867 := HeckeWeil.Money.scale 8711237304404617840687054612643216466539762073599999999999999999999999999999999999999999999999999922757931384381207882698314892849040828728689190177864000
         (Real.log 1) + HeckeWeil.Money.scale 17422474608809235681374109225286432933079524147199999999999999999999999999999999999999999999999999845126869022449015533631559006817752965512404040677120320 q71
       let q868 := q744 + (HeckeWeil.Money.scale 75301424607511366781978818879479482568052549016935999999999999999999999999999999999999999999999999379513011488443733915176758928073373099385249149495338270 (Real.log
         (HeckeWeil.Money.NormLemma.qp 1 0)) + q867)
       have q869 := HeckeWeil.Money.payRight _ _ _ q868 _ (@HeckeWeil.Money.payRight 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022858434825630 _ q840 q671 q81
         (@HeckeWeil.Money.payLeft 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022858434825630 _ _ q674 q81
         (@HeckeWeil.Money.payRight 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022858434825630 _ q707 q839 q81 q702)))
       have q870 := HeckeWeil.Money.payRight _ _ _ q868 _ (@HeckeWeil.Money.payLeft 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022858434825630 q671 _ q840 q82
         (@HeckeWeil.Money.payRight 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022858434825630 _ _ q669 q82
         (@HeckeWeil.Money.payRight 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022858434825630 q670 q812 _ q82 q804)))
       have q871 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q853 _ q869) (HeckeWeil.Money.payLeft _ _ _ q853 _ q870)
       let q872 := q839 + HeckeWeil.Money.scale 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022858434825630 q81
       have q873 := HeckeWeil.Money.payRight _ _ _ q872 _ (@HeckeWeil.Money.payLeft 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022858434825630 q672 _ q673 q64
         (@HeckeWeil.Money.payLeaf 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022858434825630 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022858434825630 q64))
       have q874 := HeckeWeil.Money.payRight _ _ _ q868 _ (HeckeWeil.Money.payRight _ _ _ q671 _ q873)
       let q877 := q427 + HeckeWeil.Money.scale 777987492626800463530141557760657383889948679357215360 (Real.log (Real.exp
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
       let q878 := q877 + (HeckeWeil.Money.scale 17422474608809235681374109225286432933079524147199999999999999999999999999999999999999999999999999844737875276135615301866488227937424273567429700998512640 (Real.log
         (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 8711237304404617840687054612643216466539762073599999999999999999999999999999999999999999999999999922368937638067807650933244113968712136783714850499256320 (Real.log
         (HeckeWeil.Money.NormLemma.qp 3 0)))
       have q879 := HeckeWeil.Money.payLeft _ _ _ q878 _ (@HeckeWeil.Money.payRight 388993746313400231765070778880328691944974339678607680 _ q695 q851 _
         (@HeckeWeil.Money.payLeft 388993746313400231765070778880328691944974339678607680 _ _ q694 _ (@HeckeWeil.Money.payLeaf 0 388993746313400231765070778880328691944974339678607680 _)))
       let q880 := q671 + (q872 + (HeckeWeil.Money.scale 1024000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045716869651260 q64 + q673))
       let q881 := q868 + q880
       have q882 := HeckeWeil.Money.payRight _ _ _ q881 _ (HeckeWeil.Money.payRight _ _ _ q837 _ q879)
       have q883 := HeckeWeil.Money.payLeaf 0 388993746313400231765070778880328691944974339678607680 q79
       have q884 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 777987492626800463530141557760657383889948679357215360 (Real.log (Real.exp
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q883
       have q885 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 17422474608809235681374109225286432933079524147199999999999999999999999999999999999999999999999999844737875276135615301866488227937424273567429700998512640 (Real.log
         (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 8711237304404617840687054612643216466539762073599999999999999999999999999999999999999999999999999922368937638067807650933244113968712136783714850499256320 (Real.log
         (HeckeWeil.Money.NormLemma.qp 3 0))) _ q884
       have q886 := HeckeWeil.Money.payRight _ _ _ q837 _ (HeckeWeil.Money.payRight _ _ _ q852 _ q885)
       have q887 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q882 (HeckeWeil.Money.payRight _ _ _ q881 _ q886)
       have q888 := HeckeWeil.Money.payLeaf 388993746313400231765070778880328691944974339678607680 388993746313400231765070778880328691944974339678607680 q78
       have q889 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q888
       have q890 := HeckeWeil.Money.payLeft _ _ _ q878 _ (HeckeWeil.Money.payRight _ _ _ q851 _ q889)
       have q891 := HeckeWeil.Money.payRight _ _ _ q881 _ (HeckeWeil.Money.payRight _ _ _ q837 _ q890)
       let q893 := q851 + (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 777987492626800463530141557760657383889948679357215360 q78)
       have q894 := HeckeWeil.Money.payRight _ _ _ q893 _
         (@HeckeWeil.Money.payRight 8711237304404617840687054612643216466539762073599999999999999999999999999999999999999999999999999922368937638067807650933244113968712136783714850499256320 _ _ q877 _ q770)
       have q895 := HeckeWeil.Money.payRight _ _ _ q881 _ (HeckeWeil.Money.payRight _ _ _ q837 _ q894)
       let q896 := q837 + (q893 + (q877 + (HeckeWeil.Money.scale 8711237304404617840687054612643216466539762073599999999999999999999999999999999999999999999999999922368937638067807650933244113968712136783714850499256320 (Real.log
         (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 8711237304404617840687054612643216466539762073599999999999999999999999999999999999999999999999999922368937638067807650933244113968712136783714850499256320 (Real.log
         (HeckeWeil.Money.NormLemma.qp 3 0)))))
       let q897 := q881 + q896
       have q898 := HeckeWeil.Money.payScale 2126766920020658652511487942539847770151309099999999999999999999999999999999999999999999999999999981047103915543898352278624051261892611519461633422670 4096 q897 (q881 + (q837 + (q893 + q878)))
         (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) q895
       have q899 := HeckeWeil.Money.payLeaf 75301424607511366781978818879479482568052549016935999999999999999999999999999999999999999999999999379513011488443733915176758928073373099385249149495338270 40455360352632968888073523642992984283818201700199999999999999999999999999999999999999999999999999639478010681476034457043986703103721256323199190966028740
         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
       have q900 := HeckeWeil.Money.payRight _ _ _ q744 _ (HeckeWeil.Money.payLeft _ _ _ q867 _ q899)
       have q901 := HeckeWeil.Money.payLeft _ _ _ q896 _ (HeckeWeil.Money.payLeft _ _ _ q880 _ q900)
       let q902 := q744 + (HeckeWeil.Money.scale 115756784960144335670052342522472466851870750717135999999999999999999999999999999999999999999999999018991022169919768372220745631177094355708448340461367010 (Real.log
         (HeckeWeil.Money.NormLemma.qp 1 0)) + q867) + q880
       have q903 := HeckeWeil.Money.payScale 2126766920020658652511487942539847770151309099999999999999999999999999999999999999999999999999999981047103915543898352278624051261892611519461633422670 19022 q897 (q902 + q896) (Real.log
         (HeckeWeil.Money.NormLemma.qp 1 0)) q901
       have q905 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8711237304404617840687054612643216466539762073599999999999999999999999999999999999999999999999999922368937638067807650933244113968712136783714850499256320 (Real.log
         (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 8711237304404617840687054612643216466539762073599999999999999999999999999999999999999999999999999922368937638067807650933244113968712136783714850499256320 (Real.log
         (HeckeWeil.Money.NormLemma.qp 3 0))) _ (@HeckeWeil.Money.payRight 388993746313400231765070778880328691944974339678607680 _ _ q427 _ q753)
       have q906 := HeckeWeil.Money.payRight _ _ _ q837 _ (HeckeWeil.Money.payRight _ _ _ q893 _ q905)
       have q907 := HeckeWeil.Money.payRight _ _ _ q837 _ (@HeckeWeil.Money.payRight 388993746313400231765070778880328691944974339678607680 _ q698 q893 q79
         (@HeckeWeil.Money.payLeft 388993746313400231765070778880328691944974339678607680 _ _ _ q79 (@HeckeWeil.Money.payLeft 388993746313400231765070778880328691944974339678607680 q427 q697 _ q79 q883)))
       have q909 := HeckeWeil.Money.payLeaf 17422474608809235681374109225286432933079524147199999999999999999999999999999999999999999999999999845126869022449015533631559006817752965512404040677120320 388993746313400231765070778880328691944974339678607680 q71
       have q910 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8711237304404617840687054612643216466539762073599999999999999999999999999999999999999999999999999922757931384381207882698314892849040828728689190177864000
         (Real.log 1)) _ q909
       have q911 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 115756784960144335670052342522472466851870750717135999999999999999999999999999999999999999999999999018991022169919768372220745631177094355708448340461367010 (Real.log
         (HeckeWeil.Money.NormLemma.qp 1 0))) _ q910
       have q912 := HeckeWeil.Money.payLeft _ _ _ q880 _ (HeckeWeil.Money.payRight _ _ _ q744 _ q911)
       let q913 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q694
       let q914 := q851 + q913 + q698
       have q915 := HeckeWeil.Money.payLeft _ _ _ (q837 + q914) _ q912
       have q918 := HeckeWeil.Money.payRight _ _ _ q686 _
         (@HeckeWeil.Money.payRight 8711228593176024664662389950253266213273548799999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790898773757000000 _ q690 q836 q75
         (@HeckeWeil.Money.payRight 8711228593176024664662389950253266213273548799999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790898773757000000 _ _ q689 q75
         (@HeckeWeil.Money.payLeaf 0 8711228593176024664662389950253266213273548799999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790898773757000000 q75)))
       let q919 := q744 + (HeckeWeil.Money.scale 115756784960144335670052342522472466851870750717135999999999999999999999999999999999999999999999999018991022169919768372220745631177094355708448340461367010 (Real.log
         (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 8711237304404617840687054612643216466539762073599999999999999999999999999999999999999999999999999922757931384381207882698314892849040828728689190177864000
         (Real.log 1) + HeckeWeil.Money.scale 17422474608809235681374109225286432933079524147199999999999999999999999999999999999999999999999999845515862768762415765396629785698081657457378380355728000 q71)) + q880
       have q920 := HeckeWeil.Money.payRight _ _ _ q919 _ (HeckeWeil.Money.payLeft _ _ _ q914 _ q918)
       let q921 := q686 + (q836 + (q689 + HeckeWeil.Money.scale 0 q75))
       have q922 := HeckeWeil.Money.payRight _ _ _ q921 _
         (@HeckeWeil.Money.payLeft 8711228593176024664662389950253266213273548799999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790898773757000000 _ _ q698 q77
         (@HeckeWeil.Money.payLeft 8711228593176024664662389950253266213273548799999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790898773757000000 q851 q693 q913 q77
         (@HeckeWeil.Money.payLeaf 0 8711228593176024664662389950253266213273548799999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790898773757000000 q77)))
       have q924 := HeckeWeil.Money.payLeaf 63489413401088187682078002820952869572229457917135999999999999999999999999999999999999999999999999484776930555604536781852871315239137472963055697919367010 52267371559056147987974339701519597279641292799999999999999999999999999999999999999999999999999999534214091614315231590367874315937956882745392642542000000
         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
       let q925 := HeckeWeil.Money.scale 8711237304404617840687054612643216466539762073599999999999999999999999999999999999999999999999999922757931384381207882698314892849040828728689190177864000
         (Real.log 1) + HeckeWeil.Money.scale 8711246015633211016711719275033166719805975347199999999999999999999999999999999999999999999999999923146847499709877167001984066375088843666479606598728000 q71
       have q926 := HeckeWeil.Money.payRight _ _ _ q744 _ (HeckeWeil.Money.payLeft _ _ _ q925 _ q924)
       let q927 := q693 + q913 + q698
       let q928 := q921 + q927
       have q929 := HeckeWeil.Money.payLeft _ _ _ q928 _ (HeckeWeil.Money.payLeft _ _ _ q880 _ q926)
       let q930 := q744 + (HeckeWeil.Money.scale 63489413401088187682078002820952869572229457917135999999999999999999999999999999999999999999999999484776930555604536781852871315239137472963055697919367010 (Real.log
         (HeckeWeil.Money.NormLemma.qp 1 0)) + q925) + q880
       have q931 := HeckeWeil.Money.payScale 8711228593176024664662389950253266213273548799999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790898773757000000 6 (q930 + q928)
         (q744 + (HeckeWeil.Money.scale 115756784960144335670052342522472466851870750717135999999999999999999999999999999999999999999999999018991022169919768372220745631177094355708448340461367010 (Real.log
         (HeckeWeil.Money.NormLemma.qp 1 0)) + q925) + q880 + q928) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q929
       have q932 := HeckeWeil.Money.payLeaf 8711246015633211016711719275033166719805975347199999999999999999999999999999999999999999999999999923146847499709877167001984066375088843666479606598728000 8711228593176024664662389950253266213273548799999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790898773757000000 q71
       have q933 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8711237304404617840687054612643216466539762073599999999999999999999999999999999999999999999999999922757931384381207882698314892849040828728689190177864000
         (Real.log 1)) _ q932
       have q934 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 115756784960144335670052342522472466851870750717135999999999999999999999999999999999999999999999999018991022169919768372220745631177094355708448340461367010 (Real.log
         (HeckeWeil.Money.NormLemma.qp 1 0))) _ q933
       have q935 := HeckeWeil.Money.payLeft _ _ _ q880 _ (HeckeWeil.Money.payRight _ _ _ q744 _ q934)
       have q936 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q931 (HeckeWeil.Money.payLeft _ _ _ q928 _ q935)
       let q938 := HeckeWeil.Money.scale 0 1 + q725
       have q939 := HeckeWeil.Money.payLeaf 8711237304404617840687054612643216466539762073599999999999999999999999999999999999999999999999999922757931384381207882698314892849040828728689190177864000 8711228593176024664662389950253266213273600000000000000000000000000000000000000000000000000000388916115328669284303669173526048014937790416420864000 q71
       have q940 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8711237304404617840687054612643216466539762073599999999999999999999999999999999999999999999999999922757931384381207882698314892849040828728689190177864000
         (Real.log 1)) _ q939
       have q941 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 63490528438348114213235079606866501990304756937935999999999999999999999999999999999999999999999999534558193317674205172722525526573283385000228999789959010 (Real.log
         (HeckeWeil.Money.NormLemma.qp 1 0))) _ q940
       have q942 := HeckeWeil.Money.payLeft _ _ _ q880 _ (HeckeWeil.Money.payRight _ _ _ q938 _ q941)
       let q943 := q837 + q927
       have q944 := HeckeWeil.Money.payLeaf 0 8711228593176024664662389950253266213273600000000000000000000000000000000000000000000000000000388916115328669284303669173526048014937790416420864000 1
       have q945 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 63490528438348114213235079606866501990304756937935999999999999999999999999999999999999999999999999534558193317674205172722525526573283385000228999789959010 (Real.log
         (HeckeWeil.Money.NormLemma.qp 1 0)) + q925) _ (HeckeWeil.Money.payLeft _ _ _ q725 _ q944)
       have q946 := HeckeWeil.Money.payLeft _ _ _ q943 _ (HeckeWeil.Money.payLeft _ _ _ q880 _ q945)
       have q947 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q943 _ q942) q946
       have q948 := HeckeWeil.Money.payLeaf 63489413401088187682078002820952869572229457917135999999999999999999999999999999999999999999999999484776930555604536781852871315239137472963055697919367010 1115037259926531157076785913632418075299020800000000000000000000000000000000000000000000000000049781262762069668390869654211334145912037173301870592000
         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
       have q949 := HeckeWeil.Money.payRight _ _ _ q744 _ (HeckeWeil.Money.payLeft _ _ _ q925 _ q948)
       have q950 := HeckeWeil.Money.payLeft _ _ _ q943 _ (HeckeWeil.Money.payLeft _ _ _ q880 _ q949)
       let q951 := q930 + q943
       have q952 := HeckeWeil.Money.payScale 8711228593176024664662389950253266213273600000000000000000000000000000000000000000000000000000388916115328669284303669173526048014937790416420864000 128 q951
         (q744 + (HeckeWeil.Money.scale 63490528438348114213235079606866501990304756937935999999999999999999999999999999999999999999999999534558193317674205172722525526573283385000228999789959010 (Real.log
         (HeckeWeil.Money.NormLemma.qp 1 0)) + q925) + q880 + q943) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q950
       have q953 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q947 (HeckeWeil.Money.payNeg _ _ _ _ q952)
       let q954 := HeckeWeil.Money.scale 63490528438348114213235079606866501990304756937935999999999999999999999999999999999999999999999999534558193317674205172722525526573283385000228999789959010 (Real.log
         (HeckeWeil.Money.NormLemma.qp 1 0)) + q796
       have q955 := HeckeWeil.Money.payScale 25600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001142921741281500 340282366920938463463374607431768211456 (q938 + q954 + q880 + q943) q951 q72 q953
       have q956 := HeckeWeil.Money.payLeaf 5120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000228584348256300 25600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001142921741281500 q48
       have q957 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 388993746313400231765070778880328691944974339678607680
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q956
       have q958 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q957
       have q959 := HeckeWeil.Money.payLeft _ _ _ q880 _ (HeckeWeil.Money.payLeft _ _ _ q954 _ q958)
       have q962 := HeckeWeil.Money.payRight _ _ _ q686 _ (@HeckeWeil.Money.payRight 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022858434825630 q690 _ q836 q70
         (@HeckeWeil.Money.payLeft 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022858434825630 q689 _ _ q70
         (@HeckeWeil.Money.payLeaf 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022858434825630 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022858434825630 q70)))
       let q963 := HeckeWeil.Money.scale 0 1 + q678
       let q964 := q671 + (q872 + q674)
       let q965 := q963 + q954 + q964
       have q966 := HeckeWeil.Money.payRight _ _ _ q965 _ (HeckeWeil.Money.payLeft _ _ _ q927 _ q962)
       have q968 := HeckeWeil.Money.payLeft _ _ _ q964 _ (@HeckeWeil.Money.payRight 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022858434825630 q954 _ q963 _
         (@HeckeWeil.Money.payLeft 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022858434825630 _ _ q796 _
         (@HeckeWeil.Money.payLeaf 63490528438348114213235079606866501990304756937935999999999999999999999999999999999999999999999999534558193317674205172722525526573283385000228999789959010 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022858434825630 _)))
       let q969 := q963 + (HeckeWeil.Money.scale 63490528438348114213235079606866501990304756938447999999999999999999999999999999999999999999999999534558193317674205172722525526573283385000251858224784640 (Real.log
         (HeckeWeil.Money.NormLemma.qp 1 0)) + q796) + q964
       have q970 := HeckeWeil.Money.payScale 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022858434825630 1 (q965 + q943) (q969 + q943) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
         (HeckeWeil.Money.payLeft _ _ _ q943 _ q968)
       have q971 := HeckeWeil.Money.payRight _ _ _ q686 _ (@HeckeWeil.Money.payLeft 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022858434825630 q836 _ q690 q91
         (@HeckeWeil.Money.payRight 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022858434825630 q828 q688 q687 q91
         (@HeckeWeil.Money.payLeaf 0 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022858434825630 q91)))
       have q972 := HeckeWeil.Money.payRight _ _ _ q969 _ (HeckeWeil.Money.payLeft _ _ _ q927 _ q971)
       have q974 := HeckeWeil.Money.payLeaf 8711237304404617840687054612643216466539762073599999999999999999999999999999999999999999999999999922368937638067807650933244113968712136783714850499256320 388993746313400231765070778880328691944974339678607680
         (Real.log 1)
       have q975 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 63490528438348114213235079606866501990304756938447999999999999999999999999999999999999999999999999534558193317674205172722525526573283385000251858224784640 (Real.log
         (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q679 _ q974)
       have q976 := HeckeWeil.Money.payLeft _ _ _ q964 _ (HeckeWeil.Money.payRight _ _ _ q963 _ q975)
       let q977 := q692 + q927
       have q978 := HeckeWeil.Money.payLeaf 63490528438348114213235079606866501990304756938447999999999999999999999999999999999999999999999999534558193317674205172722525526573283385000251858224784640 777987492626800463530141557760657383889948679357215360
         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
       have q979 := HeckeWeil.Money.payRight _ _ _ q963 _ (HeckeWeil.Money.payLeft _ _ _ q680 _ q978)
       have q980 := HeckeWeil.Money.payLeft _ _ _ q977 _ (HeckeWeil.Money.payLeft _ _ _ q964 _ q979)
       let q981 := q963 + (HeckeWeil.Money.scale 63490528438348114213235079606866501990304756938447999999999999999999999999999999999999999999999999535336180810301005636252667084333940768890200537582000000 (Real.log
         (HeckeWeil.Money.NormLemma.qp 1 0)) + q680) + q964
       have q982 := HeckeWeil.Money.payScale 388993746313400231765070778880328691944974339678607680 2
         (q963 + (HeckeWeil.Money.scale 63490528438348114213235079606866501990304756938447999999999999999999999999999999999999999999999999534558193317674205172722525526573283385000251858224784640 (Real.log
         (HeckeWeil.Money.NormLemma.qp 1 0)) + q680) + q964 + q977) (q981 + q977) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q980
       have q983 := HeckeWeil.Money.payLeaf 0 388993746313400231765070778880328691944974339678607680 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
       have q984 := HeckeWeil.Money.payRight _ _ _ q693 _ (HeckeWeil.Money.payLeft _ _ _ q694 _ q983)
       have q985 := HeckeWeil.Money.payRight _ _ _ q692 _ (HeckeWeil.Money.payLeft _ _ _ q698 _ q984)
       have q986 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q982 (HeckeWeil.Money.payRight _ _ _ q981 _ q985)
       have q990 := HeckeWeil.Money.payLeft _ _ _ q964 _
         (@HeckeWeil.Money.payRight 5611578439645983112630369952673452355331732069224000000000000000000000000000000000000000000000000000561044597992887022942396384197991943072403947520000000 q681 _ q963 _
         (@HeckeWeil.Money.payLeft 5611578439645983112630369952673452355331732069224000000000000000000000000000000000000000000000000000561044597992887022942396384197991943072403947520000000 _ _ q680 _
         (@HeckeWeil.Money.payLeaf 57878949998702131100604709654193049634973024869223999999999999999999999999999999999999999999999999534775136212308118613310270700135948825817796590062000000 5611578439645983112630369952673452355331732069224000000000000000000000000000000000000000000000000000561044597992887022942396384197991943072403947520000000 _)))
       let q991 := q963 + q681 + q964 + q700
       have q992 := HeckeWeil.Money.payScale 561157843964598311263036995267345235533173206922400000000000000000000000000000000000000000000000000056104459799288702294239638419799194307240394752000 10000 q991 (q981 + q700) (Real.log
         (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q700 _ q990)
       have q993 := HeckeWeil.Money.payLeft _ _ _ q964 _
         (@HeckeWeil.Money.payLeft 3889946174362595493675372451193237172715956670386076800000000000000000000000000000000000000000000000388916115328669284303669173526048014937790416420864000 q963 _ q681 _
         (@HeckeWeil.Money.payLeft 3889946174362595493675372451193237172715956670386076800000000000000000000000000000000000000000000000388916115328669284303669173526048014937790416420864000 _ _ q678 _
         (@HeckeWeil.Money.payLeaf 0 3889946174362595493675372451193237172715956670386076800000000000000000000000000000000000000000000000388916115328669284303669173526048014937790416420864000 _)))
       have q994 := HeckeWeil.Money.payScale 561157843964598311263036995267345235533173206922400000000000000000000000000000000000000000000000000056104459799288702294239638419799194307240394752000 6932 q991 (q682 + q964 + q700) 1
         (HeckeWeil.Money.payLeft _ _ _ q700 _ q993)
       have q1000 := fun (q640 : q81 = q103 → q94 = q102 → q99 = q101 → q97 = q100 → Real.log 1 = 0 → Real.log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log
         (HeckeWeil.Money.NormLemma.qp 3 0) → Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log
         (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1 → q95 = q98 → q92 = q96 → q91 = q93 → q89 = q90 → q86 = q87 → q84 = q85 → q64 = q83 → HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log
         (HeckeWeil.Money.NormLemma.qp 1 0)) → HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) ≤ HeckeWeil.Money.scale 19022 (Real.log
         (HeckeWeil.Money.NormLemma.qp 1 0)) → q75 ≤ q77 → q74 < q75 → q73 ≤ q48 → q64 < q70 → q70 ≤ q104 → 1 ≤ HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q641 : q64 < q70) (q642 : q73 ≤ q48) (q643 : q74 < q75)
         (q644 : q75 ≤ q77) (q645 : q78 ≤ q71) (q646 : q78 = q80) (q647 : q64 = q83) (q648 : q84 = q85) (q649 : q86 = q87) (q650 : q89 = q90) (q651 : q91 = q93) (q652 : q92 = q96) (q653 : q95 = q98) (q654 : Real.log (Real.exp
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q79) (q655 : HeckeWeil.Money.scale 4096 (Real.log
         (HeckeWeil.Money.NormLemma.qp 24 0)) ≤ HeckeWeil.Money.scale 19022 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q656 : Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log
         (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q657 : Real.log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
         (q658 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q659 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
         (q660 : Real.log 1 = 0) (q661 : Real.log (Real.exp
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
         (q662 : HeckeWeil.Money.scale 1
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
         (q663 : q97 = q100) (q664 : q99 = q101) (q665 : q94 = q102) (q666 : q81 = q103) (q667 : @LT.lt ℝ _ 0 1) => have q706 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ q701) q705
         (HeckeWeil.Money.flipEq _ _ q666) :); have q719 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q700 _ q710) q718 (HeckeWeil.Money.weakenEq _ _ q665) :); have q729 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q727
         (HeckeWeil.Money.payRight _ _ _ q726 _ q728) (HeckeWeil.Money.flipEq _ _ q664) :); have q730 := (HeckeWeil.Money.stepLL _ _ _ q706 (HeckeWeil.Money.stepLL _ _ _ q719 q729) :); have q738 := (HeckeWeil.Money.payLe _ _ _ _ _ _
         (HeckeWeil.Money.payRight _ _ _ q726 _ q732) q737 (HeckeWeil.Money.weakenEq _ _ q663) :); have q752 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q747 q751 (@HeckeWeil.Money.flipEq _ _ q662) :);
         have q756 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q742 _ q750) (HeckeWeil.Money.payRight _ _ _ q745 _ q755) (@HeckeWeil.Money.flipEq _ _ q661) :); have q757 := (HeckeWeil.Money.stepLL _ _ _ q738
         (HeckeWeil.Money.stepLL _ _ _ q752 q756) :); have q763 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q762 _ q760)
         (@HeckeWeil.Money.payZero 8711237304404617840687054612643216466539762073599999999999999999999999999999999999999999999999999921979943891754407419168173335088383444838740510820648640 _) (HeckeWeil.Money.weakenEq _ _ q660) :);
         have q784 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q762 _ q768) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q779 q783) (@HeckeWeil.Money.weakenEq _ _ q657) :);
         have q793 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q783 q792 (@HeckeWeil.Money.weakenEq _ _ q656) :); have q794 := (HeckeWeil.Money.stepLL _ _ _ q763 (HeckeWeil.Money.stepLL _ _ _ q784 q793) :);
         have q810 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q799 q809 (HeckeWeil.Money.weakenEq _ _ q653) :); have q823 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q815 q822 (HeckeWeil.Money.weakenEq _ _ q652) :);
         have q834 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q825 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q829 q833) (HeckeWeil.Money.weakenEq _ _ q651) :); have q847 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q842 q846
         (HeckeWeil.Money.weakenEq _ _ q650) :); have q848 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q810 q823) (HeckeWeil.Money.stepLL _ _ _ q834 q847) :); have q849 := (HeckeWeil.Money.stepLL _ _ _
         (HeckeWeil.Money.stepLL _ _ _ q730 q757) (HeckeWeil.Money.stepLL _ _ _ q794 q848) :); have q858 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q855 q857 (HeckeWeil.Money.weakenEq _ _ q649) :); have q866 := (HeckeWeil.Money.payLe _ _ _ _ _ _
         (HeckeWeil.Money.payLeft _ _ _ q853 _ q859) q865 (HeckeWeil.Money.weakenEq _ _ q648) :); have q875 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q871 (HeckeWeil.Money.payLeft _ _ _ q853 _ q874) (HeckeWeil.Money.flipEq _ _ q647) :);
         have q876 := (HeckeWeil.Money.stepLL _ _ _ q858 (HeckeWeil.Money.stepLL _ _ _ q866 q875) :); have q892 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q887 q891 (HeckeWeil.Money.flipEq _ _ q646) :);
         have q904 := (HeckeWeil.Money.stepLL _ _ _ q892 (HeckeWeil.Money.payLe _ _ _ _ _ _ q898 q903 q655) :); have q908 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q902 _ q906)
         (HeckeWeil.Money.payRight _ _ _ q902 _ q907) q654 :); have q916 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 388993746313400231765070778880328691944974339678607680 _ _ q902 q78
         (@HeckeWeil.Money.payRight 388993746313400231765070778880328691944974339678607680 _ _ q837 q78 (@HeckeWeil.Money.payLeft 388993746313400231765070778880328691944974339678607680 _ q893 q698 q78
         (HeckeWeil.Money.payRight _ _ _ q851 _ q889)))) q915 q645 :); have q917 := (HeckeWeil.Money.stepLL _ _ _ q904 (HeckeWeil.Money.stepLL _ _ _ q908 q916) :); have q923 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q920
         (HeckeWeil.Money.payRight _ _ _ q919 _ q922) q644 :); have q937 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q936
         (@HeckeWeil.Money.payRight 8711228593176024664662389950253266213273548799999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790898773757000000 q928 _ q930 q75
         (@HeckeWeil.Money.payLeft 8711228593176024664662389950253266213273548799999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790898773757000000 q921 q837 q927 q75 q918)) q643 :);
         have q960 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q955 (HeckeWeil.Money.payLeft _ _ _ q943 _ q959) q642 :); have q961 := (HeckeWeil.Money.stepLT _ _ _ q923 (HeckeWeil.Money.stepTL _ _ _ q937 q960) :);
         have q967 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022858434825630 _ _ q943 q64
         (@HeckeWeil.Money.payRight 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022858434825630 _ q880 _ q64 (HeckeWeil.Money.payRight _ _ _ q671 _ q873))) q966 q641 :); have q999 := (fun
         (q668 : q70 ≤ q104) => have q973 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q966 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q970 q972) q668 :);
         have q987 := (q640 q666 q665 q664 q663 q660 q657 q656 q653 q652 q651 q650 q649 q648 q647 q659 q655 q644 q643 q642 q641 q668 :); have q988 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _
         (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q523 2) q667 q987 :); have q989 := (HeckeWeil.Money.payLe _ _ _ _ _ _
         (HeckeWeil.Money.payLeft _ _ _ q977 _ q976) q986 q988 :); have q995 := (HeckeWeil.Money.stepLT _ _ _ q989 (HeckeWeil.Money.payLt _ _ _ _ _ _ q992 q994 q658) :); have q996 := (HeckeWeil.Money.stepTT _ _ _
         (HeckeWeil.Money.stepTL _ _ _ q967 q973) q995 :); have q997 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q876 q917) (HeckeWeil.Money.stepTT _ _ _ q961 q996) :); (HeckeWeil.Money.crash _
         (HeckeWeil.Money.stepLT _ _ _ q849 q997) :) :); (HeckeWeil.Money.refuteLe _ _ q999 :)
       let q1023 := HeckeWeil.Money.scale 96498731239542154130210847471555230408094214370304000 q71
       let q1024 := HeckeWeil.Money.scale 96498731239542154130210847471555230408094214370304000 (Real.log 1) + q1023
       let q1025 := HeckeWeil.Money.scale 676226216077695422320271866838783828220581676581478860 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1024
       let q1026 := HeckeWeil.Money.scale 24308601908062735745871529698800122338838813897369715 1 + HeckeWeil.Money.scale 340300800 q48 + q1025
       let q1027 := HeckeWeil.Money.scale 96498731239542154130210847471555230408094214370304000 q84
       let q1028 := HeckeWeil.Money.scale 5671680 q82
       let q1029 := q1027 + (HeckeWeil.Money.scale 96498731239542154130210847471555230408094214370304000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q1028)
       let q1030 := HeckeWeil.Money.scale 5671680 q81
       let q1031 := HeckeWeil.Money.scale 5671680 q64
       have q1032 := HeckeWeil.Money.payLeft _ _ _ (q1030 + q1031) _ (HeckeWeil.Money.payLeaf 5671680 5671680 q88)
       have q1033 := HeckeWeil.Money.payRight _ _ _ q1026 _ (HeckeWeil.Money.payRight _ _ _ q1029 _ q1032)
       let q1034 := HeckeWeil.Money.scale 5671680 q99
       let q1035 := HeckeWeil.Money.scale 5671680 q94 + q1034
       let q1036 := HeckeWeil.Money.scale 5671680 q97
       let q1037 := HeckeWeil.Money.scale 5671680 q95
       let q1038 := HeckeWeil.Money.scale 5671680 q92
       let q1039 := q1037 + q1038
       let q1040 := q1036 + q1039
       let q1041 := q1035 + q1040
       let q1042 := HeckeWeil.Money.scale 5671680 q70
       let q1043 := q1042 + HeckeWeil.Money.scale 96498634740907413222797624673930556477537736832000000 q75
       let q1044 := HeckeWeil.Money.scale 5671680 q91 + q1043
       let q1045 := HeckeWeil.Money.scale 96498634740907413222797624673930556477537736832000000 q77
       let q1046 := q1045 + (HeckeWeil.Money.scale 96498731239542154130210847471555230408094214370304000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 96498731239542154130210847471555230408094214370304000 (Real.log
         (HeckeWeil.Money.NormLemma.qp 3 0)))
       let q1047 := q1044 + q1046
       let q1048 := q1041 + q1047
       have q1049 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q1048 _ q1033)
       have q1050 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 11343360 q88) _ (@HeckeWeil.Money.payLeft 5671680 q1030 _ q1031 q81 (@HeckeWeil.Money.payLeaf 5671680 5671680 q81))
       have q1051 := HeckeWeil.Money.payRight _ _ _ q1026 _ (HeckeWeil.Money.payRight _ _ _ q1029 _ q1050)
       have q1053 := HeckeWeil.Money.payLeft _ _ _ q1047 _ (@HeckeWeil.Money.payLeft 5671680 _ q1035 q1040 q94 (@HeckeWeil.Money.payLeft 5671680 _ _ q1034 q94 (@HeckeWeil.Money.payLeaf 0 5671680 q94)))
       let q1054 := HeckeWeil.Money.scale 11343360 q81 + q1031
       let q1055 := HeckeWeil.Money.scale 11343360 q88 + q1054
       let q1056 := q1029 + q1055
       let q1057 := q1026 + q1056
       have q1058 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 24308601908062735745871529698800122338838813897369715 1) _ (HeckeWeil.Money.payLeaf 340300800 56716800 q48)
       have q1059 := HeckeWeil.Money.payLeft _ _ _ q1056 _ (HeckeWeil.Money.payLeft _ _ _ q1025 _ q1058)
       let q1060 := HeckeWeil.Money.scale 0 q94 + q1034
       let q1061 := q1060 + q1040 + q1047
       let q1062 := HeckeWeil.Money.scale 24308601908062735745871529698800122338838813897369715 1 + HeckeWeil.Money.scale 397017600 q48 + q1025 + q1056 + q1061
       have q1063 := HeckeWeil.Money.payScale 5671680 10 (q1057 + q1061) q1062 q48 (HeckeWeil.Money.payLeft _ _ _ q1061 _ q1059)
       have q1065 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 24308601908062735745871529698800122338838813897369715 1) _ (HeckeWeil.Money.payLeaf 56716800 340300800 q48)
       have q1066 := HeckeWeil.Money.payLeft _ _ _ q1056 _ (HeckeWeil.Money.payLeft _ _ _ q1025 _ q1065)
       let q1067 := HeckeWeil.Money.scale 56716800 q48
       let q1068 := HeckeWeil.Money.scale 24308601908062735745871529698800122338838813897369715 1 + q1067
       let q1069 := q1068 + q1025 + q1056
       have q1070 := HeckeWeil.Money.payScale 5671680 60 (q1069 + q1061) q1062 q48 (HeckeWeil.Money.payLeft _ _ _ q1061 _ q1066)
       have q1071 := HeckeWeil.Money.payLeft _ _ _ q1047 _ (@HeckeWeil.Money.payLeft 5671680 q1060 _ q1040 q99 (@HeckeWeil.Money.payRight 5671680 q1034 _ _ q99 (@HeckeWeil.Money.payLeaf 5671680 5671680 q99)))
       have q1073 := HeckeWeil.Money.payLeft _ _ _ q1039 _ (HeckeWeil.Money.payLeaf 0 5671680 q97)
       have q1074 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q94 + HeckeWeil.Money.scale 11343360 q99) _ q1073
       have q1075 := HeckeWeil.Money.payRight _ _ _ q1069 _ (HeckeWeil.Money.payLeft _ _ _ q1047 _ q1074)
       have q1076 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q94) _ (HeckeWeil.Money.payLeaf 5671680 5671680 q99)
       have q1077 := HeckeWeil.Money.payLeft _ _ _ (q734 + q1039) _ q1076
       have q1078 := HeckeWeil.Money.payRight _ _ _ q1069 _ (HeckeWeil.Money.payLeft _ _ _ q1047 _ q1077)
       have q1080 := HeckeWeil.Money.payLeaf 0 96498731239542154130210847471555230408094214370304000 (Real.log 1)
       have q1081 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 676226216077695422320271866838783828220581676581478860 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q1023 _ q1080)
       have q1082 := HeckeWeil.Money.payLeft _ _ _ q1056 _ (HeckeWeil.Money.payRight _ _ _ q1068 _ q1081)
       let q1083 := q1060 + (q734 + q1039)
       let q1084 := q1083 + q1047
       have q1088 := HeckeWeil.Money.payLeaf 0 96498731239542154130210847471555230408094214370304000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
       have q1089 := HeckeWeil.Money.payRight _ _ _ q1027 _ (HeckeWeil.Money.payLeft _ _ _ q1028 _ q1088)
       let q1090 := HeckeWeil.Money.scale 0 (Real.log 1) + q1023
       let q1091 := q1068 + (HeckeWeil.Money.scale 676226216077695422320271866838783828220581676581478860 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1090)
       have q1092 := HeckeWeil.Money.payRight _ _ _ q1091 _ (HeckeWeil.Money.payLeft _ _ _ q1055 _ q1089)
       have q1093 := HeckeWeil.Money.payLeaf 96498731239542154130210847471555230408094214370304000 96498731239542154130210847471555230408094214370304000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
       have q1094 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 96498731239542154130210847471555230408094214370304000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q1093
       have q1095 := HeckeWeil.Money.payRight _ _ _ q1044 _ (HeckeWeil.Money.payRight _ _ _ q1045 _ q1094)
       let q1096 := q1027 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q1028) + q1055
       let q1097 := q1091 + q1096
       have q1098 := HeckeWeil.Money.payRight _ _ _ q1097 _ (HeckeWeil.Money.payRight _ _ _ q1083 _ q1095)
       let q1099 := q1045 + (HeckeWeil.Money.scale 192997462479084308260421694943110460816188428740608000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 96498731239542154130210847471555230408094214370304000 (Real.log
         (HeckeWeil.Money.NormLemma.qp 3 0)))
       let q1100 := q1044 + q1099
       let q1101 := q1083 + q1100
       let q1102 := q1097 + q1101
       have q1103 := HeckeWeil.Money.payScale 96498731239542154130210847471555230408094214370304000 1 (q1097 + q1084) q1102 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) q1098
       have q1104 := HeckeWeil.Money.payLeaf 96498731239542154130210847471555230408094214370304000 96498731239542154130210847471555230408094214370304000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
       have q1105 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 192997462479084308260421694943110460816188428740608000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q1104
       have q1106 := HeckeWeil.Money.payRight _ _ _ q1044 _ (HeckeWeil.Money.payRight _ _ _ q1045 _ q1105)
       have q1107 := HeckeWeil.Money.payRight _ _ _ q1097 _ (HeckeWeil.Money.payRight _ _ _ q1083 _ q1106)
       have q1109 := HeckeWeil.Money.payLeaf 676226216077695422320271866838783828220581676581478860 192997462479084308260421694943110460816188428740608000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
       have q1110 := HeckeWeil.Money.payRight _ _ _ q1068 _ (HeckeWeil.Money.payLeft _ _ _ q1090 _ q1109)
       have q1111 := HeckeWeil.Money.payLeft _ _ _ q1101 _ (HeckeWeil.Money.payLeft _ _ _ q1096 _ q1110)
       have q1112 := HeckeWeil.Money.payScale 96498731239542154130210847471555230408094214370304000 2 q1102 (q1068 + (HeckeWeil.Money.scale 869223678556779730580693561781894289036770105322086860 (Real.log
         (HeckeWeil.Money.NormLemma.qp 1 0)) + q1090) + q1096 + q1101) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1111
       have q1113 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 869223678556779730580693561781894289036770105322086860 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q1023 _ q1080)
       have q1114 := HeckeWeil.Money.payLeft _ _ _ q1096 _ (HeckeWeil.Money.payRight _ _ _ q1068 _ q1113)
       have q1115 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1112 (HeckeWeil.Money.payLeft _ _ _ q1101 _ q1114)
       have q1117 := HeckeWeil.Money.payRight _ _ _ q1060 _ (@HeckeWeil.Money.payRight 5671680 _ q1039 q734 q95 (@HeckeWeil.Money.payLeft 5671680 q801 q1037 q1038 q95 (@HeckeWeil.Money.payLeaf 0 5671680 q95)))
       let q1118 := q1068 + (HeckeWeil.Money.scale 869223678556779730580693561781894289036770105322086860 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1024)
       let q1119 := q1118 + q1096
       have q1120 := HeckeWeil.Money.payRight _ _ _ q1119 _ (HeckeWeil.Money.payLeft _ _ _ q1100 _ q1117)
       have q1121 := HeckeWeil.Money.payLeft _ _ _ (q801 + q1038) _ (HeckeWeil.Money.payLeaf 0 5671680 q97)
       have q1122 := HeckeWeil.Money.payLeft _ _ _ q1100 _ (HeckeWeil.Money.payRight _ _ _ q1060 _ q1121)
       have q1123 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 5671680 5671680 q82)
       have q1124 := HeckeWeil.Money.payLeft _ _ _ q1055 _ (HeckeWeil.Money.payRight _ _ _ q1027 _ q1123)
       have q1125 := HeckeWeil.Money.payLeft _ _ _ (q1060 + (q1036 + (q801 + q1038)) + q1100) _ (HeckeWeil.Money.payRight _ _ _ q1118 _ q1124)
       have q1126 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1119 _ q1122) q1125
       have q1129 := HeckeWeil.Money.payRight _ _ _ q1060 _ (@HeckeWeil.Money.payRight 5671680 _ _ q1036 q92 (@HeckeWeil.Money.payRight 5671680 q816 q1038 q801 q92 (@HeckeWeil.Money.payLeaf 0 5671680 q92)))
       let q1130 := HeckeWeil.Money.scale 11343360 q82
       let q1131 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q1130
       let q1132 := q1027 + q1131
       let q1133 := q1132 + q1055
       let q1134 := q1118 + q1133
       have q1135 := HeckeWeil.Money.payRight _ _ _ q1134 _ (HeckeWeil.Money.payLeft _ _ _ q1100 _ q1129)
       have q1136 := HeckeWeil.Money.payLeft _ _ _ (q1036 + (q801 + q816)) _ (@HeckeWeil.Money.payLeft 5671680 _ _ q1034 q94 (@HeckeWeil.Money.payLeaf 0 5671680 q94))
       have q1137 := HeckeWeil.Money.payRight _ _ _ q1134 _ (HeckeWeil.Money.payLeft _ _ _ q1100 _ q1136)
       have q1138 := HeckeWeil.Money.payRight _ _ _ q1035 _ (@HeckeWeil.Money.payRight 5671680 _ _ q1036 q95 (@HeckeWeil.Money.payLeft 5671680 q801 q1037 q816 q95 (@HeckeWeil.Money.payLeaf 0 5671680 q95)))
       have q1139 := HeckeWeil.Money.payRight _ _ _ q1134 _ (HeckeWeil.Money.payLeft _ _ _ q1100 _ q1138)
       let q1141 := q1035 + (q1036 + (q1037 + q816))
       have q1142 := HeckeWeil.Money.payRight _ _ _ q1141 _ (@HeckeWeil.Money.payLeft 5671680 _ q1044 q1099 q91 (@HeckeWeil.Money.payLeft 5671680 q828 _ q1043 q91 (@HeckeWeil.Money.payLeaf 0 5671680 q91)))
       have q1143 := HeckeWeil.Money.payLeaf 869223678556779730580693561781894289036770105322086860 5671680 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
       have q1144 := HeckeWeil.Money.payRight _ _ _ q1068 _ (HeckeWeil.Money.payLeft _ _ _ q1024 _ q1143)
       let q1145 := q828 + q1043
       let q1146 := q1145 + q1099
       have q1147 := HeckeWeil.Money.payLeft _ _ _ (q1141 + q1146) _ (HeckeWeil.Money.payLeft _ _ _ q1133 _ q1144)
       have q1148 := HeckeWeil.Money.payRight _ _ _ q1035 _ (@HeckeWeil.Money.payRight 5671680 _ q1039 q1036 q92 (@HeckeWeil.Money.payRight 5671680 q816 q1038 q1037 q92 (@HeckeWeil.Money.payLeaf 0 5671680 q92)))
       let q1149 := q1068 + (HeckeWeil.Money.scale 869223678556779730580693561781894289036770105327758540 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1024)
       let q1150 := q1149 + q1133
       have q1151 := HeckeWeil.Money.payRight _ _ _ q1150 _ (HeckeWeil.Money.payLeft _ _ _ q1146 _ q1148)
       let q1153 := q1041 + q1146
       have q1154 := HeckeWeil.Money.payLeft _ _ _ q1153 _ (@HeckeWeil.Money.payRight 5671680 _ q1133 q1149 q88 (@HeckeWeil.Money.payRight 5671680 _ q1055 q1132 q88 (@HeckeWeil.Money.payLeft 5671680 _ _ q1054 q88
         (HeckeWeil.Money.payLeaf 5671680 5671680 q88))))
       let q1155 := HeckeWeil.Money.scale 5671680 q88
       let q1156 := q1155 + q1054
       let q1157 := q1149 + (q1132 + q1156) + q1153
       have q1158 := HeckeWeil.Money.payScale 567168 10 q1157 (q1150 + q1153) q88 q1154
       have q1159 := HeckeWeil.Money.payRight _ _ _ q1149 _ (@HeckeWeil.Money.payLeft 567168 q1132 _ q1156 q84 (@HeckeWeil.Money.payLeft 567168 q1027 _ q1131 q84
         (@HeckeWeil.Money.payLeaf 96498731239542154130210847471555230408094214370304000 567168 q84)))
       let q1160 := q1149 + (HeckeWeil.Money.scale 96498731239542154130210847471555230408094214370871168 q84 + q1131 + q1156)
       let q1161 := q1160 + q1153
       have q1162 := HeckeWeil.Money.payScale 567168 1 q1157 q1161 q84 (HeckeWeil.Money.payLeft _ _ _ q1153 _ q1159)
       have q1166 := HeckeWeil.Money.payRight _ _ _ q1041 _ (@HeckeWeil.Money.payRight 96498634740907413222797624673930556477537736832000000 _ q1099 q1145 q77
         (@HeckeWeil.Money.payLeft 96498634740907413222797624673930556477537736832000000 q851 q1045 _ q77 (@HeckeWeil.Money.payLeaf 0 96498634740907413222797624673930556477537736832000000 q77)))
       let q1167 := q1041 + (q1145 + (q851 + (HeckeWeil.Money.scale 192997462479084308260421694943110460816188428740608000 (Real.log
         (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 96498731239542154130210847471555230408094214370304000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
       let q1168 := q1160 + q1167
       have q1169 := HeckeWeil.Money.payScale 96498634740907413222797624673930556477537736832 1000000 q1168 q1161 q77 (HeckeWeil.Money.payRight _ _ _ q1160 _ q1166)
       have q1170 := HeckeWeil.Money.payRight _ _ _ q1149 _ (@HeckeWeil.Money.payLeft 96498731239542154130210847471555230408094214369736832 _ _ q1156 q84
         (@HeckeWeil.Money.payLeft 96498731239542154130210847471555230408094214369736832 _ _ q1131 q84
         (@HeckeWeil.Money.payLeaf 96498731239542154130210847471555230408094214370871168 96498731239542154130210847471555230408094214369736832 q84)))
       have q1171 := HeckeWeil.Money.payScale 96498634740907413222797624673930556477537736832 1000001 q1168 (q1149 + (HeckeWeil.Money.scale 192997462479084308260421694943110460816188428740608000 q84 + q1131 + q1156) + q1167) q84
         (HeckeWeil.Money.payLeft _ _ _ q1167 _ q1170)
       have q1173 := HeckeWeil.Money.payRight _ _ _ q1149 _ (@HeckeWeil.Money.payLeft 96498731239542154130210847471555230408094214370304000 q1132 _ q1156 q84
         (@HeckeWeil.Money.payLeft 96498731239542154130210847471555230408094214370304000 q1027 _ q1131 q84
         (@HeckeWeil.Money.payLeaf 96498731239542154130210847471555230408094214370304000 96498731239542154130210847471555230408094214370304000 q84)))
       have q1174 := HeckeWeil.Money.payRight _ _ _ q1149 _ (@HeckeWeil.Money.payLeft 96498731239542154130210847471555230408094214370304000 q1132 _ q1156 _
         (@HeckeWeil.Money.payRight 96498731239542154130210847471555230408094214370304000 q1131 _ q1027 _ (@HeckeWeil.Money.payLeft 96498731239542154130210847471555230408094214370304000 _ _ q1130 _ q1088)))
       have q1175 := HeckeWeil.Money.payLeaf 96498731239542154130210847471555230408094214370304000 96498731239542154130210847471555230408094214370304000 q71
       have q1176 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 96498731239542154130210847471555230408094214370304000 (Real.log 1)) _ q1175
       have q1177 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 869223678556779730580693561781894289036770105327758540 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q1176
       have q1178 := HeckeWeil.Money.payLeft _ _ _ (q1027 + (HeckeWeil.Money.scale 96498731239542154130210847471555230408094214370304000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q1130) + q1156) _
         (HeckeWeil.Money.payRight _ _ _ q1068 _ q1177)
       have q1179 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q1167 _ q1174) (HeckeWeil.Money.payLeft _ _ _ q1167 _ q1178)
       have q1181 := HeckeWeil.Money.payRight _ _ _ q1029 _ (@HeckeWeil.Money.payRight 5671680 _ q1054 q1155 q81 (@HeckeWeil.Money.payLeft 5671680 q1030 _ q1031 q81 (@HeckeWeil.Money.payLeaf 5671680 5671680 q81)))
       let q1182 := HeckeWeil.Money.scale 96498731239542154130210847471555230408094214370304000 (Real.log 1) + HeckeWeil.Money.scale 192997462479084308260421694943110460816188428740608000 q71
       let q1183 := HeckeWeil.Money.scale 869223678556779730580693561781894289036770105327758540 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1182
       let q1184 := q1068 + q1183
       have q1185 := HeckeWeil.Money.payLeft _ _ _ q1167 _ (HeckeWeil.Money.payRight _ _ _ q1184 _ q1181)
       have q1186 := HeckeWeil.Money.payRight _ _ _ q1184 _ (@HeckeWeil.Money.payLeft 5671680 q1029 _ q1156 q82 (@HeckeWeil.Money.payRight 5671680 _ _ q1027 q82 (@HeckeWeil.Money.payRight 5671680 q1028 q1130 _ q82
         (HeckeWeil.Money.payLeaf 5671680 5671680 q82))))
       have q1187 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1185 (HeckeWeil.Money.payLeft _ _ _ q1167 _ q1186)
       have q1188 := HeckeWeil.Money.payRight _ _ _ q1029 _ (@HeckeWeil.Money.payRight 5671680 _ _ q1155 q64 (@HeckeWeil.Money.payRight 5671680 q1031 _ q1030 q64 (@HeckeWeil.Money.payLeaf 5671680 5671680 q64)))
       have q1189 := HeckeWeil.Money.payLeft _ _ _ q1167 _ (HeckeWeil.Money.payRight _ _ _ q1184 _ q1188)
       let q1191 := q1029 + (q1155 + (q1030 + HeckeWeil.Money.scale 11343360 q64))
       have q1192 := HeckeWeil.Money.payLeft _ _ _ q1191 _ (@HeckeWeil.Money.payLeft 24308505409427994838458306901175448408282336359065715 _ q1068 q1183 _
         (@HeckeWeil.Money.payLeft 24308505409427994838458306901175448408282336359065715 _ _ q1067 _ (@HeckeWeil.Money.payLeaf 96498634740907413222797624673930556477538304000 24308505409427994838458306901175448408282336359065715 _)))
       let q1193 := HeckeWeil.Money.scale 96498634740907413222797624673930556477538304000 1 + q1067
       let q1194 := q1193 + q1183 + q1191 + q1167
       have q1195 := HeckeWeil.Money.payScale 3507214746707256505332319564446032088916799359265 6931 q1194 (q1184 + q1191 + q1167) 1 (HeckeWeil.Money.payLeft _ _ _ q1167 _ q1192)
       have q1196 := HeckeWeil.Money.payLeft _ _ _ q1191 _ (@HeckeWeil.Money.payRight 35072147467072565053323195644460320889167993592650000 q1183 _ q1193 _
         (@HeckeWeil.Money.payLeft 35072147467072565053323195644460320889167993592650000 _ _ q1182 _ (@HeckeWeil.Money.payLeaf 869223678556779730580693561781894289036770105327758540 35072147467072565053323195644460320889167993592650000 _)))
       let q1197 := q1193 + (HeckeWeil.Money.scale 904295826023852295634016757426354609925938098920408540 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1182) + q1191
       let q1198 := q1197 + q1167
       have q1199 := HeckeWeil.Money.payScale 3507214746707256505332319564446032088916799359265 10000 q1194 q1198 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q1167 _ q1196)
       have q1201 := HeckeWeil.Money.payRight _ _ _ q1197 _ (@HeckeWeil.Money.payRight 96498731239542154130210847471555230408094214370304000 _ _ q1041 _
         (@HeckeWeil.Money.payRight 96498731239542154130210847471555230408094214370304000 _ _ q1145 _ (@HeckeWeil.Money.payRight 96498731239542154130210847471555230408094214370304000 _ _ q851 _ q1094)))
       let q1202 := q851 + (HeckeWeil.Money.scale 96498731239542154130210847471555230408094214370304000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 96498731239542154130210847471555230408094214370304000 (Real.log
         (HeckeWeil.Money.NormLemma.qp 3 0)))
       let q1203 := q1041 + (q1145 + q1202)
       let q1204 := q1197 + q1203
       have q1205 := HeckeWeil.Money.payScale 23559260556528846223196007683485163673851126555250 4096 q1204 q1198 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) q1201
       have q1206 := HeckeWeil.Money.payLeaf 904295826023852295634016757426354609925938098920408540 448144254306291712857634458155254783403996129333965500 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
       have q1207 := HeckeWeil.Money.payRight _ _ _ q1193 _ (HeckeWeil.Money.payLeft _ _ _ q1182 _ q1206)
       have q1208 := HeckeWeil.Money.payLeft _ _ _ q1203 _ (HeckeWeil.Money.payLeft _ _ _ q1191 _ q1207)
       let q1209 := q1193 + (HeckeWeil.Money.scale 1352440080330144008491651215581609393329934228254374040 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1182) + q1191
       have q1210 := HeckeWeil.Money.payScale 23559260556528846223196007683485163673851126555250 19022 q1204 (q1209 + q1203) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1208
       have q1214 := HeckeWeil.Money.payLeft _ _ _ q1202 _ (@HeckeWeil.Money.payRight 96498634740907413222797624673930556477537736832000000 _ q1043 q828 q75
         (@HeckeWeil.Money.payRight 96498634740907413222797624673930556477537736832000000 _ _ q1042 q75 (@HeckeWeil.Money.payLeaf 0 96498634740907413222797624673930556477537736832000000 q75)))
       have q1215 := HeckeWeil.Money.payRight _ _ _ q1209 _ (HeckeWeil.Money.payRight _ _ _ q1041 _ q1214)
       have q1216 := HeckeWeil.Money.payLeaf 0 96498634740907413222797624673930556477537736832000000 q77
       have q1217 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 96498731239542154130210847471555230408094214370304000 (Real.log
         (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 96498731239542154130210847471555230408094214370304000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q1216
       have q1218 := HeckeWeil.Money.payRight _ _ _ (q828 + (q1042 + HeckeWeil.Money.scale 0 q75)) _ q1217
       have q1219 := HeckeWeil.Money.payRight _ _ _ q1209 _ (HeckeWeil.Money.payRight _ _ _ q1041 _ q1218)
       have q1221 := HeckeWeil.Money.payLeaf 773448271884699529154865467538026054464707807262374040 578991808445444479336785748043583338865226420992000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
       let q1222 := HeckeWeil.Money.scale 96498731239542154130210847471555230408094214370304000 (Real.log 1) + HeckeWeil.Money.scale 96498827738176895037624070269179904338650691908608000 q71
       have q1223 := HeckeWeil.Money.payRight _ _ _ q1193 _ (HeckeWeil.Money.payLeft _ _ _ q1222 _ q1221)
       let q1224 := q1041 + (q828 + (q1042 + HeckeWeil.Money.scale 0 q75) + q1046)
       have q1225 := HeckeWeil.Money.payLeft _ _ _ q1224 _ (HeckeWeil.Money.payLeft _ _ _ q1191 _ q1223)
       let q1226 := q1193 + (HeckeWeil.Money.scale 773448271884699529154865467538026054464707807262374040 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1222) + q1191
       have q1227 := HeckeWeil.Money.payScale 96498634740907413222797624673930556477537736832000000 6 (q1226 + q1224) (q1193 + (HeckeWeil.Money.scale 1352440080330144008491651215581609393329934228254374040 (Real.log
         (HeckeWeil.Money.NormLemma.qp 1 0)) + q1222) + q1191 + q1224) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1225
       have q1228 := HeckeWeil.Money.payLeaf 96498827738176895037624070269179904338650691908608000 96498634740907413222797624673930556477537736832000000 q71
       have q1229 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 96498731239542154130210847471555230408094214370304000 (Real.log 1)) _ q1228
       have q1230 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1352440080330144008491651215581609393329934228254374040 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q1229
       have q1231 := HeckeWeil.Money.payLeft _ _ _ q1191 _ (HeckeWeil.Money.payRight _ _ _ q1193 _ q1230)
       have q1232 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1227 (HeckeWeil.Money.payLeft _ _ _ q1224 _ q1231)
       have q1233 := HeckeWeil.Money.payLeft _ _ _ q1046 _ (@HeckeWeil.Money.payRight 96498634740907413222797624673930556477537736832000000 _ q1043 q828 q75
         (@HeckeWeil.Money.payRight 96498634740907413222797624673930556477537736832000000 _ _ q1042 q75 (@HeckeWeil.Money.payLeaf 0 96498634740907413222797624673930556477537736832000000 q75)))
       have q1234 := HeckeWeil.Money.payRight _ _ _ q1226 _ (HeckeWeil.Money.payRight _ _ _ q1041 _ q1233)
       let q1236 := HeckeWeil.Money.scale 0 1 + q1067
       have q1237 := HeckeWeil.Money.payLeaf 96498731239542154130210847471555230408094214370304000 96498634740907413222797624673930556477538304000 q71
       have q1238 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 96498731239542154130210847471555230408094214370304000 (Real.log 1)) _ q1237
       have q1239 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 773460623709946365303757985633984317575936932165286040 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q1238
       have q1240 := HeckeWeil.Money.payLeft _ _ _ q1191 _ (HeckeWeil.Money.payRight _ _ _ q1236 _ q1239)
       let q1241 := q1041 + (q1145 + q1046)
       have q1242 := HeckeWeil.Money.payLeaf 0 96498634740907413222797624673930556477538304000 1
       have q1243 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 773460623709946365303757985633984317575936932165286040 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1222) _ (HeckeWeil.Money.payLeft _ _ _ q1067 _ q1242)
       have q1244 := HeckeWeil.Money.payLeft _ _ _ q1241 _ (HeckeWeil.Money.payLeft _ _ _ q1191 _ q1243)
       have q1245 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q1241 _ q1240) q1244
       have q1246 := HeckeWeil.Money.payLeaf 773448271884699529154865467538026054464707807262374040 12351825246836148892518095958263111229124902912000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
       have q1247 := HeckeWeil.Money.payRight _ _ _ q1193 _ (HeckeWeil.Money.payLeft _ _ _ q1222 _ q1246)
       have q1248 := HeckeWeil.Money.payLeft _ _ _ q1241 _ (HeckeWeil.Money.payLeft _ _ _ q1191 _ q1247)
       let q1249 := q1226 + q1241
       have q1250 := HeckeWeil.Money.payScale 96498634740907413222797624673930556477538304000 128 q1249 (q1193 + (HeckeWeil.Money.scale 773460623709946365303757985633984317575936932165286040 (Real.log
         (HeckeWeil.Money.NormLemma.qp 1 0)) + q1222) + q1191 + q1241) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1248
       have q1251 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1245 (HeckeWeil.Money.payNeg _ _ _ _ q1250)
       let q1252 := HeckeWeil.Money.scale 773460623709946365303757985633984317575936932165286040 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1024
       have q1253 := HeckeWeil.Money.payScale 283584000 340282366920938463463374607431768211456 (q1236 + q1252 + q1191 + q1241) q1249 q72 q1251
       have q1254 := HeckeWeil.Money.payLeft _ _ _ q1191 _ (@HeckeWeil.Money.payLeft 283584000 q1236 _ q1252 q48 (@HeckeWeil.Money.payRight 283584000 q1067 _ _ q48 (@HeckeWeil.Money.payLeaf 56716800 283584000 q48)))
       have q1257 := HeckeWeil.Money.payLeft _ _ _ q1046 _ (@HeckeWeil.Money.payRight 5671680 q1043 _ q828 q70 (@HeckeWeil.Money.payLeft 5671680 q1042 _ _ q70 (@HeckeWeil.Money.payLeaf 5671680 5671680 q70)))
       let q1258 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 340300800 q48
       let q1259 := q1029 + (q1155 + (q1030 + q1031))
       let q1260 := q1258 + q1252 + q1259
       have q1261 := HeckeWeil.Money.payRight _ _ _ q1260 _ (HeckeWeil.Money.payRight _ _ _ q1041 _ q1257)
       have q1263 := HeckeWeil.Money.payLeft _ _ _ q1259 _ (@HeckeWeil.Money.payRight 5671680 q1252 _ q1258 _ (@HeckeWeil.Money.payLeft 5671680 _ _ q1024 _
         (@HeckeWeil.Money.payLeaf 773460623709946365303757985633984317575936932165286040 5671680 _)))
       let q1264 := q1258 + (HeckeWeil.Money.scale 773460623709946365303757985633984317575936932170957720 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1024) + q1259
       have q1265 := HeckeWeil.Money.payScale 5671680 1 (q1260 + q1241) (q1264 + q1241) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q1241 _ q1263)
       have q1266 := HeckeWeil.Money.payLeft _ _ _ q1046 _ (@HeckeWeil.Money.payLeft 5671680 q828 _ q1043 q91 (@HeckeWeil.Money.payLeaf 0 5671680 q91))
       have q1267 := HeckeWeil.Money.payRight _ _ _ q1264 _ (HeckeWeil.Money.payRight _ _ _ q1041 _ q1266)
       have q1269 := HeckeWeil.Money.payLeft _ _ _ q1259 _ (@HeckeWeil.Money.payRight 97234407632250942983486118795200489355355255589478860 q1025 _ q1258 _
         (@HeckeWeil.Money.payLeft 97234407632250942983486118795200489355355255589478860 _ _ q1024 _ (@HeckeWeil.Money.payLeaf 676226216077695422320271866838783828220581676581478860 97234407632250942983486118795200489355355255589478860 _)))
       have q1270 := HeckeWeil.Money.payScale 24308601908062735745871529698800122338838813897369715 4 (q1258 + q1025 + q1259 + q1048) (q1264 + q1048) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
         (HeckeWeil.Money.payLeft _ _ _ q1048 _ q1269)
       have q1271 := HeckeWeil.Money.payLeft _ _ _ q1259 _ (@HeckeWeil.Money.payLeft 24308601908062735745871529698800122338838813897369715 q1258 _ q1025 _
         (@HeckeWeil.Money.payLeft 24308601908062735745871529698800122338838813897369715 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 24308601908062735745871529698800122338838813897369715 _)))
       have q1277 := fun (q1001 : q81 = q103) (q1002 : q94 = q102) (q1003 : q99 = q101) (q1004 : q97 = q100) (q1005 : Real.log 1 = 0) (q1006 : Real.log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log
         (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) (q1007 : Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1)
         (q1008 : q95 = q98) (q1009 : q92 = q96) (q1010 : q91 = q93) (q1011 : q89 = q90) (q1012 : q86 = q87) (q1013 : q84 = q85) (q1014 : q64 = q83) (q1015 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log
         (HeckeWeil.Money.NormLemma.qp 1 0))) (q1016 : HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) ≤ HeckeWeil.Money.scale 19022 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q1017 : q75 ≤ q77)
         (q1018 : q74 < q75) (q1019 : q73 ≤ q48) (q1020 : q64 < q70) (q1021 : q70 ≤ q104) => have q1052 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1049 (HeckeWeil.Money.payLeft _ _ _ q1048 _ q1051) (HeckeWeil.Money.flipEq _ _ q1001) :);
         have q1064 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1057 _ q1053) q1063 (HeckeWeil.Money.weakenEq _ _ q1002) :); have q1072 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1070
         (HeckeWeil.Money.payRight _ _ _ q1069 _ q1071) (HeckeWeil.Money.flipEq _ _ q1003) :); have q1079 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1075 (HeckeWeil.Money.payNeg _ _ _ _ q1078) (HeckeWeil.Money.weakenEq _ _ q1004) :);
         have q1085 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q1084 _ q1082) (@HeckeWeil.Money.payZero 96498731239542154130210847471555230408094214370304000 _) (HeckeWeil.Money.weakenEq _ _ q1005) :);
         have q1086 := (HeckeWeil.Money.stepLL _ _ _ q1072 (HeckeWeil.Money.stepLL _ _ _ q1079 q1085) :); have q1087 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q1052 q1064) q1086 :);
         have q1108 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q1084 _ q1092) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1103 q1107) (@HeckeWeil.Money.weakenEq _ _ q1006) :);
         have q1116 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1107 q1115 (@HeckeWeil.Money.weakenEq _ _ q1007) :); have q1127 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1120 q1126 (HeckeWeil.Money.weakenEq _ _ q1008) :);
         have q1128 := (HeckeWeil.Money.stepLL _ _ _ q1108 (HeckeWeil.Money.stepLL _ _ _ q1116 q1127) :); have q1140 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1135 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1137 q1139)
         (HeckeWeil.Money.weakenEq _ _ q1009) :); have q1152 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1134 _ q1142) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1147 q1151) (HeckeWeil.Money.weakenEq _ _ q1010) :);
         have q1163 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1158 q1162 (HeckeWeil.Money.weakenEq _ _ q1011) :); have q1164 := (HeckeWeil.Money.stepLL _ _ _ q1140 (HeckeWeil.Money.stepLL _ _ _ q1152 q1163) :);
         have q1165 := (HeckeWeil.Money.stepLL _ _ _ q1087 (HeckeWeil.Money.stepLL _ _ _ q1128 q1164) :); have q1172 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1169 q1171 (HeckeWeil.Money.weakenEq _ _ q1012) :);
         have q1180 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q1167 _ q1173) q1179 (HeckeWeil.Money.weakenEq _ _ q1013) :); have q1190 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1187 q1189
         (HeckeWeil.Money.flipEq _ _ q1014) :); have q1200 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1195 q1199 q1015 :); have q1211 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1205 q1210 q1016 :); have q1212 := (HeckeWeil.Money.stepLT _ _ _ q1190
         (HeckeWeil.Money.stepTL _ _ _ q1200 q1211) :); have q1213 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q1172 q1180) q1212 :); have q1220 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1215 q1219 q1017 :);
         have q1235 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1232 q1234 q1018 :); have q1255 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1253 (HeckeWeil.Money.payLeft _ _ _ q1241 _ q1254) q1019 :); have q1256 := (HeckeWeil.Money.stepLT _ _ _ q1220
         (HeckeWeil.Money.stepTL _ _ _ q1235 q1255) :); have q1262 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 5671680 _ _ q1241 q64 (@HeckeWeil.Money.payRight 5671680 _ q1191 _ q64 q1188)) q1261 q1020 :);
         have q1268 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1261 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1265 q1267) q1021 :); have q1276 := (fun (q1022 : HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) =>
         have q1272 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1270 (HeckeWeil.Money.payLeft _ _ _ q1048 _ q1271) q1022 :); have q1273 := (HeckeWeil.Money.stepTT _ _ _ q1262 (HeckeWeil.Money.stepLT _ _ _ q1268 q1272) :);
         have q1274 := (HeckeWeil.Money.stepTT _ _ _ q1213 (HeckeWeil.Money.stepTT _ _ _ q1256 q1273) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q1165 q1274) :) :); (HeckeWeil.Money.refuteLt _ _ q1276 :)
       have q1278 := HeckeWeil.Money.protectCut _ q1000 (HeckeWeil.Money.protectCut _ q1277)
       let q1282 := HeckeWeil.Money.scale 0 q69
       have q1283 := HeckeWeil.Money.payLeft _ _ _ (q106 + q1282) _ (HeckeWeil.Money.payLeaf 2 2 q63)
       let q1284 := HeckeWeil.Money.scale 4 q63
       have q1285 := HeckeWeil.Money.payRight _ _ _ q1284 _ (@HeckeWeil.Money.payLeft 2 q106 _ q1282 q68 (@HeckeWeil.Money.payLeaf 2 2 q68))
       have q1291 := fun (q1279 : q69 = q69) (q1280 : q106 < q69) => have q1286 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 2 _ _ q107 q69 (@HeckeWeil.Money.payRight 2 _ _ q106 q69 (@HeckeWeil.Money.payLeaf 0 2 q69)))
         (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1283 q1285) (HeckeWeil.Money.weakenEq _ _ q1279) :); have q1287 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 2 _ _ q68 q1285) (@HeckeWeil.Money.payRight 1 _ _ q1284 q69
         (@HeckeWeil.Money.payRight 1 q1282 _ q106 q69 (@HeckeWeil.Money.payLeaf 0 1 q69))) q1280 :); have q1290 := (fun (q1281 : q107 ≤ q69) => have q1288 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 2 _ _ q63
         (@HeckeWeil.Money.payLeft 2 q107 q1284 _ q63 (HeckeWeil.Money.payLeaf 2 2 q63))) (@HeckeWeil.Money.payRight 1 _ _ q107 q69 (@HeckeWeil.Money.payRight 1 _ _ q106 q69 (@HeckeWeil.Money.payLeaf 1 1 q69))) q1281 :);
         have q1289 := (HeckeWeil.Money.stepLT _ _ _ q1286 (HeckeWeil.Money.stepTL _ _ _ q1287 q1288) :); (HeckeWeil.Money.crash _ q1289 :) :); (HeckeWeil.Money.refuteLe _ _ q1290 :)
       let q1296 := HeckeWeil.Money.scale 17724 q70
       let q1297 := HeckeWeil.Money.scale 17724 q64 + q1296
       let q1298 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1297
       have q1299 := HeckeWeil.Money.payScale 1 6931 q1298 (HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1297) 1 (@HeckeWeil.Money.payLeft 6931 _ _ _ _
         (@HeckeWeil.Money.payLeft 6931 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 6931 _)))
       have q1300 := HeckeWeil.Money.payScale 1 10000 q1298 (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 37724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1297) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
         (@HeckeWeil.Money.payLeft 10000 _ _ q1297 _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 27724 10000 _)))
       have q1302 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 37724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (@HeckeWeil.Money.payLeft 17724 q470 _ q1296 q64
         (@HeckeWeil.Money.payLeaf 0 17724 q64))
       have q1303 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 37724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (@HeckeWeil.Money.payRight 17724 q1296 _ q470 q70
         (@HeckeWeil.Money.payLeaf 17724 17724 q70))
       let q1305 := q470 + q1296
       have q1306 := HeckeWeil.Money.payScale 17724 1 (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 37724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1305) (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 55448 (Real.log
         (HeckeWeil.Money.NormLemma.qp 1 0)) + q1305) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (@HeckeWeil.Money.payLeft 17724 _ _ _ _ (@HeckeWeil.Money.payRight 17724 _ _ _ _ (@HeckeWeil.Money.payLeaf 37724 17724 _)))
       have q1307 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1306 (@HeckeWeil.Money.payRight 17724 q1305 q1297 _ q64 (@HeckeWeil.Money.payLeft 17724 q470 _ q1296 q64 (@HeckeWeil.Money.payLeaf 0 17724 q64)))
       have q1309 := HeckeWeil.Money.payScale 6931 4 q1298 (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 55448 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1297) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
         (@HeckeWeil.Money.payLeft 27724 _ _ q1297 _ (@HeckeWeil.Money.payRight 27724 _ _ _ _ (@HeckeWeil.Money.payLeaf 27724 27724 _)))
       have q1313 := fun (q1292 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q1293 : q64 < q70) (q1294 : q70 < q109) =>
         have q1301 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1299 q1300 q1292 :); have q1304 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1302 q1303 q1293 :); have q1308 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1303 q1307 q1294 :); have q1312 := (fun
         (q1295 : HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q1310 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1309 (@HeckeWeil.Money.payLeft 6931 _ _ q1297 _ (@HeckeWeil.Money.payLeft 6931 _ _ _ _
         (@HeckeWeil.Money.payLeaf 0 6931 _))) q1295 :); have q1311 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTT _ _ _ q1301 q1304) (HeckeWeil.Money.stepTT _ _ _ q1308 q1310) :); (HeckeWeil.Money.crash _ q1311 :) :);
         (HeckeWeil.Money.refuteLt _ _ q1312 :)
       let q1336 := HeckeWeil.Money.scale 63885312 q71
       let q1337 := HeckeWeil.Money.scale 127770624 (Real.log 1) + q1336
       let q1338 := HeckeWeil.Money.scale 921600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000424441161 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1337
       let q1339 := HeckeWeil.Money.scale 638853120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + HeckeWeil.Money.scale 63885312
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q1338
       let q1340 := q186 + q182
       have q1341 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 63885312 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 709836800 709836800 q114)
       let q1342 := HeckeWeil.Money.scale 70983680 q84
       have q1343 := HeckeWeil.Money.payLeft _ _ _ q1340 _ (HeckeWeil.Money.payRight _ _ _ q1342 _ q1341)
       let q1344 := HeckeWeil.Money.scale 709836800 q88
       let q1345 := q1344 + HeckeWeil.Money.scale 709836800 q81
       let q1346 := HeckeWeil.Money.scale 921599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998876996937 q70
       let q1347 := HeckeWeil.Money.scale 709836800 q112 + q1346
       let q1348 := HeckeWeil.Money.scale 921599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998876996937 q64 + q1347
       let q1349 := q1345 + q1348
       let q1350 := HeckeWeil.Money.scale 63885312 q78 + HeckeWeil.Money.scale 63885312 q79
       let q1351 := HeckeWeil.Money.scale 63885312 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q1350
       let q1352 := q1351 + (HeckeWeil.Money.scale 63885312 (Real.log (Real.exp
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 63885312 (Real.log
         (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 63885312 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
       let q1353 := q1349 + q1352
       have q1354 := HeckeWeil.Money.payLeft _ _ _ q1353 _ (HeckeWeil.Money.payRight _ _ _ q1339 _ q1343)
       have q1355 := HeckeWeil.Money.payLeft _ _ _ q182 _ (HeckeWeil.Money.payLeaf 709836800 709836800 q118)
       have q1356 := HeckeWeil.Money.payRight _ _ _ (q1342 + (HeckeWeil.Money.scale 63885312 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q211)) _ q1355
       have q1357 := HeckeWeil.Money.payLeft _ _ _ q1353 _ (HeckeWeil.Money.payRight _ _ _ q1339 _ q1356)
       have q1359 := HeckeWeil.Money.payLeft _ _ _ q1352 _ (@HeckeWeil.Money.payLeft 709836800 _ q1345 q1348 q81 (@HeckeWeil.Money.payRight 709836800 _ _ q1344 q81 (@HeckeWeil.Money.payLeaf 0 709836800 q81)))
       let q1360 := q216 + q182
       let q1361 := q1342 + (HeckeWeil.Money.scale 63885312 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q211) + q1360
       let q1362 := q1339 + q1361
       let q1363 := HeckeWeil.Money.scale 0 q81
       have q1364 := HeckeWeil.Money.payLeft _ _ _ q1363 _ (HeckeWeil.Money.payLeaf 0 709836800 q88)
       have q1365 := HeckeWeil.Money.payLeft _ _ _ q1352 _ (HeckeWeil.Money.payLeft _ _ _ q1348 _ q1364)
       have q1366 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1362 _ q1365)
       have q1368 := HeckeWeil.Money.payLeaf 0 638853120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
       have q1369 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 63885312 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1368
       have q1370 := HeckeWeil.Money.payLeft _ _ _ q1361 _ (HeckeWeil.Money.payLeft _ _ _ q1338 _ q1369)
       let q1371 := HeckeWeil.Money.scale 0 q88 + q1363 + q1348
       let q1372 := q1371 + q1352
       let q1373 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 63885312 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q1338
       let q1374 := q1373 + q1361
       let q1375 := q1374 + q1372
       have q1376 := HeckeWeil.Money.payScale 63885312 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q1375 (q1362 + q1372) 1 (HeckeWeil.Money.payLeft _ _ _ q1372 _ q1370)
       have q1377 := HeckeWeil.Money.payLeaf 63885312 63885312 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
       have q1378 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q1377
       have q1379 := HeckeWeil.Money.payLeft _ _ _ q1361 _ (HeckeWeil.Money.payLeft _ _ _ q1338 _ q1378)
       have q1380 := HeckeWeil.Money.payScale 63885312 1 q1375 (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 127770624
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q1338 + q1361 + q1372)
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ q1372 _ q1379)
       have q1382 := HeckeWeil.Money.payLeaf 63885312 63885312 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
       have q1383 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 63885312 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 63885312 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q1382
       have q1384 := HeckeWeil.Money.payRight _ _ _ q1371 _ (HeckeWeil.Money.payRight _ _ _ q1351 _ q1383)
       have q1386 := HeckeWeil.Money.payLeaf 127770624 127770624 (Real.log 1)
       have q1387 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 921600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000424441161 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
         (HeckeWeil.Money.payLeft _ _ _ q1336 _ q1386)
       have q1388 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 63885312
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1387
       have q1389 := HeckeWeil.Money.payLeft _ _ _ (q1371 + (q1351 + (HeckeWeil.Money.scale 127770624 (Real.log (Real.exp
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 63885312 (Real.log
         (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 63885312 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) _ (HeckeWeil.Money.payLeft _ _ _ q1361 _ q1388)
       have q1393 := HeckeWeil.Money.payLeaf 0 63885312 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
       have q1394 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q1393
       have q1395 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 127770624 (Real.log (Real.exp
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q1394
       have q1396 := HeckeWeil.Money.payRight _ _ _ q1371 _ (HeckeWeil.Money.payRight _ _ _ q1351 _ q1395)
       let q1397 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 63885312
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 921600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000424441161
         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 255541248 (Real.log 1) + q1336))
       let q1398 := q1397 + q1361
       let q1399 := q1371 + (q1351 + (HeckeWeil.Money.scale 127770624 (Real.log (Real.exp
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
         (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
       have q1400 := HeckeWeil.Money.payScale 63885312 1 (q1398 + q1399) (q1398 + (q1371 + (q1351 + (HeckeWeil.Money.scale 127770624 (Real.log (Real.exp
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 63885312 (Real.log
         (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q1398 _ q1396)
       have q1401 := HeckeWeil.Money.payLeaf 0 63885312 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
       have q1402 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 63885312 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q1401
       have q1403 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 127770624 (Real.log (Real.exp
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q1402
       have q1404 := HeckeWeil.Money.payRight _ _ _ q1371 _ (HeckeWeil.Money.payRight _ _ _ q1351 _ q1403)
       have q1405 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1400 (HeckeWeil.Money.payRight _ _ _ q1398 _ q1404)
       have q1406 := HeckeWeil.Money.payLeaf 63885312 63885312 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
       have q1407 := HeckeWeil.Money.payRight _ _ _ q1342 _ (HeckeWeil.Money.payLeft _ _ _ q211 _ q1406)
       have q1408 := HeckeWeil.Money.payRight _ _ _ q1397 _ (HeckeWeil.Money.payLeft _ _ _ q1360 _ q1407)
       let q1410 := q1342 + (HeckeWeil.Money.scale 127770624 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q211)
       let q1411 := q1410 + q1360
       have q1412 := HeckeWeil.Money.payLeaf 921600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000296670537 127770624 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
       let q1413 := HeckeWeil.Money.scale 191655936 (Real.log 1) + q1336
       have q1414 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 63885312
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q1413 _ q1412)
       have q1415 := HeckeWeil.Money.payLeft _ _ _ q1399 _ (HeckeWeil.Money.payLeft _ _ _ q1411 _ q1414)
       let q1416 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 63885312
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 921600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000296670537
         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1413)
       let q1417 := q1416 + q1411
       have q1418 := HeckeWeil.Money.payScale 63885312 2 (q1417 + q1399) (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 63885312
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 921600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000424441161
         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1413) + q1411 + q1399) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1415
       have q1419 := HeckeWeil.Money.payLeaf 191655936 63885312 (Real.log 1)
       have q1420 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 921600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000424441161 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
         (HeckeWeil.Money.payLeft _ _ _ q1336 _ q1419)
       have q1421 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 63885312
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1420
       have q1422 := HeckeWeil.Money.payLeft _ _ _ q1399 _ (HeckeWeil.Money.payLeft _ _ _ q1411 _ q1421)
       have q1423 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q1401
       have q1424 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 127770624 (Real.log (Real.exp
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q1423
       have q1425 := HeckeWeil.Money.payRight _ _ _ q1371 _ (HeckeWeil.Money.payRight _ _ _ q1351 _ q1424)
       let q1427 := q1351 + (HeckeWeil.Money.scale 127770624 (Real.log (Real.exp
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
         (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 63885312 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
       let q1428 := q1371 + q1427
       have q1429 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q82 + HeckeWeil.Money.scale 709836800 q117) _ (HeckeWeil.Money.payLeaf 709836800 709836800 q118)
       have q1430 := HeckeWeil.Money.payRight _ _ _ q1416 _ (HeckeWeil.Money.payRight _ _ _ q1410 _ q1429)
       have q1431 := HeckeWeil.Money.payRight _ _ _ q1410 _ (@HeckeWeil.Money.payRight 709836800 _ q182 q216 q82 (@HeckeWeil.Money.payLeft 709836800 _ q181 _ q82 (@HeckeWeil.Money.payLeaf 0 709836800 q82)))
       have q1432 := HeckeWeil.Money.payLeft _ _ _ q1428 _ (HeckeWeil.Money.payRight _ _ _ q1416 _ q1431)
       have q1433 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q1428 _ q1430) q1432
       have q1434 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q82) _ (HeckeWeil.Money.payLeaf 709836800 709836800 q117)
       have q1435 := HeckeWeil.Money.payRight _ _ _ q1410 _ (HeckeWeil.Money.payRight _ _ _ q186 _ q1434)
       have q1436 := HeckeWeil.Money.payLeft _ _ _ q1428 _ (HeckeWeil.Money.payRight _ _ _ q1416 _ q1435)
       let q1439 := q186 + (HeckeWeil.Money.scale 0 q82 + q332)
       have q1440 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 127770624 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 709836800 709836800 q114)
       have q1441 := HeckeWeil.Money.payLeft _ _ _ q1439 _ (HeckeWeil.Money.payRight _ _ _ q1342 _ q1440)
       have q1442 := HeckeWeil.Money.payLeft _ _ _ q1428 _ (HeckeWeil.Money.payRight _ _ _ q1416 _ q1441)
       let q1443 := HeckeWeil.Money.scale 127770624 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q337
       let q1444 := q1416 + (q1342 + q1443 + q1439) + q1428
       have q1445 := HeckeWeil.Money.payScale 7098368 100 q1444 (q1416 + (q1410 + q1439) + q1428) q114 q1442
       have q1446 := HeckeWeil.Money.payRight _ _ _ q1416 _ (@HeckeWeil.Money.payLeft 7098368 _ _ q1439 q84 (@HeckeWeil.Money.payLeft 7098368 q1342 _ q1443 q84 (@HeckeWeil.Money.payLeaf 70983680 7098368 q84)))
       let q1447 := q1416 + (HeckeWeil.Money.scale 78082048 q84 + q1443 + q1439) + q1428
       have q1448 := HeckeWeil.Money.payScale 7098368 1 q1444 q1447 q84 (HeckeWeil.Money.payLeft _ _ _ q1428 _ q1446)
       have q1450 := HeckeWeil.Money.payRight _ _ _ q1416 _ (@HeckeWeil.Money.payLeft 70983680 _ _ q1439 q84 (@HeckeWeil.Money.payLeft 70983680 q352 _ q1443 q84 (@HeckeWeil.Money.payLeaf 7098368 70983680 q84)))
       let q1451 := q352 + q1443 + q1439
       let q1452 := q1416 + q1451
       let q1453 := q1452 + q1428
       have q1454 := HeckeWeil.Money.payScale 70983680 1 q1453 q1447 q84 (HeckeWeil.Money.payLeft _ _ _ q1428 _ q1450)
       let q1456 := HeckeWeil.Money.scale 191655936 (Real.log 1) + q363
       let q1457 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 63885312
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 921600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000296670537
         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1456)
       have q1458 := HeckeWeil.Money.payRight _ _ _ q1457 _ (@HeckeWeil.Money.payLeft 63885312 _ _ q1439 _ (@HeckeWeil.Money.payRight 63885312 _ q1443 q352 _ (@HeckeWeil.Money.payLeft 63885312 _ _ q337 _ q1406)))
       let q1459 := q1344 + q1363 + q1348 + q1427
       have q1460 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 191655936 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 0 63885312 q71)
       have q1461 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 921600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000296670537 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q1460
       have q1462 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 63885312
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1461
       have q1463 := HeckeWeil.Money.payLeft _ _ _ q1459 _ (HeckeWeil.Money.payLeft _ _ _ q1451 _ q1462)
       have q1464 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q1459 _ q1458) q1463
       have q1465 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 63885312 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q337) _ (HeckeWeil.Money.payLeaf 7098368 63885312 q84)
       have q1466 := HeckeWeil.Money.payRight _ _ _ q1457 _ (HeckeWeil.Money.payLeft _ _ _ q1439 _ q1465)
       have q1470 := HeckeWeil.Money.payRight _ _ _ (q1344 + q1363) _ (@HeckeWeil.Money.payLeft 709836800 _ _ q1347 q64
         (@HeckeWeil.Money.payLeaf 921599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998167160137 709836800 q64))
       let q1471 := q1342 + (HeckeWeil.Money.scale 63885312 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q337)
       let q1472 := q1457 + (q1471 + q1439)
       have q1473 := HeckeWeil.Money.payRight _ _ _ q1472 _ (HeckeWeil.Money.payLeft _ _ _ q1427 _ q1470)
       let q1474 := HeckeWeil.Money.scale 921599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998167160137 q64
       have q1475 := HeckeWeil.Money.payLeft _ _ _ (q1474 + q1347) _ (@HeckeWeil.Money.payRight 709836800 q1363 _ q1344 q81 (@HeckeWeil.Money.payLeaf 0 709836800 q81))
       have q1476 := HeckeWeil.Money.payRight _ _ _ q1472 _ (HeckeWeil.Money.payLeft _ _ _ q1427 _ q1475)
       have q1477 := HeckeWeil.Money.payRight _ _ _ q1471 _ (@HeckeWeil.Money.payRight 709836800 _ q333 q186 q82 (@HeckeWeil.Money.payLeft 709836800 _ q181 q332 q82 (@HeckeWeil.Money.payLeaf 0 709836800 q82)))
       have q1478 := HeckeWeil.Money.payLeft _ _ _ (q1345 + (q1474 + q1347) + q1427) _ (HeckeWeil.Money.payRight _ _ _ q1457 _ q1477)
       have q1480 := HeckeWeil.Money.payRight _ _ _ q1345 _ (@HeckeWeil.Money.payRight 709836800 _ q1347 q1474 q112 (@HeckeWeil.Money.payLeft 709836800 _ _ q1346 q112 (@HeckeWeil.Money.payLeaf 0 709836800 q112)))
       let q1481 := q1471 + (q186 + q333)
       have q1482 := HeckeWeil.Money.payRight _ _ _ (q1457 + q1481) _ (HeckeWeil.Money.payLeft _ _ _ q1427 _ q1480)
       have q1483 := HeckeWeil.Money.payLeaf 921600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000296670537 709836800 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
       have q1484 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 63885312
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q1456 _ q1483)
       let q1485 := HeckeWeil.Money.scale 0 q112
       have q1486 := HeckeWeil.Money.payLeft _ _ _ (q1345 + (q1474 + (q1485 + q1346)) + q1427) _ (HeckeWeil.Money.payLeft _ _ _ q1481 _ q1484)
       have q1487 := HeckeWeil.Money.payRight _ _ _ q1345 _ (@HeckeWeil.Money.payRight 709836800 _ _ q1474 q70 (@HeckeWeil.Money.payRight 709836800 q1346 _ q1485 q70
         (@HeckeWeil.Money.payLeaf 921599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998876996937 709836800 q70)))
       let q1488 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 63885312
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 921600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001006507337
         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1456) + q1481
       have q1489 := HeckeWeil.Money.payRight _ _ _ q1488 _ (HeckeWeil.Money.payLeft _ _ _ q1427 _ q1487)
       let q1491 := q1345 + (q1474 + (q1485 + HeckeWeil.Money.scale 921599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999586833737 q70))
       have q1492 := HeckeWeil.Money.payLeaf 0 63885312 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
       have q1493 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 63885312 q78 + q427) _ q1492
       have q1494 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 127770624 (Real.log (Real.exp
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
         (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 63885312 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q1493
       have q1495 := HeckeWeil.Money.payRight _ _ _ q1488 _ (HeckeWeil.Money.payRight _ _ _ q1491 _ q1494)
       have q1496 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 63885312 q78) _ (HeckeWeil.Money.payLeaf 0 63885312 q79)
       have q1497 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 63885312 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q1496
       have q1498 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 127770624 (Real.log (Real.exp
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
         (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 63885312 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q1497
       have q1499 := HeckeWeil.Money.payRight _ _ _ q1488 _ (HeckeWeil.Money.payRight _ _ _ q1491 _ q1498)
       have q1500 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@HeckeWeil.Money.payLeft 63885312 _ _ q427 q78 (@HeckeWeil.Money.payLeaf 63885312 63885312 q78))
       have q1501 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 127770624 (Real.log (Real.exp
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
         (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 63885312 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q1500
       have q1502 := HeckeWeil.Money.payRight _ _ _ q1488 _ (HeckeWeil.Money.payRight _ _ _ q1491 _ q1501)
       have q1504 := HeckeWeil.Money.payLeaf 921600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000709836800 296670537 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
       have q1505 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 63885312
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q1456 _ q1504)
       let q1506 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 127770624 q78 + q427)
       let q1507 := q1491 + (q1506 + (HeckeWeil.Money.scale 127770624 (Real.log (Real.exp
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
         (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 63885312 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
       have q1508 := HeckeWeil.Money.payLeft _ _ _ q1507 _ (HeckeWeil.Money.payLeft _ _ _ q1481 _ q1505)
       let q1509 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 63885312
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 921600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000709836800
         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1456) + q1481
       let q1510 := q1509 + q1507
       have q1511 := HeckeWeil.Money.payScale 15597 19021 q1510 (q1488 + q1507) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1508
       have q1512 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 63885312 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q1393
       have q1513 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 127770624 (Real.log (Real.exp
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q1512
       have q1514 := HeckeWeil.Money.payRight _ _ _ q1491 _ (HeckeWeil.Money.payRight _ _ _ q1506 _ q1513)
       have q1515 := HeckeWeil.Money.payScale 15597 4096 q1510 (q1509 + (q1491 + (q1506 + (HeckeWeil.Money.scale 127770624 (Real.log (Real.exp
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 63885312 (Real.log
         (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 63885312 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q1509 _ q1514)
       have q1517 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 127770624 q78) _ (HeckeWeil.Money.payLeaf 0 63885312 q79)
       have q1518 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q1517
       have q1519 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 63885312 (Real.log (Real.exp
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 63885312 (Real.log
         (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 63885312 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q1518
       have q1520 := HeckeWeil.Money.payRight _ _ _ q1509 _ (HeckeWeil.Money.payRight _ _ _ q1491 _ q1519)
       have q1524 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 63885312 q79) _ (HeckeWeil.Money.payLeaf 63885312 63885312 q78)
       have q1525 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q1524
       have q1526 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 63885312 (Real.log (Real.exp
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 63885312 (Real.log
         (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 63885312 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q1525
       have q1527 := HeckeWeil.Money.payRight _ _ _ q1509 _ (HeckeWeil.Money.payRight _ _ _ q1491 _ q1526)
       let q1528 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q1350 + (HeckeWeil.Money.scale 63885312 (Real.log (Real.exp
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 63885312 (Real.log
         (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 63885312 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
       have q1529 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 921600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000709836800 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q1460
       have q1530 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 63885312
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1529
       have q1531 := HeckeWeil.Money.payLeft _ _ _ (q1491 + q1528) _ (HeckeWeil.Money.payLeft _ _ _ q1481 _ q1530)
       have q1533 := HeckeWeil.Money.payLeaf 0 921599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998167160137 q64
       have q1534 := HeckeWeil.Money.payLeft _ _ _ (q1485 + HeckeWeil.Money.scale 921599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999586833737 q70) _ q1533
       have q1535 := HeckeWeil.Money.payLeft _ _ _ q1528 _ (HeckeWeil.Money.payRight _ _ _ q1345 _ q1534)
       let q1536 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 63885312
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 921600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000709836800
         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1413)
       let q1537 := q1536 + q1481
       have q1538 := HeckeWeil.Money.payRight _ _ _ q1345 _ (@HeckeWeil.Money.payRight 921599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998167160137 _ _ q470 q70
         (@HeckeWeil.Money.payRight 921599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998167160137 _ _ q1485 q70
         (@HeckeWeil.Money.payLeaf 921599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999586833737 921599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998167160137 q70)))
       have q1539 := HeckeWeil.Money.payRight _ _ _ q1537 _ (HeckeWeil.Money.payLeft _ _ _ q1528 _ q1538)
       have q1541 := HeckeWeil.Money.payRight _ _ _ q1536 _ (@HeckeWeil.Money.payRight 709836800 q1340 _ q1471 q117 (@HeckeWeil.Money.payRight 709836800 q182 q333 q186 q117 (@HeckeWeil.Money.payRight 709836800 _ q332 q181 q117
         (HeckeWeil.Money.payLeaf 709836800 709836800 q117))))
       let q1542 := q1345 + (q470 + (q1485 + HeckeWeil.Money.scale 1843199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997753993874 q70)) + q1528
       let q1543 := q1471 + q1340
       have q1544 := HeckeWeil.Money.payLeaf 921600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000709836800 709836800 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
       have q1545 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 63885312
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q1413 _ q1544)
       have q1546 := HeckeWeil.Money.payLeft _ _ _ q1542 _ (HeckeWeil.Money.payLeft _ _ _ q1543 _ q1545)
       let q1547 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 63885312
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 921600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001419673600
         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1413) + q1543
       have q1548 := HeckeWeil.Money.payScale 709836800 1 (q1536 + q1543 + q1542) (q1547 + q1542) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1546
       have q1549 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1843199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997753993874 q70) _ (HeckeWeil.Money.payLeaf 0 709836800 q112)
       have q1550 := HeckeWeil.Money.payRight _ _ _ q1345 _ (HeckeWeil.Money.payRight _ _ _ q470 _ q1549)
       have q1551 := HeckeWeil.Money.payRight _ _ _ q1547 _ (HeckeWeil.Money.payLeft _ _ _ q1528 _ q1550)
       have q1554 := HeckeWeil.Money.payRight _ _ _ q1345 _ (@HeckeWeil.Money.payRight 921599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998876996937 q1347 _ q470 q70
         (@HeckeWeil.Money.payRight 921599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998876996937 q1346 _ _ q70
         (@HeckeWeil.Money.payLeaf 921599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998876996937 921599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998876996937 q70)))
       have q1555 := HeckeWeil.Money.payRight _ _ _ q1547 _ (HeckeWeil.Money.payLeft _ _ _ q1528 _ q1554)
       have q1556 := HeckeWeil.Money.payLeaf 921600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001419673600 921599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998876996937
         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
       have q1557 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 63885312
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q1413 _ q1556)
       let q1558 := q1345 + (q470 + q1347) + q1528
       have q1559 := HeckeWeil.Money.payLeft _ _ _ q1558 _ (HeckeWeil.Money.payLeft _ _ _ q1543 _ q1557)
       let q1560 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 63885312
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 1843200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000296670537
         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1413) + q1543
       have q1561 := HeckeWeil.Money.payScale 921599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998876996937 1 (q1547 + q1558) (q1560 + q1558) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1559
       have q1562 := HeckeWeil.Money.payLeft _ _ _ q1528 _ (@HeckeWeil.Money.payRight 921599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998876996937 _ q1348 q1345 q64
         (@HeckeWeil.Money.payLeft 921599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998876996937 q470 _ q1347 q64
         (@HeckeWeil.Money.payLeaf 0 921599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998876996937 q64)))
       have q1563 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1561 (HeckeWeil.Money.payRight _ _ _ q1560 _ q1562)
       have q1565 := HeckeWeil.Money.payLeaf 127770624 63885312 (Real.log 1)
       have q1566 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1843200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000296670537 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
         (HeckeWeil.Money.payLeft _ _ _ q1336 _ q1565)
       have q1567 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 63885312
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1566
       let q1568 := q1349 + q1528
       have q1569 := HeckeWeil.Money.payLeft _ _ _ q1568 _ (HeckeWeil.Money.payLeft _ _ _ q1543 _ q1567)
       have q1570 := HeckeWeil.Money.payLeaf 1843200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000296670537 127770624 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
       have q1571 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 63885312
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q1337 _ q1570)
       have q1572 := HeckeWeil.Money.payLeft _ _ _ q1568 _ (HeckeWeil.Money.payLeft _ _ _ q1543 _ q1571)
       let q1573 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 63885312
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 1843200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000424441161
         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1337) + q1543
       have q1574 := HeckeWeil.Money.payScale 63885312 2 (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 63885312
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 1843200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000296670537
         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1337) + q1543 + q1568) (q1573 + q1568) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1572
       have q1575 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 63885312 (Real.log (Real.exp
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 63885312 (Real.log
         (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 63885312 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q1350 _ q1492)
       have q1576 := HeckeWeil.Money.payRight _ _ _ q1573 _ (HeckeWeil.Money.payRight _ _ _ q1349 _ q1575)
       have q1578 := HeckeWeil.Money.payLeaf 921600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000424441161 921600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
       have q1579 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 63885312
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q1337 _ q1578)
       have q1580 := HeckeWeil.Money.payLeft _ _ _ q1353 _ (HeckeWeil.Money.payLeft _ _ _ q1543 _ q1579)
       let q1581 := q1373 + q1543 + q1353
       have q1582 := HeckeWeil.Money.payScale 92160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 10000 q1581 (q1573 + q1353) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1580
       have q1588 := fun (q1314 : Real.log 1 ≤ HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q1315 : q70 < q109) (q1316 : q64 < q70) (q1317 : q78 ≤ q71)
         (q1318 : q78 = q80) (q1319 : q112 = Real.log (HeckeWeil.Money.NormLemma.qp 1 0) + q70) (q1320 : q64 = q83) (q1321 : q84 = q85) (q1322 : q89 = q90) (q1323 : HeckeWeil.Money.scale 100 q114 = q90) (q1324 : q117 = q119)
         (q1325 : Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q79) (q1326 : HeckeWeil.Money.scale 19021 (Real.log
         (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) (q1327 : Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log
         (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q1328 : Real.log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
         (q1329 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q1330 : Real.log 1 = 0) (q1331 : Real.log (Real.exp
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
         (q1332 : HeckeWeil.Money.scale 1
         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
         (q1333 : q81 = q103) (q1334 : q118 = q120) => have q1358 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ q1354) q1357 (HeckeWeil.Money.flipEq _ _ q1334) :); have q1367 := (HeckeWeil.Money.payLe _ _ _ _ _ _
         (HeckeWeil.Money.payRight _ _ _ q1362 _ q1359) q1366 (HeckeWeil.Money.weakenEq _ _ q1333) :); have q1381 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1376 q1380 (@HeckeWeil.Money.flipEq _ _ q1332) :);
         have q1385 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q1372 _ q1379) (HeckeWeil.Money.payRight _ _ _ q1374 _ q1384) (@HeckeWeil.Money.flipEq _ _ q1331) :); have q1390 := (HeckeWeil.Money.payLe _ _ _ _ _ _
         (@HeckeWeil.Money.payZero 127770624 _) q1389 (HeckeWeil.Money.flipEq _ _ q1330) :); have q1391 := (HeckeWeil.Money.stepLL _ _ _ q1381 (HeckeWeil.Money.stepLL _ _ _ q1385 q1390) :); have q1392 := (HeckeWeil.Money.stepLL _ _ _
         (HeckeWeil.Money.stepLL _ _ _ q1358 q1367) q1391 :); have q1409 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1405 (HeckeWeil.Money.payLeft _ _ _ q1399 _ q1408) (@HeckeWeil.Money.flipEq _ _ q1328) :);
         have q1426 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1418 q1422) (HeckeWeil.Money.payRight _ _ _ q1417 _ q1425) (@HeckeWeil.Money.flipEq _ _ q1327) :);
         have q1437 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1433 q1436 (HeckeWeil.Money.flipEq _ _ q1324) :); have q1438 := (HeckeWeil.Money.stepLL _ _ _ q1409 (HeckeWeil.Money.stepLL _ _ _ q1426 q1437) :);
         have q1449 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1445 q1448 (@HeckeWeil.Money.weakenEq _ q90 q1323) :); have q1455 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1454 (@HeckeWeil.Money.payScale 70983680 10 q1453 _ q88
         (@HeckeWeil.Money.payRight 709836800 q1428 _ q1452 q88 (@HeckeWeil.Money.payLeft 709836800 q1371 _ q1427 q88 (HeckeWeil.Money.payLeft _ _ _ q1348 _ q1364)))) (HeckeWeil.Money.flipEq _ _ q1322) :);
         have q1467 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1464 (HeckeWeil.Money.payLeft _ _ _ q1459 _ q1466) (HeckeWeil.Money.flipEq _ _ q1321) :); have q1468 := (HeckeWeil.Money.stepLL _ _ _ q1449
         (HeckeWeil.Money.stepLL _ _ _ q1455 q1467) :); have q1469 := (HeckeWeil.Money.stepLL _ _ _ q1392 (HeckeWeil.Money.stepLL _ _ _ q1438 q1468) :); have q1479 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1473
         (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1476 q1478) (HeckeWeil.Money.weakenEq _ _ q1320) :); have q1490 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1482 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1486 q1489)
         (@HeckeWeil.Money.weakenEq q112 _ q1319) :); have q1503 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1495 q1499) q1502 (HeckeWeil.Money.flipEq _ _ q1318) :);
         have q1516 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1511 q1515 q1326 :); have q1521 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 63885312 _ _ q1509 _ (@HeckeWeil.Money.payRight 63885312 _ _ q1491 _
         (@HeckeWeil.Money.payRight 63885312 _ _ q1506 _ q1383))) q1520 q1325 :); have q1522 := (HeckeWeil.Money.stepLL _ _ _ q1503 (HeckeWeil.Money.stepLL _ _ _ q1516 q1521) :); have q1523 := (HeckeWeil.Money.stepLL _ _ _
         (HeckeWeil.Money.stepLL _ _ _ q1479 q1490) q1522 :); have q1532 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1527 q1531 q1317 :); have q1540 := (HeckeWeil.Money.payLt _ _ _ _ _ _
         (HeckeWeil.Money.payRight _ _ _ q1537 _ q1535) q1539 q1316 :); have q1564 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1555 q1563 q1315 :); have q1577 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1569
         (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1574 q1576) q1314 :); have q1583 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1582
         (@HeckeWeil.Money.payScale 92160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 6932 q1581 _ _
         (@HeckeWeil.Money.payLeft 638853120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q1353 _
         (@HeckeWeil.Money.payLeft 638853120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q1373 q1339 q1543 _ (HeckeWeil.Money.payLeft _ _ _ q1338 _ q1369)))) q1329 :);
         have q1584 := (HeckeWeil.Money.stepTT _ _ _ q1564 (HeckeWeil.Money.stepLT _ _ _ q1577 q1583) :); have q1587 := (fun (q1335 : q117 ≤ q121) => have q1552 := (HeckeWeil.Money.payLe _ _ _ _ _ _
         (HeckeWeil.Money.payLeft _ _ _ q1542 _ q1541) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1548 q1551) q1335 :); have q1553 := (HeckeWeil.Money.stepLT _ _ _ q1532 (HeckeWeil.Money.stepTL _ _ _ q1540 q1552) :);
         have q1585 := (HeckeWeil.Money.stepLT _ _ _ q1523 (HeckeWeil.Money.stepTT _ _ _ q1553 q1584) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q1469 q1585) :) :); (HeckeWeil.Money.refuteLe _ _ q1587 :)
       have q1593 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q130 + HeckeWeil.Money.scale 2 q116) _ (@HeckeWeil.Money.payLeft 2 q132 _ q131 q129 (@HeckeWeil.Money.payLeaf 2 2 q129))
       let q1594 := HeckeWeil.Money.scale 4 q129
       have q1595 := HeckeWeil.Money.payRight _ _ _ q1594 _ (HeckeWeil.Money.payLeaf 2 2 q111)
       have q1596 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q130 + HeckeWeil.Money.scale 2 q116) _ q1595
       have q1598 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q130) _ (HeckeWeil.Money.payLeaf 0 2 q116)
       have q1599 := HeckeWeil.Money.payRight _ _ _ (q1594 + HeckeWeil.Money.scale 4 q111) _ q1598
       have q1600 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q116) _ (HeckeWeil.Money.payLeaf 0 2 q130)
       have q1601 := HeckeWeil.Money.payRight _ _ _ (q1594 + HeckeWeil.Money.scale 4 q111) _ q1600
       let q1603 := q1594 + q131
       let q1604 := HeckeWeil.Money.scale 2 q130
       let q1605 := q1604 + HeckeWeil.Money.scale 0 q116
       have q1606 := HeckeWeil.Money.payScale 1 2 (q1603 + q1605) (q1594 + HeckeWeil.Money.scale 4 q111 + q1605) q111 (@HeckeWeil.Money.payLeft 2 _ _ _ q111 q1595)
       have q1607 := HeckeWeil.Money.payRight _ _ _ q1603 _ (@HeckeWeil.Money.payRight 1 _ _ q1604 q116 (@HeckeWeil.Money.payLeaf 0 1 q116))
       let q1609 := q1604 + HeckeWeil.Money.scale 1 q116
       have q1610 := HeckeWeil.Money.payScale 1 2 (q132 + q131 + q1609) (q1603 + q1609) q129 (@HeckeWeil.Money.payLeft 2 _ q1603 _ q129 (@HeckeWeil.Money.payLeft 2 q132 q1594 q131 q129 (@HeckeWeil.Money.payLeaf 2 2 q129)))
       have q1614 := fun (q1589 : q130 = q130) (q1590 : q116 < q130) (q1591 : q131 < q116) => have q1597 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 2 _ _ _ q130 (@HeckeWeil.Money.payLeft 2 _ _ _ q130
         (@HeckeWeil.Money.payLeaf 0 2 q130))) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1593 q1596) (HeckeWeil.Money.weakenEq _ _ q1589) :); have q1602 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1599 q1601 q1590 :);
         have q1608 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1606 q1607 q1591 :); have q1613 := (fun (q1592 : q132 < q116) => have q1611 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1610 (@HeckeWeil.Money.payRight 1 q1609 _ _ q116
         (@HeckeWeil.Money.payRight 1 _ _ q1604 q116 (@HeckeWeil.Money.payLeaf 1 1 q116))) q1592 :); have q1612 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q1597 q1602) (HeckeWeil.Money.stepTT _ _ _ q1608 q1611) :);
         (HeckeWeil.Money.crash _ q1612 :) :); (HeckeWeil.Money.refuteLt _ _ q1613 :)
       let q1616 := HeckeWeil.Money.scale 1 q68
       let q1617 := HeckeWeil.Money.scale 2 q67
       let q1621 := HeckeWeil.Money.scale 1 q63
       let q1622 := q1621 + HeckeWeil.Money.scale 0 q67
       let q1623 := HeckeWeil.Money.scale 1 q69
       let q1624 := q1616 + q1623
       let q1625 := q1622 + q1624
       have q1626 := HeckeWeil.Money.payScale 1 2 q1625 (q1621 + q1617 + q1624) q67 (@HeckeWeil.Money.payLeft 2 _ _ _ q67 (@HeckeWeil.Money.payRight 2 _ q1617 _ q67 (@HeckeWeil.Money.payLeaf 0 2 q67)))
       have q1627 := HeckeWeil.Money.payScale 1 1 q1625 (q1622 + (q106 + q1623)) q68 (@HeckeWeil.Money.payRight 1 q1624 _ q1622 q68 (@HeckeWeil.Money.payLeft 1 q1616 q106 q1623 q68 (@HeckeWeil.Money.payLeaf 1 1 q68)))
       have q1629 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ q1622 q1624 q63 (@HeckeWeil.Money.payLeft 1 _ q1621 _ q63 (@HeckeWeil.Money.payLeaf 0 1 q63))) (@HeckeWeil.Money.payRight 1 q1624 _ q1622 q68
         (@HeckeWeil.Money.payLeft 1 q1616 q106 q1623 q68 (@HeckeWeil.Money.payLeaf 1 1 q68)))
       have q1631 := HeckeWeil.Money.payZero 2 (HeckeWeil.Money.scale 0 q63 + HeckeWeil.Money.scale 0 q67 + (q1616 + HeckeWeil.Money.scale 2 q69))
       have q1632 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q63) _ (HeckeWeil.Money.payLeaf 0 2 q67)
       have q1633 := HeckeWeil.Money.payLeft _ _ _ (q1616 + HeckeWeil.Money.scale 2 q69) _ q1632
       have q1638 := fun (q1615 : q1616 = q1617) (q1618 : q69 = q69) (q1619 : 0 < q67) => have q1628 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1626 q1627 (HeckeWeil.Money.flipEq _ _ q1615) :);
         have q1630 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1629 (@HeckeWeil.Money.payRight 1 q1624 _ _ q69 (@HeckeWeil.Money.payRight 1 q1623 _ q1616 q69 (@HeckeWeil.Money.payLeaf 1 1 q69))) (HeckeWeil.Money.flipEq _ _ q1618) :);
         have q1634 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1631 q1633 q1619 :); have q1637 := (fun (q1620 : q69 ≤ q63) => have q1635 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 q1624 _ _ q69
         (@HeckeWeil.Money.payRight 1 q1623 _ q1616 q69 (@HeckeWeil.Money.payLeaf 1 1 q69))) (@HeckeWeil.Money.payLeft 1 _ _ q1624 q63 (@HeckeWeil.Money.payLeft 1 _ q1621 q1617 q63 (@HeckeWeil.Money.payLeaf 0 1 q63))) q1620 :);
         have q1636 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q1628 q1630) (HeckeWeil.Money.stepTL _ _ _ q1634 q1635) :); (HeckeWeil.Money.crash _ q1636 :) :); (HeckeWeil.Money.refuteLe _ _ q1637 :)
       have q1639 := HeckeWeil.Money.DB.rpPos _ q52 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
       have q1640 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q52 q52
         (@HeckeWeil.Money.NormLemma.qp_nat 1) (@HeckeWeil.Money.NormLemma.rr q52)))
       have q1641 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q24) q1640
       have q1642 := HeckeWeil.Money.Translate.yes _ _ q1641 (Param.r_eq u.base)
       have q1643 := HeckeWeil.Money.stepTL _ _ _ q1639 (HeckeWeil.Money.flipEq _ _ q1642)
       have q1644 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q65) (HeckeWeil.Money.DB.evenPos _ 60 q1643)
       have q1645 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q24 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (X u) 100) (@HeckeWeil.Money.NormLemma.tr _ _ _
         (@HeckeWeil.Money.NormLemma.co₂ _ q24 q24 _ _ (HeckeWeil.Money.NormLemma.rr q24) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.rpnat q24 99))
       have q1646 := HeckeWeil.Money.Translate.r_le _ _ _ _ q1645 (HeckeWeil.Money.NormLemma.rr (ParamV.P u))
       have q1647 := HeckeWeil.Money.Translate.yes _ _ q1646 (@And.left _ _ (@P_bounds u))
       have q1648 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 100 q1643) q1647
       have q1649 := HeckeWeil.Money.DB.mulPP _ _ q1648 (scale_pos c.q)
       have q1650 := HeckeWeil.Money.DB.mulPP _ _ (HeckeWeil.Money.DB.evenPos _ 10 q1643) (HeckeWeil.Money.DB.mulPP _ _ q1644 q1649)
       have q1651 := HeckeWeil.Money.protectCut _ q1638 (HeckeWeil.Money.DB.mulScale 1 0 q67) (HeckeWeil.Money.NormLemma.rr q69) q1650
       have q1655 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q53) _ (HeckeWeil.Money.payLeaf 0 1 q54)
       have q1656 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q48) _ q1655
       have q1657 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q54) _ (HeckeWeil.Money.payLeaf 1 1 q53)
       have q1658 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q48) _ q1657
       have q1663 := fun (q1652 : q53 = q54) (q1653 : q53 ≤ q48) => have q1659 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1656 q1658 (HeckeWeil.Money.flipEq _ _ q1652) :); have q1662 := (fun (q1654 : q48 < q54) =>
         have q1660 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q53 q48 q1658 (@HeckeWeil.Money.payLeft 1 _ _ _ q48 (@HeckeWeil.Money.payLeaf 1 1 q48)) q1653) (@HeckeWeil.Money.payLt 0 _ _ _ q48 q54
         (@HeckeWeil.Money.payLeft 1 _ _ _ q48 (@HeckeWeil.Money.payLeaf 1 1 q48)) q1656 q1654) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q1659 q1660) :) :); (HeckeWeil.Money.refuteLt _ _ q1662 :)
       have q1664 := HeckeWeil.Money.NormLemma.ticomm q52 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
       have q1665 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
       have q1666 := HeckeWeil.Money.DB.logPosLe _ _ q1639 (HeckeWeil.Money.flipEq _ _ q1642)
       have q1667 := HeckeWeil.Money.protectCut _ q1663 (HeckeWeil.Money.DB.rpLog _ _ _ q1664 q1665) q1666
       have q1674 := fun (q1670 : q49 ≤ 0) => have q1673 := (fun (q1671 : 0 < q48) => have q1672 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 99 0 q48) q1671 :); (HeckeWeil.Money.absurdLt _ _ q1672 q1670 :) :);
         (HeckeWeil.Money.refuteLt _ _ q1673 :)
       have q1677 := fun (q1668 : 0 < q48) => have q1676 := (fun (q1669 : q49 ≤ 0) => HeckeWeil.Money.badPair _ _ q1668 (HeckeWeil.Money.protectCut _ q1674 q1669) :); (HeckeWeil.Money.refuteLe _ _ q1676 :)
       have q1686 := fun (q1678 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q1679 : HeckeWeil.Money.scale 10000 (Real.log
         (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q1681 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
         (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q1678 :);
         have q1682 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _
         (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) q1679 :); have q1685 := (fun (q1680 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q1683 := (HeckeWeil.Money.stepTL _ _ _ q1682
         (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q1680) :); (HeckeWeil.Money.crash _
         (HeckeWeil.Money.stepTT _ _ _ q1681 q1683) :) :); (HeckeWeil.Money.refuteLe _ _ q1685 :)
       have q1687 := HeckeWeil.Money.protectCut _ q1686 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
       have q1688 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
       have q1689 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
         (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
         (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
       have q1690 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q1689
       have q1691 := HeckeWeil.Money.NormLemma.tr _ _ _ q1690 (@HeckeWeil.Money.NormLemma.ti1' _)
       have q1692 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q1691
       have q1693 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q1692) (HeckeWeil.Money.NormLemma.rr q52)
       have q1694 := HeckeWeil.Money.Translate.yes _ _ q1693 (Param.t_big u.base)
       have q1695 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q1694
       have q1696 := HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right q54) _ _ _ (HeckeWeil.Money.Bridge.right q48) (HeckeWeil.Money.DB.mulPP _ _ q1687 q1695) q1667
       have q1697 := HeckeWeil.Money.DB.rpPos _ (HeckeWeil.Money.NormLemma.qp 0 99) (HeckeWeil.Money.protectCut _ q1677 q1696)
       have q1698 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q113) q1697
       have q1699 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q1698 q1649)
       have q1700 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 1 0 q67) q1650
       have q1701 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q1644 q1649)
       have q1702 := HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.DB.evenPos _ 100 q1643) q1647
       have q1703 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.DB.evenNN q24 50) q1647
       have q1704 := HeckeWeil.Money.DB.mulNN _ _ q1703 (HeckeWeil.Money.relax _ _ (scale_pos c.q))
       have q1705 := HeckeWeil.Money.DB.logPosLe _ _ q1643 (HeckeWeil.Money.weakenEq _ _ q1642)
       have q1706 := HeckeWeil.Money.LogConst.powBound 24 1 4096 19022 rfl
       have q1707 := HeckeWeil.Money.LogConst.powBound 1 24 19021 4096 rfl
       have q1708 := HeckeWeil.Money.Translate.rdiv (Nat.cast 1000001) ((10 ^ 6 : ℝ) :)
       have q1709 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 5)
       have q1710 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 5
       have q1711 := HeckeWeil.Money.NormLemma.qp_pow 9 0 6 999999 0 rfl
       have q1712 := HeckeWeil.Money.NormLemma.tr _ _ _ q1709 (HeckeWeil.Money.NormLemma.tr _ _ _ q1710 q1711)
       have q1713 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 6) q1712
       have q1714 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q1713) (HeckeWeil.Money.NormLemma.qp_inv 999999 0)
       have q1715 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1000000) q1714
       have q1716 := HeckeWeil.Money.NormLemma.qp_mul 1000000 0 0 999999 1000000 999999 rfl
       have q1717 := HeckeWeil.Money.NormLemma.tr _ _ _ q1708 (HeckeWeil.Money.NormLemma.tr _ _ _ q1715 q1716)
       have q1718 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 1000001 6) q1717
       have q1719 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q49 (@HeckeWeil.Money.NormLemma.co₂ _ q48 q48 _ _ (@HeckeWeil.Money.NormLemma.rr q48) (@HeckeWeil.Money.NormLemma.qp_nat 99))
         (@HeckeWeil.Money.NormLemma.ticomm q48 _)) q1718
       have q1720 := HeckeWeil.Money.Translate.r_le _ (@HPow.hPow ℝ ℝ ℝ _ (L u) 1.000001) _ _ (HeckeWeil.Money.NormLemma.rr q57) q1719
       have q1721 := HeckeWeil.Money.Translate.yes _ _ q1720 (@And.right _ _ (@P_bounds u))
       have q1722 := HeckeWeil.Money.NormLemma.co Real.sqrt _ _ (HeckeWeil.Money.NormLemma.ticomm q1 (ParamV.P u))
       have q1723 := HeckeWeil.Money.Translate.rdiv (Nat.cast 3) ((10 ^ 2 : ℝ) :)
       have q1724 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 1)
       have q1725 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 1
       have q1726 := HeckeWeil.Money.NormLemma.tr _ _ _ q1725 (HeckeWeil.Money.NormLemma.qp_pow 9 0 2 99 0 rfl)
       have q1727 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 2) (HeckeWeil.Money.NormLemma.tr _ _ _ q1724 q1726)
       have q1728 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q1727) (HeckeWeil.Money.NormLemma.qp_inv 99 0)
       have q1729 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 2) q1728
       have q1730 := HeckeWeil.Money.NormLemma.qp_mul 2 0 0 99 2 99 rfl
       have q1731 := HeckeWeil.Money.NormLemma.tr _ _ _ q1723 (HeckeWeil.Money.NormLemma.tr _ _ _ q1729 q1730)
       have q1732 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 3 2) q1731
       have q1733 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q49 (@HeckeWeil.Money.NormLemma.co₂ _ q48 q48 _ _ (@HeckeWeil.Money.NormLemma.rr q48) (@HeckeWeil.Money.NormLemma.qp_nat 99))
         (@HeckeWeil.Money.NormLemma.ticomm q48 _)) q1732
       have q1734 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q1722 (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q1733)
       have q1735 := HeckeWeil.Money.NormLemma.tr _ _ _ q1734 (HeckeWeil.Money.NormLemma.ticomm q125 q124)
       let q1736 := q48 * 100
       have q1737 := HeckeWeil.Money.Translate.rdiv √q2 (@HPow.hPow ℝ ℝ ℝ _ (L u) 0.03)
       have q1738 := HeckeWeil.Money.NormLemma.tr _ (@HMul.hMul ℝ ℝ ℝ _ √q2 (@Inv.inv ℝ _ (@HPow.hPow ℝ ℝ ℝ _ q1736 0.03))) _ q1737 q1735
       have q1739 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 7) q1738
       have q1740 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q1739 (HeckeWeil.Money.NormLemma.qp_nat 1)
       have q1741 := HeckeWeil.Money.NormLemma.tr _ _ _ q1740 (HeckeWeil.Money.NormLemma.rpnat q127 1)
       have q1742 := HeckeWeil.Money.NormLemma.tr _ (@HPow.hPow ℝ ℝ ℝ _ (@HMul.hMul ℝ ℝ ℝ _ 8 (@HDiv.hDiv ℝ ℝ ℝ _ √q2 (@HPow.hPow ℝ ℝ ℝ _ (L u) 0.03))) (Nat.cast 2)) _ (HeckeWeil.Money.Translate.rpowN (8 * mist c) 2) q1741
       have q1743 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) q1742
       have q1744 := HeckeWeil.Money.Translate.rdiv (Nat.cast 1) ((10 ^ 1 : ℝ) :)
       have q1745 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ 1 (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 0)
       have q1746 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 0
       have q1747 := HeckeWeil.Money.NormLemma.po1 (HeckeWeil.Money.NormLemma.qp 9 0)
       have q1748 := HeckeWeil.Money.NormLemma.tr (@HPow.hPow ℝ ℝ ℝ _ (HeckeWeil.Money.NormLemma.qp 9 0) 1) _ _ q1746 q1747
       have q1749 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 1) (HeckeWeil.Money.NormLemma.tr _ _ _ q1745 q1748)
       have q1750 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q1749) (HeckeWeil.Money.NormLemma.qp_inv 9 0)
       have q1751 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q1750
       have q1752 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 9)
       have q1753 := HeckeWeil.Money.NormLemma.tr _ _ _ q1744 (HeckeWeil.Money.NormLemma.tr _ _ _ q1751 q1752)
       have q1754 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 1 1) q1753
       have q1755 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr q1736 _ q49 (@HeckeWeil.Money.NormLemma.co₂ _ q48 q48 _ _ (@HeckeWeil.Money.NormLemma.rr q48) (@HeckeWeil.Money.NormLemma.qp_nat 99))
         (@HeckeWeil.Money.NormLemma.ticomm q48 _)) q1754
       have q1756 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.ticomm q1 (ParamV.P u)) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q1755)
       have q1757 := HeckeWeil.Money.NormLemma.tr _ _ _ q1756 (HeckeWeil.Money.NormLemma.ticomm q62 q61)
       have q1758 := HeckeWeil.Money.Translate.rdiv q2 (@HPow.hPow ℝ ℝ ℝ _ (L u) 0.1)
       have q1759 := HeckeWeil.Money.NormLemma.tr _ (@HMul.hMul ℝ ℝ ℝ _ q2 (@Inv.inv ℝ _ (@HPow.hPow ℝ ℝ ℝ _ q1736 0.1))) _ q1758 q1757
       have q1760 := HeckeWeil.Money.Translate.rdiv (2 * ParamV.P u) (X u ^ 60 :)
       have q1761 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr (ParamV.P u))
       have q1762 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q24 (Nat.cast (OfNat.ofNat (nat_lit 60)))) _ (HeckeWeil.Money.Translate.rpowN (X u) 60) (@HeckeWeil.Money.NormLemma.tr _ _ q65
         (@HeckeWeil.Money.NormLemma.co₂ _ q24 q24 _ _ (HeckeWeil.Money.NormLemma.rr q24) (@HeckeWeil.Money.NormLemma.qp_nat 59)) (@HeckeWeil.Money.NormLemma.rpnat q24 59))
       have q1763 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q1761 (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q1762)
       have q1764 := HeckeWeil.Money.NormLemma.tr _ _ _ q1763 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass _ _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.rr _)
         (@HeckeWeil.Money.NormLemma.ticomm _ _)))
       have q1765 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q1760 q1764) q33
       have q1766 := HeckeWeil.Money.NormLemma.rr (HeckeWeil.Money.NormLemma.qp 1 0)
       have q1767 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass q25 q1 _) (@HeckeWeil.Money.NormLemma.co₂ _ q25 q25 _ q66 (@HeckeWeil.Money.NormLemma.rr q25) (@HeckeWeil.Money.NormLemma.tr _ _ q66
         (@HeckeWeil.Money.NormLemma.ticomm q1 _) (@HeckeWeil.Money.NormLemma.tiass _ _ q1)))
       have q1768 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm _ _) q1767
       have q1769 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q1766 q1768
       have q1770 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass _ _ _) q1769
       have q1771 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q1759 (HeckeWeil.Money.NormLemma.tr _ _ _ q1765 q1770)
       have q1772 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) q1771
       have q1773 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q1743 q1772
       have q1774 := HeckeWeil.Money.Translate.rdiv (Nat.cast 1) ((10 ^ 2 : ℝ) :)
       have q1775 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q1728
       have q1776 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 99)
       have q1777 := HeckeWeil.Money.NormLemma.tr _ _ _ q1774 (HeckeWeil.Money.NormLemma.tr _ _ _ q1775 q1776)
       have q1778 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 1 2) q1777
       have q1779 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr q1736 _ q49 (@HeckeWeil.Money.NormLemma.co₂ _ q48 q48 _ _ (@HeckeWeil.Money.NormLemma.rr q48) (@HeckeWeil.Money.NormLemma.qp_nat 99))
         (@HeckeWeil.Money.NormLemma.ticomm q48 _)) q1778
       have q1780 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.ticomm q1 (ParamV.P u)) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q1779)
       have q1781 := HeckeWeil.Money.NormLemma.tr _ _ _ q1780 (HeckeWeil.Money.NormLemma.ticomm q62 q115)
       have q1782 := HeckeWeil.Money.Translate.rdiv q2 (@HPow.hPow ℝ ℝ ℝ _ (L u) 0.01)
       have q1783 := HeckeWeil.Money.NormLemma.tr _ (@HMul.hMul ℝ ℝ ℝ _ q2 (@Inv.inv ℝ _ (@HPow.hPow ℝ ℝ ℝ _ q1736 0.01))) _ q1782 q1781
       have q1784 := HeckeWeil.Money.Translate.r_le _ _ _ _ q1773 q1783
       have q1786 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
       have q1788 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.protectCut _ q1677 q1696)
       have q1789 := fun (q46 : (@Not (@LE.le ℝ _ (@HAdd.hAdd ℝ ℝ ℝ _ (2 * (8 * mist c) ^ 2) (@HMul.hMul ℝ ℝ ℝ _ 2 (@HAdd.hAdd ℝ ℝ ℝ _ (@HDiv.hDiv ℝ ℝ ℝ _ q2 (@HPow.hPow ℝ ℝ ℝ _ (L u) 0.1)) (2 * ParamV.P u / X u ^ 60 * q22))))
         (@HDiv.hDiv ℝ ℝ ℝ _ q2 (@HPow.hPow ℝ ℝ ℝ _ (L u) 0.01))) :)) => have q1785 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q1784 q46) :); have q1787 := (HeckeWeil.Money.protectCut _ q561
         (HeckeWeil.Money.protectCut _ q586) (HeckeWeil.Money.protectCut _ q616) (HeckeWeil.Money.protectCut _ q639) q1278 (HeckeWeil.Money.protectCut _ q1291) (HeckeWeil.Money.protectCut _ q1313) (HeckeWeil.Money.protectCut _ q1588)
         (HeckeWeil.Money.protectCut _ q1614) q1651 q1667 q1697 q1699 (HeckeWeil.Money.DB.mulPP _ _ q1698 q1649) (HeckeWeil.Money.DB.mulLogP _ _ q1700) q1700 (HeckeWeil.Money.DB.mulLogP _ _ q1650) q1701
         (HeckeWeil.Money.DB.sqrtP _ q1649) q1649 q1702 (HeckeWeil.Money.DB.sqrtLog _ q1704) q1705 q1704 (HeckeWeil.Money.DB.rpLog _ _ _ q1664 q1665) (@HeckeWeil.Money.DB.logPosLe _ q52 (@Real.exp_pos _) q1694) q1706 q1707
         (HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl) (HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl)
         (HeckeWeil.Money.LogConst.splitLog 7 1 3 0 rfl) HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower Real.log_one q1721 q1785 (@Real.log_exp _) q1786 (HeckeWeil.Money.DB.powLog q24 100) (HeckeWeil.Money.NormLemma.rr q130)
         (HeckeWeil.Money.NormLemma.rr q69) (Real.log_inv q65) (HeckeWeil.Money.DB.powLog q24 60) (HeckeWeil.Money.DB.powLog q24 10) (Real.log_inv q60) (HeckeWeil.Money.DB.powLog q127 2) (Real.log_inv q123) (Real.log_inv q113)
         (HeckeWeil.Money.NormLemma.qp_pos 0 99) (HeckeWeil.Money.DB.mulScale 99 0 q48) HeckeWeil.Money.DB.onePos :); (HeckeWeil.Money.badPair _ _ q1787 q1788 :)
       have q1790 := LE.le.trans q45 (Classical.byContradiction q1789)
       have q1791 := Eq.mpr (id q14) (Eq.mpr (id q16) (Eq.mpr (id q18) q1790))
       exact Eq.mpr (id q9) (Eq.mpr (id q11) q1791))

end Primer
end OAI.NumberTheory.ShaFiniteness.Activation.SceneV
