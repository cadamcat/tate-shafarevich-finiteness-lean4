-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.ShaFiniteness.Gauge.Ramp
public import OAI.NumberTheory.ShaFiniteness.Slots
public import OAI.NumberTheory.ShaFiniteness.Tensor.Fee
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits NSA Growth
open OAI.NumberTheory.RankCircuits.Square (Stamp)
open Param MeasureTheory

namespace Budget

variable (u : Param)

structure Plan (D : Script) (q : ℚ) where
  g : Gauge D
  ok : g.OK
  lo : (D.n : ℝˢ) * std (scale q * u.L ^ 2) ≤ g.J
  hi : (g.J : ℝˢ) ≤ (D.n : ℝˢ) * std (2 * (scale q * u.L ^ 2))
  N : ℕ
  [pos : NeZero N]
  many : 64 ∣ N
  dvd : std N ∣ g.J
  fine : u.P ^ (100 * A) ≤ (N : ℝ) * Gauge.Ramp.slack D

attribute [instance] Plan.pos

def mark (N : ℕ) (x : ℝ) : Fin (N+1) :=
  ⟨min N ⌈N * u.L * x⌉₊, Nat.lt_succ_of_le (min_le_left ..)⟩

def request (N : ℕ) (x : ℝ) (i : Fin N) : Fin (N+1) :=
  mark u N (x - tilt N i)

variable {u} {D : Script}

def thinner (q : ℚ) (N : ℕ) [NeZero N] (i : Fin (N+1)) : Option Stamp :=
  if h : 0 < i.val then
    some (thinSlot q (i.val / (N : ℚ)) (by have := NeZero.pos N; positivity))
  else none

lemma thinner_spec (q : ℚ) (N : ℕ) [NeZero N] (i : Fin (N+1))
    (s : Stamp) (hs : thinner q N i = some s) :
    s ∈ targetMenu ∧ s.Thin (actSlot q) := by
  unfold thinner at hs
  split at hs
  · cases hs
    refine ⟨thinSlot_mem .., thinSlot_thin _ _ ?_⟩
    have := NeZero.pos N
    rw [div_le_one (by positivity)]
    exact_mod_cast Nat.le_of_lt_succ i.isLt
  · cases hs

abbrev band : Set ℝ := Set.Ioc (-(4*C0)) (2*C0)

namespace Plan
variable {q : ℚ} (p : Plan u D q)

def ofRequests (r : Fin p.N → Fin (p.N+1)) : p.g.Ramp where
  slot := actSlot q
  N := p.N
  thinner i := thinner q p.N (r i)
  thin _ _ he := (thinner_spec _ _ _ _ he).2

def ramp (x : ℝ) : p.g.Ramp :=
  p.ofRequests (request u p.N x)

def fee (x : ℝ) : Fee D := (p.ramp x).fee p.ok

lemma valid (x : ℝ) : (p.fee x).Valid targetMenu where
  mem := actSlot_mem _
  thinner hp := by
    cases hp
    exact fun _ _ he ↦ thinner_spec _ _ _ _ he

def ticket (f : Fee D → ℝ) : ℝ :=
  ∫ x in band, f (p.fee x)

def bill (f : Fee D → ℝ) : ℝ :=
  (f (.ordinary (actSlot q)) + p.ticket f) / (scale q * u.L ^ 3)

lemma bill_congr {f f' : Fee D → ℝ} (h : ∀ b, b.Valid targetMenu → f b = f' b) :
    p.bill f = p.bill f' := by
  unfold bill ticket
  rw [h _ (Fee.valid_ordinary (actSlot_mem _))]
  simp_rw [h _ (p.valid _)]

end Plan

lemma monotone_mark (u : Param) (N : ℕ) : Monotone (mark u N) := by
  intro x y h
  exact min_le_min le_rfl (Nat.ceil_mono
    (mul_le_mul_of_nonneg_left h (by have := u.L_pos; positivity)))

lemma measurable_request (u : Param) (N : ℕ) :
    Measurable (request u N) := by
  apply measurable_pi_lambda
  intro i
  exact (monotone_mark u N).measurable.comp (measurable_id'.sub_const _)


lemma integrable_request (u : Param) (N : ℕ) (f : (Fin N → Fin (N+1)) → ℝ)
    {μ : Measure ℝ} [IsFiniteMeasure μ] : Integrable (fun x ↦ f (request u N x)) μ := by
  have h : Integrable f (μ.map (request u N)) := .of_finite
  exact (integrable_map_measure h.1 (measurable_request ..).aemeasurable).mp h

namespace Plan
variable {q : ℚ} (p : Plan u D q)

lemma integrable (f : Fee D → ℝ) : IntegrableOn (fun x ↦ f (p.fee x)) band volume :=
  integrable_request _ _ (fun r ↦ f ((p.ofRequests r).fee p.ok))

lemma ticket_isFee : IsFee p.ticket := by
  let μ := (volume.restrict band).map (request u p.N)
  have e : p.ticket = fun f ↦ ∑ r, μ.real {r} * f ((p.ofRequests r).fee p.ok) := by
    ext f
    have h : Integrable (fun r ↦ f ((p.ofRequests r).fee p.ok)) μ := .of_finite
    exact (integral_map (measurable_request ..).aemeasurable h.1).symm.trans (integral_fintype h)
  rw [e]
  exact IsFee.sum (fun _ _ ↦ (IsFee.proj _).const_mul measureReal_nonneg)

lemma bill_isFee : IsFee p.bill :=
  ((IsFee.proj _).add p.ticket_isFee).div_const (by (set_option backward.isDefEq.respectTransparency false in
                                                     let qq2 := Real.log (Nat.cast (r u))
                                                     let qq3 := HeckeWeil.Money.NormLemma.qp 99 0 * qq2
                                                     let qq4 := HeckeWeil.Money.scale 1 qq3
                                                     let qq5 := HeckeWeil.Money.scale (nat_lit 100) (Real.log (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) * Nat.cast u.t) + HeckeWeil.Money.scale (nat_lit 100) (Real.log (HPow.hPow
                                                       (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.t)))
                                                     let qq6 := HeckeWeil.Money.scale 0 qq2 + qq4 + qq5
                                                     have qq7 := HeckeWeil.Money.payScale 1 100 qq6 (HeckeWeil.Money.scale 100 qq2 + qq4 + qq5) qq2 (@HeckeWeil.Money.payLeft 100 _ _ _ _ (@HeckeWeil.Money.payLeft 100 _ _ _ _
                                                       (@HeckeWeil.Money.payLeaf 0 100 _)))
                                                     have qq8 := HeckeWeil.Money.payScale 1 1 qq6 (HeckeWeil.Money.scale 0 qq2 + HeckeWeil.Money.scale 2 qq3 + qq5) qq3 (@HeckeWeil.Money.payLeft 1 _ _ qq5 qq3
                                                       (@HeckeWeil.Money.payRight 1 qq4 _ _ qq3 (@HeckeWeil.Money.payLeaf 1 1 qq3)))
                                                     have qq9 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulScale 99 0 qq2)
                                                     have qq10 := HeckeWeil.Money.NormLemma.ticomm (Nat.cast u.t) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                     have qq11 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                     have qq12 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.rpLog _ _ _ qq10 qq11)
                                                     have qq13 := HeckeWeil.Money.payLeaf 0 100 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)
                                                     have qq14 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale (nat_lit 100) (Real.log (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0))
                                                       (Nat.cast u.t)))) _ qq13
                                                     have qq15 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq2 + HeckeWeil.Money.scale 2 qq3) _ qq14
                                                     have qq16 := HeckeWeil.Money.payLeaf 100 100 (Real.log (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.t)))
                                                     have qq17 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) _ qq16
                                                     have qq18 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq2 + HeckeWeil.Money.scale 2 qq3) _ qq17
                                                     have qq19 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ qq7 qq8 qq9) (HeckeWeil.Money.payLe _ _ _ _ _ _ qq15 qq18 qq12)
                                                     have qq20 := HeckeWeil.Money.DB.rpPos _ (Nat.cast u.t) (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                     have qq21 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr (Nat.cast u.t))
                                                     have qq22 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) u.t) qq21
                                                     have qq23 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.t) qq22
                                                     have qq24 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast (r u))) qq23
                                                     have qq25 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.Translate.yes _ _ qq24 (r_eq u))
                                                     have qq26 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq18 (@HeckeWeil.Money.payLeft 100 _ _ _ qq2 (@HeckeWeil.Money.payLeft 100 _ _ _ qq2 (@HeckeWeil.Money.payLeaf 0 100 qq2)))
                                                       (HeckeWeil.Money.DB.logPosLe _ _ qq20 qq25)
                                                     let qq28 := qq3 ^ 3
                                                     have qq32 := fun (qq27 : qq28 < 0) => have qq31 := (fun (qq29 : 0 ≤ qq3) => have qq30 := (HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.oddSame qq3 1) qq29 :);
                                                       (HeckeWeil.Money.absurdLe _ _ qq30 qq27 :) :); (HeckeWeil.Money.refuteLe _ _ qq31 :)
                                                     have qq38 := fun (qq33 : qq28 * scale q < 0) (qq34 : 0 ≤ scale q) => have qq37 := (fun (qq35 : 0 ≤ qq28) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNN _ _ qq35 qq34) qq33 :);
                                                       (HeckeWeil.Money.refuteLe _ _ qq37 :)
                                                     have qq39 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq2) (HeckeWeil.Money.NormLemma.qp_nat 99)
                                                     have qq40 := HeckeWeil.Money.NormLemma.ticomm qq2 (HeckeWeil.Money.NormLemma.qp 99 0)
                                                     have qq41 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ qq39 qq40) (HeckeWeil.Money.NormLemma.qp_nat 2)
                                                     have qq42 := HeckeWeil.Money.NormLemma.tr _ _ _ qq41 (HeckeWeil.Money.NormLemma.rpnat qq3 2)
                                                     have qq43 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (qq2 * OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 3)))) _ (HeckeWeil.Money.Translate.rpowN (L u) 3) qq42
                                                     have qq44 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr (scale q)) qq43
                                                     have qq45 := HeckeWeil.Money.NormLemma.tr _ _ _ qq44 (HeckeWeil.Money.NormLemma.ticomm (scale q) qq28)
                                                     have qq46 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr 0) qq45
                                                     have qq49 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 100 qq2) _ (HeckeWeil.Money.payLeaf 1 1 qq3)
                                                     have qq50 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale (nat_lit 0) (Real.log (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) * Nat.cast u.t) + HeckeWeil.Money.scale
                                                       (nat_lit 100) (Real.log (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.t)))) _ qq49
                                                     have qq51 := HeckeWeil.Money.payZero 1 (HeckeWeil.Money.scale (nat_lit 100) qq2 + qq4 + (HeckeWeil.Money.scale (nat_lit 0) (Real.log (HeckeWeil.Money.NormLemma.qp (nat_lit 1)
                                                       (nat_lit 0)) * Nat.cast u.t) + HeckeWeil.Money.scale (nat_lit 100) (Real.log (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.t)))))
                                                     have qq61 := fun (qq53 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq54 : HeckeWeil.Money.scale 10000 (Real.log
                                                       (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have qq56 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _
                                                       (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _
                                                       (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) qq53 :); have qq57 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _
                                                       (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
                                                       (@HeckeWeil.Money.payLeaf 0 48045692 _))) qq54 :); have qq60 := (fun (qq55 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have qq58 := (HeckeWeil.Money.stepTL _ _ _ qq57
                                                       (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) qq55) :);
                                                       (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ qq56 qq58) :) :); (HeckeWeil.Money.refuteLe _ _ qq60 :)
                                                     have qq62 := HeckeWeil.Money.protectCut _ qq61 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                                     have qq63 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                     have qq64 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                                       (@HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                                       (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                                     have qq65 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq64
                                                     have qq66 := HeckeWeil.Money.NormLemma.tr _ _ _ qq65 (@HeckeWeil.Money.NormLemma.ti1' _)
                                                     have qq67 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) qq66
                                                     have qq68 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ qq67) (HeckeWeil.Money.NormLemma.rr (Nat.cast u.t))
                                                     have qq69 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) (HeckeWeil.Money.Translate.yes _ _ qq68 (t_big u))
                                                     have qq70 := HeckeWeil.Money.payZero 100 (HeckeWeil.Money.scale (nat_lit 100) qq2 + qq4 + (HeckeWeil.Money.scale (nat_lit 0) (Real.log (HeckeWeil.Money.NormLemma.qp (nat_lit 1)
                                                       (nat_lit 0)) * Nat.cast u.t) + HeckeWeil.Money.scale (nat_lit 100) (Real.log (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.t)))))
                                                     have qq71 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 100 qq2 + qq4) _ qq14
                                                     have qq72 := HeckeWeil.Money.payLt _ _ _ _ _ _ qq70 qq71 (HeckeWeil.Money.DB.mulPP _ _ qq62 qq69)
                                                     have qq75 := fun (qq1 : (¬0 ≤ scale q * L u ^ 3 :)) => have qq47 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ qq46 qq1) :);
                                                       have qq48 := (HeckeWeil.Money.protectCut _ qq38 qq47 (HeckeWeil.Money.relax _ _ (scale_pos q)) :); have qq52 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq50 qq51
                                                       (HeckeWeil.Money.protectCut _ qq32 qq48) :); have qq73 := (HeckeWeil.Money.stepLT _ _ _ qq26 (HeckeWeil.Money.stepTT _ _ _ qq52 qq72) :);
                                                       (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq19 qq73) :)
                                                     exact Classical.byContradiction qq75))
lemma pieces_le {f : Fee D → ℝ} (hf : 0 ≤ f) (h : p.bill f ≤ 21) :
    f (.ordinary (actSlot q)) ≤ scale q * u.L ^ 4 ∧ p.ticket f ≤ scale q * u.L ^ 4 := by
  have h₁ : 0 ≤ f (.ordinary (actSlot q)) := hf _
  have h₂ : 0 ≤ p.ticket f := p.ticket_isFee.nonneg hf
  rw [bill, div_le_iff₀ (by (set_option backward.isDefEq.respectTransparency false in
                             let qq2 := Real.log (Nat.cast (r u))
                             let qq3 := HeckeWeil.Money.NormLemma.qp 99 0 * qq2
                             let qq4 := HeckeWeil.Money.scale 1 qq3
                             let qq5 := HeckeWeil.Money.scale (nat_lit 100) (Real.log (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) * Nat.cast u.t) + HeckeWeil.Money.scale (nat_lit 100) (Real.log (HPow.hPow (β := ℝ)
                               (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.t)))
                             let qq6 := HeckeWeil.Money.scale 0 qq2 + qq4 + qq5
                             have qq7 := HeckeWeil.Money.payScale 1 100 qq6 (HeckeWeil.Money.scale 100 qq2 + qq4 + qq5) qq2 (@HeckeWeil.Money.payLeft 100 _ _ _ _ (@HeckeWeil.Money.payLeft 100 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 100 _)))
                             have qq8 := HeckeWeil.Money.payScale 1 1 qq6 (HeckeWeil.Money.scale 0 qq2 + HeckeWeil.Money.scale 2 qq3 + qq5) qq3 (@HeckeWeil.Money.payLeft 1 _ _ qq5 qq3 (@HeckeWeil.Money.payRight 1 qq4 _ _ qq3
                               (@HeckeWeil.Money.payLeaf 1 1 qq3)))
                             have qq9 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulScale 99 0 qq2)
                             have qq10 := HeckeWeil.Money.NormLemma.ticomm (Nat.cast u.t) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                             have qq11 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                             have qq12 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.rpLog _ _ _ qq10 qq11)
                             have qq13 := HeckeWeil.Money.payLeaf 0 100 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)
                             have qq14 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale (nat_lit 100) (Real.log (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.t)))) _ qq13
                             have qq15 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq2 + HeckeWeil.Money.scale 2 qq3) _ qq14
                             have qq16 := HeckeWeil.Money.payLeaf 100 100 (Real.log (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.t)))
                             have qq17 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) _ qq16
                             have qq18 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq2 + HeckeWeil.Money.scale 2 qq3) _ qq17
                             have qq19 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ qq7 qq8 qq9) (HeckeWeil.Money.payLe _ _ _ _ _ _ qq15 qq18 qq12)
                             have qq20 := HeckeWeil.Money.DB.rpPos _ (Nat.cast u.t) (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                             have qq21 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr (Nat.cast u.t))
                             have qq22 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) u.t) qq21
                             have qq23 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.t) qq22
                             have qq24 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast (r u))) qq23
                             have qq25 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.Translate.yes _ _ qq24 (r_eq u))
                             have qq26 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq18 (@HeckeWeil.Money.payLeft 100 _ _ _ qq2 (@HeckeWeil.Money.payLeft 100 _ _ _ qq2 (@HeckeWeil.Money.payLeaf 0 100 qq2)))
                               (HeckeWeil.Money.DB.logPosLe _ _ qq20 qq25)
                             let qq28 := qq3 ^ 3
                             have qq32 := fun (qq27 : qq28 ≤ 0) => have qq31 := (fun (qq29 : 0 < qq3) => have qq30 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.oddSame qq3 1) qq29 :); (HeckeWeil.Money.absurdLt _ _ qq30 qq27 :) :);
                               (HeckeWeil.Money.refuteLt _ _ qq31 :)
                             have qq38 := fun (qq33 : qq28 * scale q ≤ 0) (qq34 : 0 < scale q) => have qq37 := (fun (qq35 : 0 < qq28) => HeckeWeil.Money.absurdLt _ _ (HeckeWeil.Money.DB.mulPP _ _ qq35 qq34) qq33 :);
                               (HeckeWeil.Money.refuteLt _ _ qq37 :)
                             have qq39 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq2) (HeckeWeil.Money.NormLemma.qp_nat 99)
                             have qq40 := HeckeWeil.Money.NormLemma.ticomm qq2 (HeckeWeil.Money.NormLemma.qp 99 0)
                             have qq41 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ qq39 qq40) (HeckeWeil.Money.NormLemma.qp_nat 2)
                             have qq42 := HeckeWeil.Money.NormLemma.tr _ _ _ qq41 (HeckeWeil.Money.NormLemma.rpnat qq3 2)
                             have qq43 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (qq2 * OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 3)))) _ (HeckeWeil.Money.Translate.rpowN (L u) 3) qq42
                             have qq44 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr (scale q)) qq43
                             have qq45 := HeckeWeil.Money.NormLemma.tr _ _ _ qq44 (HeckeWeil.Money.NormLemma.ticomm (scale q) qq28)
                             have qq46 := HeckeWeil.Money.Translate.r_lt _ _ _ _ (HeckeWeil.Money.NormLemma.rr 0) qq45
                             have qq49 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 100 qq2) _ (HeckeWeil.Money.payLeaf 1 1 qq3)
                             have qq50 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale (nat_lit 0) (Real.log (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) * Nat.cast u.t) + HeckeWeil.Money.scale (nat_lit 100) (Real.log
                               (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.t)))) _ qq49
                             have qq51 := HeckeWeil.Money.payZero 1 (HeckeWeil.Money.scale (nat_lit 100) qq2 + qq4 + (HeckeWeil.Money.scale (nat_lit 0) (Real.log (HeckeWeil.Money.NormLemma.qp (nat_lit 1)
                               (nat_lit 0)) * Nat.cast u.t) + HeckeWeil.Money.scale (nat_lit 100) (Real.log (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.t)))))
                             have qq61 := fun (qq53 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq54 : HeckeWeil.Money.scale 10000 (Real.log
                               (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have qq56 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
                               (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) qq53 :);
                               have qq57 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _)))
                               (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) qq54 :); have qq60 := (fun (qq55 : Real.log
                               (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have qq58 := (HeckeWeil.Money.stepTL _ _ _ qq57 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _
                               (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) qq55) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ qq56 qq58) :) :); (HeckeWeil.Money.refuteLe _ _ qq60 :)
                             have qq62 := HeckeWeil.Money.protectCut _ qq61 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                             have qq63 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                             have qq64 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
                               (HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                               (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                             have qq65 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq64
                             have qq66 := HeckeWeil.Money.NormLemma.tr _ _ _ qq65 (@HeckeWeil.Money.NormLemma.ti1' _)
                             have qq67 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) qq66
                             have qq68 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ qq67) (HeckeWeil.Money.NormLemma.rr (Nat.cast u.t))
                             have qq69 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) (HeckeWeil.Money.Translate.yes _ _ qq68 (t_big u))
                             have qq70 := HeckeWeil.Money.payZero 100 (HeckeWeil.Money.scale (nat_lit 100) qq2 + qq4 + (HeckeWeil.Money.scale (nat_lit 0) (Real.log (HeckeWeil.Money.NormLemma.qp (nat_lit 1)
                               (nat_lit 0)) * Nat.cast u.t) + HeckeWeil.Money.scale (nat_lit 100) (Real.log (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.t)))))
                             have qq71 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 100 qq2 + qq4) _ qq14
                             have qq72 := HeckeWeil.Money.payLt _ _ _ _ _ _ qq70 qq71 (HeckeWeil.Money.DB.mulPP _ _ qq62 qq69)
                             have qq75 := fun (qq1 : (¬0 < scale q * L u ^ 3 :)) => have qq47 := (HeckeWeil.Money.refuteLt _ _ (HeckeWeil.Money.Translate.no _ _ qq46 qq1) :); have qq48 := (HeckeWeil.Money.protectCut _ qq38 qq47
                               (scale_pos q) :); have qq52 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq50 qq51 (HeckeWeil.Money.protectCut _ qq32 qq48) :); have qq73 := (HeckeWeil.Money.stepLT _ _ _ qq26
                               (HeckeWeil.Money.stepLT _ _ _ qq52 qq72) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq19 qq73) :)
                             exact Classical.byContradiction qq75))] at h
  have h' : 21 * (scale q * u.L ^ 3) ≤ scale q * u.L ^ 4 := by (set_option backward.isDefEq.respectTransparency false in
                                                                have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 19)
                                                                let qq3 := scale q
                                                                let qq4 := Real.log (Nat.cast (r u))
                                                                let qq5 := HeckeWeil.Money.scale 4096000 (Real.log qq4)
                                                                let qq6 := HeckeWeil.Money.scale 8192000 (Real.log 1) + qq5
                                                                let qq7 := HeckeWeil.Money.scale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007166143000 (Real.log
                                                                  (HeckeWeil.Money.NormLemma.qp 1 0)) + qq6
                                                                let qq8 := HeckeWeil.Money.scale 283934720000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004948706276 1 + HeckeWeil.Money.scale 4096000
                                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq7
                                                                let qq9 := HeckeWeil.Money.NormLemma.qp 99 0 * qq4
                                                                let qq10 := qq9 ^ 4
                                                                let qq11 := Real.log qq10
                                                                let qq12 := HeckeWeil.Money.scale 4096000 qq11
                                                                let qq13 := Real.log (qq10 * qq3)
                                                                let qq14 := HeckeWeil.Money.scale 4096000 qq13
                                                                let qq15 := qq14 + HeckeWeil.Money.scale 4096000 (Real.log qq3)
                                                                let qq16 := qq12 + qq15
                                                                let qq17 := Real.log qq9
                                                                have qq18 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 0 16384000 qq17)
                                                                have qq19 := HeckeWeil.Money.payRight _ _ _ qq8 _ (HeckeWeil.Money.payLeft _ _ _ qq16 _ qq18)
                                                                let qq20 := qq9 ^ 3
                                                                let qq21 := Real.log qq20
                                                                let qq22 := qq20 * qq3
                                                                let qq23 := HeckeWeil.Money.scale 4096000 (Real.log qq22)
                                                                let qq24 := HeckeWeil.Money.scale 4096000 qq21 + qq23
                                                                let qq25 := HeckeWeil.Money.NormLemma.qp 20 0 * qq22
                                                                let qq26 := Real.log qq25
                                                                let qq27 := HeckeWeil.Money.scale 4096000 qq26
                                                                let qq28 := qq27 + (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) + HeckeWeil.Money.scale 4096000 (Real.log (Real.log
                                                                  (HeckeWeil.Money.NormLemma.qp 1 0))))
                                                                let qq29 : ℝ := Nat.cast u.t
                                                                let qq30 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * qq29
                                                                let qq31 := HeckeWeil.Money.scale 4096000 (Real.log qq30)
                                                                let qq32 := Real.log qq29
                                                                let qq33 := qq31 + HeckeWeil.Money.scale 4096000 qq32
                                                                let qq34 := qq33 + (HeckeWeil.Money.scale 4096000 (Real.log (Real.exp
                                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 4096000
                                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
                                                                let qq35 := qq24 + qq28 + qq34
                                                                let qq36 := HeckeWeil.Money.scale 0 qq17 + HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
                                                                let qq37 := HeckeWeil.Money.scale 16384000 qq17 + HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
                                                                let qq38 := qq37 + qq16
                                                                let qq39 := qq8 + qq38 + qq35
                                                                have qq40 := HeckeWeil.Money.payScale 4096000 4 (qq8 + (qq36 + qq16) + qq35) qq39 qq17 (HeckeWeil.Money.payLeft _ _ _ qq35 _ qq19)
                                                                have qq41 := HeckeWeil.Money.payRight _ _ _ qq8 _ (@HeckeWeil.Money.payRight 4096000 qq16 _ qq36 qq11 (@HeckeWeil.Money.payLeft 4096000 qq12 _ qq15 qq11
                                                                  (@HeckeWeil.Money.payLeaf 4096000 4096000 qq11)))
                                                                have qq42 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq40 (HeckeWeil.Money.payLeft _ _ _ qq35 _ qq41) (@HeckeWeil.Money.flipEq qq11 _ (@HeckeWeil.Money.DB.powLog qq9 4))
                                                                have qq43 := HeckeWeil.Money.payLeft _ _ _ qq34 _ (@HeckeWeil.Money.payLeft 4096000 _ qq24 qq28 qq21 (@HeckeWeil.Money.payLeft 4096000 _ _ qq23 qq21
                                                                  (@HeckeWeil.Money.payLeaf 0 4096000 qq21)))
                                                                let qq44 := HeckeWeil.Money.scale 8192000 qq11
                                                                let qq45 := qq44 + qq15
                                                                let qq46 := qq8 + (qq36 + qq45)
                                                                have qq47 := HeckeWeil.Money.payRight _ _ _ qq8 _ (@HeckeWeil.Money.payLeft 12288000 qq36 _ qq45 qq17 (@HeckeWeil.Money.payLeft 12288000 _ _ _ qq17
                                                                  (@HeckeWeil.Money.payLeaf 0 12288000 qq17)))
                                                                let qq48 := HeckeWeil.Money.scale 0 qq21 + qq23
                                                                let qq49 := qq48 + qq28
                                                                let qq50 := qq49 + qq34
                                                                let qq51 := HeckeWeil.Money.scale 12288000 qq17
                                                                let qq52 := qq51 + HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq45
                                                                let qq53 := qq8 + qq52 + qq50
                                                                have qq54 := HeckeWeil.Money.payScale 4096000 3 (qq46 + qq50) qq53 qq17 (HeckeWeil.Money.payLeft _ _ _ qq50 _ qq47)
                                                                have qq55 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq46 _ qq43) qq54 (@HeckeWeil.Money.weakenEq qq21 _ (@HeckeWeil.Money.DB.powLog qq9 3))
                                                                have qq56 := HeckeWeil.Money.payLeaf 283893760000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004948706276 40960000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
                                                                have qq57 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4096000
                                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq56
                                                                have qq58 := HeckeWeil.Money.payLeft _ _ _ qq52 _ (HeckeWeil.Money.payLeft _ _ _ qq7 _ qq57)
                                                                let qq59 := HeckeWeil.Money.scale 283893760000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004948706276 1 + HeckeWeil.Money.scale 4096000
                                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq7 + qq52
                                                                let qq60 := qq59 + qq50
                                                                have qq61 := HeckeWeil.Money.payScale 4096000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 qq60 qq53 1
                                                                  (HeckeWeil.Money.payLeft _ _ _ qq50 _ qq58)
                                                                have qq62 := HeckeWeil.Money.payLeaf 4096000 4096000
                                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                                have qq63 := HeckeWeil.Money.payRight _ _ _
                                                                  (HeckeWeil.Money.scale 283893760000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004948706276 1) _ qq62
                                                                have qq64 := HeckeWeil.Money.payLeft _ _ _ qq52 _ (HeckeWeil.Money.payLeft _ _ _ qq7 _ qq63)
                                                                have qq65 := HeckeWeil.Money.payScale 4096000 1 qq60
                                                                  (HeckeWeil.Money.scale 283893760000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004948706276 1 + HeckeWeil.Money.scale 8192000
                                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq7 + qq52 + qq50)
                                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                                  (HeckeWeil.Money.payLeft _ _ _ qq50 _ qq64)
                                                                have qq66 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq61 qq65 (@HeckeWeil.Money.flipEq _ _
                                                                  (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
                                                                have qq67 := HeckeWeil.Money.payLeaf 4096000 4096000 (Real.log (Real.exp
                                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                                have qq68 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 4096000 (Real.log
                                                                  (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq67
                                                                have qq69 := HeckeWeil.Money.payRight _ _ _ qq49 _ (HeckeWeil.Money.payRight _ _ _ qq33 _ qq68)
                                                                have qq70 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq50 _ qq64) (HeckeWeil.Money.payRight _ _ _ qq59 _ qq69) (@HeckeWeil.Money.flipEq _ _
                                                                  (@Real.log_exp _))
                                                                have qq71 := HeckeWeil.Money.payLeaf 8192000 8192000 (Real.log 1)
                                                                have qq72 := HeckeWeil.Money.payRight _ _ _
                                                                  (HeckeWeil.Money.scale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007166143000 (Real.log
                                                                  (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ qq5 _ qq71)
                                                                have qq73 := HeckeWeil.Money.payRight _ _ _
                                                                  (HeckeWeil.Money.scale 283893760000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004948706276 1 + HeckeWeil.Money.scale 4096000
                                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq72
                                                                have qq74 := HeckeWeil.Money.payLeft _ _ _ (qq49 + (qq33 + (HeckeWeil.Money.scale 8192000 (Real.log (Real.exp
                                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 4096000
                                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) _ (HeckeWeil.Money.payLeft _ _ _ qq52 _ qq73)
                                                                have qq75 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 8192000 _) qq74 (HeckeWeil.Money.flipEq _ _ Real.log_one)
                                                                have qq76 := HeckeWeil.Money.stepLL _ _ _ qq66 (HeckeWeil.Money.stepLL _ _ _ qq70 qq75)
                                                                have qq77 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq42 qq55) qq76
                                                                have qq78 := HeckeWeil.Money.payLeaf 0 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                                                have qq79 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq78
                                                                have qq80 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8192000 (Real.log (Real.exp
                                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq79
                                                                have qq81 := HeckeWeil.Money.payRight _ _ _ qq49 _ (HeckeWeil.Money.payRight _ _ _ qq33 _ qq80)
                                                                let qq82 := HeckeWeil.Money.scale 283893760000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004948706276 1 + HeckeWeil.Money.scale 4096000
                                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007166143000
                                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 16384000 (Real.log 1) + qq5))
                                                                let qq83 := qq82 + qq52
                                                                let qq84 := qq49 + (qq33 + (HeckeWeil.Money.scale 8192000 (Real.log (Real.exp
                                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
                                                                  (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                                                have qq85 := HeckeWeil.Money.payScale 4096000 1 (qq83 + qq84) (qq83 + (qq49 + (qq33 + (HeckeWeil.Money.scale 8192000 (Real.log (Real.exp
                                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 4096000
                                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                                                  (HeckeWeil.Money.payRight _ _ _ qq83 _ qq81)
                                                                have qq86 := HeckeWeil.Money.payLeaf 0 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                                                                have qq87 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ qq86
                                                                have qq88 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8192000 (Real.log (Real.exp
                                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq87
                                                                have qq89 := HeckeWeil.Money.payRight _ _ _ qq49 _ (HeckeWeil.Money.payRight _ _ _ qq33 _ qq88)
                                                                have qq90 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq85 (HeckeWeil.Money.payRight _ _ _ qq83 _ qq89)
                                                                have qq91 := HeckeWeil.Money.payLeaf 4096000 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
                                                                have qq92 := HeckeWeil.Money.payLeft _ _ _ qq45 _ (HeckeWeil.Money.payRight _ _ _ qq51 _ qq91)
                                                                have qq93 := HeckeWeil.Money.payLeft _ _ _ qq84 _ (HeckeWeil.Money.payRight _ _ _ qq82 _ qq92)
                                                                have qq94 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq90 qq93 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl))
                                                                let qq95 := qq51 + HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
                                                                let qq96 := qq95 + qq45
                                                                have qq97 := HeckeWeil.Money.payLeaf 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007157951000 8192000 (Real.log
                                                                  (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                let qq98 := HeckeWeil.Money.scale 12288000 (Real.log 1) + qq5
                                                                have qq99 := HeckeWeil.Money.payRight _ _ _
                                                                  (HeckeWeil.Money.scale 283893760000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004948706276 1 + HeckeWeil.Money.scale 4096000
                                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _
                                                                  (HeckeWeil.Money.payLeft _ _ _ qq98 _ qq97)
                                                                have qq100 := HeckeWeil.Money.payLeft _ _ _ qq84 _ (HeckeWeil.Money.payLeft _ _ _ qq96 _ qq99)
                                                                let qq101 := HeckeWeil.Money.scale 283893760000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004948706276 1 + HeckeWeil.Money.scale 4096000
                                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007157951000
                                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq98)
                                                                let qq102 := qq101 + qq96
                                                                have qq103 := HeckeWeil.Money.payScale 4096000 2 (qq102 + qq84)
                                                                  (HeckeWeil.Money.scale 283893760000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004948706276 1 + HeckeWeil.Money.scale 4096000
                                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007166143000
                                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq98) + qq96 + qq84) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq100
                                                                have qq104 := HeckeWeil.Money.payLeaf 12288000 4096000 (Real.log 1)
                                                                have qq105 := HeckeWeil.Money.payRight _ _ _
                                                                  (HeckeWeil.Money.scale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007166143000 (Real.log
                                                                  (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ qq5 _ qq104)
                                                                have qq106 := HeckeWeil.Money.payRight _ _ _
                                                                  (HeckeWeil.Money.scale 283893760000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004948706276 1 + HeckeWeil.Money.scale 4096000
                                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq105
                                                                have qq107 := HeckeWeil.Money.payLeft _ _ _ qq84 _ (HeckeWeil.Money.payLeft _ _ _ qq96 _ qq106)
                                                                have qq108 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ qq86
                                                                have qq109 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8192000 (Real.log (Real.exp
                                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq108
                                                                have qq110 := HeckeWeil.Money.payRight _ _ _ qq49 _ (HeckeWeil.Money.payRight _ _ _ qq33 _ qq109)
                                                                have qq111 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq103 qq107) (HeckeWeil.Money.payRight _ _ _ qq102 _ qq110) (@HeckeWeil.Money.flipEq _ _
                                                                  (@HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl))
                                                                let qq112 := qq33 + (HeckeWeil.Money.scale 8192000 (Real.log (Real.exp
                                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
                                                                  (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
                                                                have qq113 := HeckeWeil.Money.payLeft _ _ _ qq112 _ (@HeckeWeil.Money.payRight 4096000 _ qq28 qq48 qq26 (@HeckeWeil.Money.payLeft 4096000 _ qq27 _ qq26
                                                                  (@HeckeWeil.Money.payLeaf 0 4096000 qq26)))
                                                                have qq114 := HeckeWeil.Money.payLeaf 4096000 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 20 0))
                                                                have qq115 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4096000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq114
                                                                let qq116 := HeckeWeil.Money.scale 0 qq26
                                                                have qq117 := HeckeWeil.Money.payRight _ _ _ qq48 _ (HeckeWeil.Money.payRight _ _ _ qq116 _ qq115)
                                                                have qq118 := HeckeWeil.Money.payRight _ _ _ qq102 _ (HeckeWeil.Money.payLeft _ _ _ qq112 _ qq117)
                                                                have qq119 := HeckeWeil.Money.payLeaf 4096000 4096000 (Real.log qq22)
                                                                have qq120 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq21) _ qq119
                                                                have qq121 := HeckeWeil.Money.payLeft _ _ _ (qq116 + (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) + HeckeWeil.Money.scale 4096000 (Real.log
                                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))) _ qq120
                                                                have qq122 := HeckeWeil.Money.payRight _ _ _ qq102 _ (HeckeWeil.Money.payLeft _ _ _ qq112 _ qq121)
                                                                have qq123 := HeckeWeil.Money.DB.mulNN _ _ (HeckeWeil.Money.DB.evenNN qq9 2) (HeckeWeil.Money.relax _ _ (scale_pos q))
                                                                have qq124 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq4) (HeckeWeil.Money.NormLemma.qp_nat 99)
                                                                have qq125 := HeckeWeil.Money.NormLemma.ticomm qq4 (HeckeWeil.Money.NormLemma.qp 99 0)
                                                                have qq126 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ qq124 qq125) (HeckeWeil.Money.NormLemma.qp_nat 2)
                                                                have qq127 := HeckeWeil.Money.NormLemma.tr _ _ _ qq126 (HeckeWeil.Money.NormLemma.rpnat qq9 2)
                                                                have qq128 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (qq4 * OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 3)))) _ (HeckeWeil.Money.Translate.rpowN
                                                                  (L u) 3) qq127
                                                                have qq129 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq3) qq128
                                                                have qq130 := HeckeWeil.Money.NormLemma.tr _ _ _ qq129 (HeckeWeil.Money.NormLemma.ticomm qq3 qq20)
                                                                have qq131 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 20) qq130
                                                                have qq132 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (qq4 * OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 4)))) _ (HeckeWeil.Money.Translate.rpowN
                                                                  (L u) 4) (@HeckeWeil.Money.NormLemma.tr _ _ qq10 (@HeckeWeil.Money.NormLemma.co₂ _ _ qq9 _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ qq124 qq125)
                                                                  (@HeckeWeil.Money.NormLemma.qp_nat 3)) (@HeckeWeil.Money.NormLemma.rpnat qq9 3))
                                                                have qq133 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq3) qq132
                                                                have qq134 := HeckeWeil.Money.NormLemma.tr _ _ _ qq133 (HeckeWeil.Money.NormLemma.ticomm qq3 qq10)
                                                                have qq135 := HeckeWeil.Money.Translate.r_le _ _ _ _ qq131 qq134
                                                                have qq139 := HeckeWeil.Money.payLeft _ _ _ (qq116 + (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) + HeckeWeil.Money.scale 4096000 (Real.log
                                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))) _ (@HeckeWeil.Money.payLeft 4096000 _ _ qq23 qq21 (@HeckeWeil.Money.payLeaf 0 4096000 qq21))
                                                                have qq140 := HeckeWeil.Money.payRight _ _ _ qq102 _ (HeckeWeil.Money.payLeft _ _ _ qq112 _ qq139)
                                                                have qq141 := HeckeWeil.Money.payRight _ _ _ qq95 _ (@HeckeWeil.Money.payRight 4096000 qq15 _ qq44 _ (@HeckeWeil.Money.payRight 4096000 _ _ qq14 _
                                                                  (@HeckeWeil.Money.payLeaf 4096000 4096000 _)))
                                                                let qq142 := qq24 + (qq116 + (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) + HeckeWeil.Money.scale 4096000 (Real.log (Real.log
                                                                  (HeckeWeil.Money.NormLemma.qp 1 0)))))
                                                                let qq143 := qq142 + qq112
                                                                have qq144 := HeckeWeil.Money.payLeft _ _ _ qq143 _ (HeckeWeil.Money.payRight _ _ _ qq101 _ qq141)
                                                                have qq149 := fun (qq145 : 0 < qq25) => have qq148 := (fun (qq146 : qq22 ≤ 0) => have qq147 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 20 0 qq22) qq146 :);
                                                                  (HeckeWeil.Money.absurdLe _ _ qq147 qq145 :) :); (HeckeWeil.Money.refuteLe _ _ qq148 :)
                                                                have qq153 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 12288000 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 0 4096000 (Real.log qq4))
                                                                have qq154 := HeckeWeil.Money.payRight _ _ _
                                                                  (HeckeWeil.Money.scale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007157951000 (Real.log
                                                                  (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq153
                                                                have qq155 := HeckeWeil.Money.payRight _ _ _
                                                                  (HeckeWeil.Money.scale 283893760000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004948706276 1 + HeckeWeil.Money.scale 4096000
                                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq154
                                                                have qq156 := HeckeWeil.Money.payLeft _ _ _ (qq95 + (qq44 + (qq14 + HeckeWeil.Money.scale 8192000 (Real.log qq3)))) _ qq155
                                                                have qq157 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 4096000 _ _ qq143 _ (@HeckeWeil.Money.payRight 4096000 _ _ _ _
                                                                  (@HeckeWeil.Money.payLeft 4096000 _ qq95 _ _ (HeckeWeil.Money.payRight _ _ _ qq51 _ qq91)))) (HeckeWeil.Money.payLeft _ _ _ qq143 _ qq156)
                                                                let qq158 := HeckeWeil.Money.scale 12288000 (Real.log 1) + HeckeWeil.Money.scale 0 (Real.log qq4)
                                                                let qq159 := HeckeWeil.Money.scale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007157951000 (Real.log
                                                                  (HeckeWeil.Money.NormLemma.qp 1 0)) + qq158
                                                                let qq160 := HeckeWeil.Money.scale 283893760000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004948706276 1 + HeckeWeil.Money.scale 4096000
                                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq159
                                                                have qq161 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 12288000 4096000 qq17)
                                                                have qq162 := HeckeWeil.Money.payLeft _ _ _ (qq44 + (qq14 + HeckeWeil.Money.scale 8192000 (Real.log qq3))) _ qq161
                                                                have qq163 := HeckeWeil.Money.payLeft _ _ _ qq143 _ (HeckeWeil.Money.payRight _ _ _ qq160 _ qq162)
                                                                have qq168 := fun (qq164 : 0 < qq20) => have qq167 := (fun (qq165 : qq9 ≤ 0) => have qq166 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.oddSame qq9 1) qq165 :);
                                                                  (HeckeWeil.Money.absurdLe _ _ qq166 qq164 :) :); (HeckeWeil.Money.refuteLe _ _ qq167 :)
                                                                have qq174 := fun (qq169 : 0 < qq22) (qq170 : 0 ≤ qq3) => have qq173 := (fun (qq171 : qq20 ≤ 0) => HeckeWeil.Money.absurdLe _ _
                                                                  (HeckeWeil.Money.DB.mulBN _ _ qq171 qq170) qq169 :); (HeckeWeil.Money.refuteLe _ _ qq173 :)
                                                                have qq180 := HeckeWeil.Money.payLeft _ _ _ qq15 _ (HeckeWeil.Money.payLeaf 4096000 4096000 qq11)
                                                                have qq181 := HeckeWeil.Money.payRight _ _ _ qq160 _ (HeckeWeil.Money.payRight _ _ _ qq37 _ qq180)
                                                                have qq182 := HeckeWeil.Money.payRight _ _ _ qq37 _ (@HeckeWeil.Money.payRight 4096000 qq15 _ qq44 _ (@HeckeWeil.Money.payRight 4096000 _ _ qq14 _
                                                                  (@HeckeWeil.Money.payLeaf 4096000 4096000 _)))
                                                                have qq183 := HeckeWeil.Money.payLeft _ _ _ qq143 _ (HeckeWeil.Money.payRight _ _ _ qq160 _ qq182)
                                                                have qq184 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq143 _ qq181) qq183
                                                                have qq185 := HeckeWeil.Money.payRight _ _ _ qq37 _ (@HeckeWeil.Money.payRight 4096000 qq15 _ qq12 qq13 (@HeckeWeil.Money.payLeft 4096000 qq14 _ _ qq13
                                                                  (@HeckeWeil.Money.payLeaf 4096000 4096000 qq13)))
                                                                have qq186 := HeckeWeil.Money.payLeft _ _ _ qq143 _ (HeckeWeil.Money.payRight _ _ _ qq160 _ qq185)
                                                                have qq190 := HeckeWeil.Money.payLeaf 0 4096000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                                have qq191 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 20 0))) _ qq190
                                                                have qq192 := HeckeWeil.Money.payRight _ _ _ qq24 _ (HeckeWeil.Money.payRight _ _ _ qq116 _ qq191)
                                                                have qq193 := HeckeWeil.Money.payLeft _ _ _ (qq31 + HeckeWeil.Money.scale 0 qq32 + (HeckeWeil.Money.scale 8192000 (Real.log (Real.exp
                                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
                                                                  (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ qq192
                                                                let qq194 := qq37 + (qq12 + (HeckeWeil.Money.scale 8192000 qq13 + HeckeWeil.Money.scale 4096000 (Real.log qq3)))
                                                                let qq195 := qq160 + qq194
                                                                have qq196 := HeckeWeil.Money.payRight _ _ _ qq31 _ (HeckeWeil.Money.payLeaf 0 4096000 qq32)
                                                                have qq197 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8192000 (Real.log (Real.exp
                                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
                                                                  (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ qq196
                                                                have qq198 := HeckeWeil.Money.payRight _ _ _ qq195 _ (HeckeWeil.Money.payRight _ _ _ qq142 _ qq197)
                                                                have qq199 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq195 _ qq193) qq198
                                                                let qq200 := qq24 + (qq116 + (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) + HeckeWeil.Money.scale 0 (Real.log (Real.log
                                                                  (HeckeWeil.Money.NormLemma.qp 1 0)))))
                                                                have qq201 := HeckeWeil.Money.payLeaf 4096000 4096000 (Real.log qq30)
                                                                have qq202 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq32) _ qq201
                                                                have qq203 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8192000 (Real.log (Real.exp
                                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
                                                                  (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ qq202
                                                                have qq204 := HeckeWeil.Money.payRight _ _ _ qq195 _ (HeckeWeil.Money.payRight _ _ _ qq200 _ qq203)
                                                                let qq206 := HeckeWeil.Money.scale 1 qq9
                                                                let qq207 := HeckeWeil.Money.scale 100 qq4
                                                                let qq209 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ qq29)
                                                                let qq213 := HeckeWeil.Money.scale 0 qq9
                                                                let qq214 := HeckeWeil.Money.scale 100 qq30 + HeckeWeil.Money.scale 100 qq209
                                                                let qq215 := qq207 + qq213 + qq214
                                                                have qq216 := HeckeWeil.Money.payScale 1 1 qq215 (qq207 + qq206 + qq214) qq9 (@HeckeWeil.Money.payLeft 1 _ _ _ qq9 (@HeckeWeil.Money.payRight 1 _ qq206 qq207 qq9
                                                                  (@HeckeWeil.Money.payLeaf 0 1 qq9)))
                                                                have qq217 := HeckeWeil.Money.payScale 1 100 qq215 (HeckeWeil.Money.scale 200 qq4 + qq213 + qq214) qq4 (@HeckeWeil.Money.payLeft 100 _ _ qq214 qq4
                                                                  (@HeckeWeil.Money.payLeft 100 qq207 _ qq213 qq4 (@HeckeWeil.Money.payLeaf 100 100 qq4)))
                                                                have qq219 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 100 qq30) _ (HeckeWeil.Money.payLeaf 0 100 qq209)
                                                                have qq220 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 qq4 + qq213) _ qq219
                                                                have qq221 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq209) _ (HeckeWeil.Money.payLeaf 100 100 qq30)
                                                                have qq222 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 qq4 + qq213) _ qq221
                                                                have qq224 := HeckeWeil.Money.payZero 1 (HeckeWeil.Money.scale 200 qq4 + qq213 + (HeckeWeil.Money.scale 200 qq30 + HeckeWeil.Money.scale 0 qq209))
                                                                have qq225 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 qq4) _ (HeckeWeil.Money.payLeaf 0 1 qq9)
                                                                have qq226 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 200 qq30 + HeckeWeil.Money.scale 0 qq209) _ qq225
                                                                have qq232 := fun (qq205 : qq206 = qq207) (qq208 : qq209 = qq30) (qq210 : 0 < qq9) (qq211 : qq4 ≤ qq209) => have qq218 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq216 qq217
                                                                  (HeckeWeil.Money.weakenEq _ _ qq205) :); have qq223 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq220 qq222 (HeckeWeil.Money.weakenEq _ _ qq208) :);
                                                                  have qq227 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq224 qq226 qq210 :); have qq228 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 100 _ _ _ qq4
                                                                  (@HeckeWeil.Money.payLeft 100 qq207 _ qq206 qq4 (@HeckeWeil.Money.payLeaf 100 100 qq4))) (@HeckeWeil.Money.payRight 100 _ qq214 _ qq209 qq219) qq211 :); have qq231 := (fun
                                                                  (qq212 : qq30 ≤ 0) => have qq229 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 100 _ _ _ qq30 _ (@HeckeWeil.Money.payRight 100 _ _ _ qq30 qq221)
                                                                  (@HeckeWeil.Money.payZero 100 _) qq212) qq228 :); have qq230 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq218 qq223)
                                                                  (HeckeWeil.Money.stepTL _ _ _ qq227 qq229) :); (HeckeWeil.Money.crash _ qq230 :) :); (HeckeWeil.Money.refuteLe _ _ qq231 :)
                                                                have qq233 := HeckeWeil.Money.NormLemma.ticomm qq29 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                have qq234 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                                have qq235 := HeckeWeil.Money.DB.rpPos _ qq29 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                                have qq236 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr qq29)
                                                                have qq237 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) u.t) qq236
                                                                have qq238 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.t) qq237
                                                                have qq239 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast (r u))) qq238
                                                                have qq240 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.Translate.yes _ _ qq239 (r_eq u))
                                                                have qq241 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.Translate.yes _ _ qq239 (r_eq u))
                                                                have qq242 := HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.stepTL _ _ _ qq235 qq240) qq241
                                                                have qq246 := HeckeWeil.Money.payLeaf 0 283893760000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004948706276 1
                                                                have qq247 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4096000
                                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq246
                                                                have qq248 := HeckeWeil.Money.payLeft _ _ _ qq194 _ (HeckeWeil.Money.payLeft _ _ _ qq159 _ qq247)
                                                                let qq249 := HeckeWeil.Money.scale 8192000 (Real.log qq30)
                                                                let qq250 := qq249 + HeckeWeil.Money.scale 0 qq32
                                                                let qq251 := qq200 + (qq250 + (HeckeWeil.Money.scale 8192000 (Real.log (Real.exp
                                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
                                                                  (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                                                let qq252 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 4096000
                                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq159 + qq194 + qq251
                                                                have qq253 := HeckeWeil.Money.payScale 40960000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000713996 6931 qq252 (qq195 + qq251) 1
                                                                  (HeckeWeil.Money.payLeft _ _ _ qq251 _ qq248)
                                                                have qq254 := HeckeWeil.Money.payLeaf 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007157951000 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007139960000
                                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                have qq255 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 4096000
                                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _
                                                                  (HeckeWeil.Money.payLeft _ _ _ qq158 _ qq254)
                                                                have qq256 := HeckeWeil.Money.payLeft _ _ _ qq251 _ (HeckeWeil.Money.payLeft _ _ _ qq194 _ qq255)
                                                                let qq257 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 4096000
                                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 819200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014297911000
                                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq158) + qq194 + qq251
                                                                have qq258 := HeckeWeil.Money.payScale 40960000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000713996 10000 qq252 qq257 (Real.log
                                                                  (HeckeWeil.Money.NormLemma.qp 1 0)) qq256
                                                                have qq259 := HeckeWeil.Money.payLt _ _ _ _ _ _ qq253 qq258 HeckeWeil.Money.LogConst.lower
                                                                have qq260 := HeckeWeil.Money.payLeaf 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007158981000 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007138930000
                                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                have qq261 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 4096000
                                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _
                                                                  (HeckeWeil.Money.payLeft _ _ _ qq158 _ qq260)
                                                                have qq262 := HeckeWeil.Money.payLeft _ _ _ qq251 _ (HeckeWeil.Money.payLeft _ _ _ qq194 _ qq261)
                                                                let qq263 := HeckeWeil.Money.scale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007158981000 (Real.log
                                                                  (HeckeWeil.Money.NormLemma.qp 1 0)) + qq158
                                                                let qq264 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 4096000
                                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq263 + qq194 + qq251
                                                                have qq265 := HeckeWeil.Money.payScale 40960000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000713893 10000 qq264 qq257 (Real.log
                                                                  (HeckeWeil.Money.NormLemma.qp 1 0)) qq262
                                                                have qq266 := HeckeWeil.Money.payLeaf 0 283934720000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004948706276 1
                                                                have qq267 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4096000
                                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq266
                                                                have qq268 := HeckeWeil.Money.payLeft _ _ _ qq194 _ (HeckeWeil.Money.payLeft _ _ _ qq263 _ qq267)
                                                                let qq269 := HeckeWeil.Money.scale 283934720000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004948706276 1 + HeckeWeil.Money.scale 4096000
                                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq263 + qq194 + qq251
                                                                have qq270 := HeckeWeil.Money.payScale 40960000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000713893 6932 qq264 qq269 1
                                                                  (HeckeWeil.Money.payLeft _ _ _ qq251 _ qq268)
                                                                have qq271 := HeckeWeil.Money.payLt _ _ _ _ _ _ qq265 qq270 HeckeWeil.Money.LogConst.upper
                                                                have qq272 := HeckeWeil.Money.payLeaf 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007139960000 19021000 (Real.log
                                                                  (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                have qq273 := HeckeWeil.Money.payRight _ _ _
                                                                  (HeckeWeil.Money.scale 283934720000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004948706276 1 + HeckeWeil.Money.scale 4096000
                                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _
                                                                  (HeckeWeil.Money.payLeft _ _ _ qq158 _ qq272)
                                                                have qq274 := HeckeWeil.Money.payLeft _ _ _ qq251 _ (HeckeWeil.Money.payLeft _ _ _ qq194 _ qq273)
                                                                let qq275 := HeckeWeil.Money.scale 283934720000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004948706276 1 + HeckeWeil.Money.scale 4096000
                                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007139960000
                                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq158)
                                                                let qq276 := qq275 + qq194
                                                                let qq277 := qq276 + qq251
                                                                have qq278 := HeckeWeil.Money.payScale 1000 19021 qq277 qq269 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq274
                                                                have qq279 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq78
                                                                have qq280 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8192000 (Real.log (Real.exp
                                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq279
                                                                have qq281 := HeckeWeil.Money.payRight _ _ _ qq200 _ (HeckeWeil.Money.payRight _ _ _ qq250 _ qq280)
                                                                have qq282 := HeckeWeil.Money.payScale 1000 4096 qq277 (qq276 + (qq200 + (qq250 + (HeckeWeil.Money.scale 8192000 (Real.log (Real.exp
                                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 4096000
                                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log
                                                                  (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ qq276 _ qq281)
                                                                have qq283 := HeckeWeil.Money.LogConst.powBound 1 24 19021 4096 rfl
                                                                have qq284 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq278 qq282 qq283
                                                                have qq285 := HeckeWeil.Money.stepTT _ _ _ qq259 (HeckeWeil.Money.stepTL _ _ _ qq271 qq284)
                                                                have qq287 := HeckeWeil.Money.payRight _ _ _ qq249 _ (HeckeWeil.Money.payLeaf 0 4096000 qq32)
                                                                have qq288 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4096000 (Real.log (Real.exp
                                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 4096000
                                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ qq287
                                                                have qq289 := HeckeWeil.Money.payRight _ _ _ qq276 _ (HeckeWeil.Money.payRight _ _ _ qq200 _ qq288)
                                                                have qq290 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                                have qq291 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                                                  (@HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                                                  (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                                                have qq292 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq291
                                                                have qq293 := HeckeWeil.Money.NormLemma.tr _ _ _ qq292 (@HeckeWeil.Money.NormLemma.ti1' _)
                                                                have qq294 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) qq293
                                                                have qq295 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ qq294) (HeckeWeil.Money.NormLemma.rr qq29)
                                                                have qq296 := HeckeWeil.Money.Translate.yes _ _ qq295 (t_big u)
                                                                have qq297 := HeckeWeil.Money.DB.logPosLe _ _ (@Real.exp_pos _) qq296
                                                                have qq298 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 4096000 _ _ qq276 _ (@HeckeWeil.Money.payRight 4096000 _ _ qq200 _
                                                                  (@HeckeWeil.Money.payRight 4096000 _ _ qq250 _ qq68))) qq289 qq297
                                                                have qq299 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) + HeckeWeil.Money.scale 0 (Real.log (Real.log
                                                                  (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeaf 0 4096000 qq26)
                                                                have qq300 := HeckeWeil.Money.payLeft _ _ _ (qq249 + HeckeWeil.Money.scale 4096000 qq32 + (HeckeWeil.Money.scale 4096000 (Real.log (Real.exp
                                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 4096000
                                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _
                                                                  (HeckeWeil.Money.payRight _ _ _ qq24 _ qq299)
                                                                let qq301 := qq275 + qq38
                                                                let qq303 := qq24 + (qq27 + (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) + HeckeWeil.Money.scale 0 (Real.log (Real.log
                                                                  (HeckeWeil.Money.NormLemma.qp 1 0)))))
                                                                have qq304 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4096000 qq32) _ qq201
                                                                have qq305 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4096000 (Real.log (Real.exp
                                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 4096000
                                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ qq304
                                                                have qq306 := HeckeWeil.Money.payRight _ _ _ qq301 _ (HeckeWeil.Money.payRight _ _ _ qq303 _ qq305)
                                                                let qq307 := qq303 + qq34
                                                                have qq308 := HeckeWeil.Money.payLeft _ _ _ qq307 _ (@HeckeWeil.Money.payLeft 4096000 qq275 _ qq38 _ (@HeckeWeil.Money.payRight 4096000 _ _ _ _
                                                                  (@HeckeWeil.Money.payRight 4096000 qq158 qq98 _ _ qq153)))
                                                                have qq312 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 qq209) _ (HeckeWeil.Money.payLeaf 0 1 qq30)
                                                                have qq313 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq4) _ qq312
                                                                have qq314 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq30) _ (HeckeWeil.Money.payLeaf 1 1 qq209)
                                                                have qq315 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq4) _ qq314
                                                                have qq320 := fun (qq309 : qq209 = qq30) (qq310 : qq209 ≤ qq4) => have qq316 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq313 qq315 (HeckeWeil.Money.flipEq _ _ qq309) :);
                                                                  have qq319 := (fun (qq311 : qq4 < qq30) => have qq317 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ qq209 qq4 qq315 (@HeckeWeil.Money.payLeft 1 _ _ _ qq4
                                                                  (@HeckeWeil.Money.payLeaf 1 1 qq4)) qq310) (@HeckeWeil.Money.payLt 0 _ _ _ qq4 qq30 (@HeckeWeil.Money.payLeft 1 _ _ _ qq4 (@HeckeWeil.Money.payLeaf 1 1 qq4)) qq313 qq311) :);
                                                                  (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq316 qq317) :) :); (HeckeWeil.Money.refuteLt _ _ qq319 :)
                                                                have qq321 := HeckeWeil.Money.protectCut _ qq320 (HeckeWeil.Money.DB.rpLog _ _ _ qq233 qq234) (HeckeWeil.Money.DB.logPosLe _ _ qq235 qq240)
                                                                have qq324 := HeckeWeil.Money.payLeaf 8192000 4096000 (Real.log 1)
                                                                have qq325 := HeckeWeil.Money.payRight _ _ _
                                                                  (HeckeWeil.Money.scale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007139960000 (Real.log
                                                                  (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ qq5 _ qq324)
                                                                have qq326 := HeckeWeil.Money.payRight _ _ _
                                                                  (HeckeWeil.Money.scale 283934720000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004948706276 1 + HeckeWeil.Money.scale 4096000
                                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq325
                                                                have qq327 := HeckeWeil.Money.payLeft _ _ _ qq307 _ (HeckeWeil.Money.payLeft _ _ _ qq38 _ qq326)
                                                                have qq328 := HeckeWeil.Money.payLeaf 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007139960000 8192000 (Real.log
                                                                  (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                have qq329 := HeckeWeil.Money.payRight _ _ _
                                                                  (HeckeWeil.Money.scale 283934720000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004948706276 1 + HeckeWeil.Money.scale 4096000
                                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _
                                                                  (HeckeWeil.Money.payLeft _ _ _ qq6 _ qq328)
                                                                have qq330 := HeckeWeil.Money.payLeft _ _ _ qq307 _ (HeckeWeil.Money.payLeft _ _ _ qq38 _ qq329)
                                                                let qq331 := HeckeWeil.Money.scale 283934720000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004948706276 1 + HeckeWeil.Money.scale 4096000
                                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007148152000
                                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq6) + qq38
                                                                have qq332 := HeckeWeil.Money.payScale 4096000 2
                                                                  (HeckeWeil.Money.scale 283934720000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004948706276 1 + HeckeWeil.Money.scale 4096000
                                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007139960000
                                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq6) + qq38 + qq307) (qq331 + qq307) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq330
                                                                have qq333 := HeckeWeil.Money.payRight _ _ _ qq331 _ (@HeckeWeil.Money.payLeft 4096000 qq303 _ qq34 _ (@HeckeWeil.Money.payRight 4096000 _ _ qq24 _
                                                                  (@HeckeWeil.Money.payRight 4096000 _ _ qq27 _ qq191)))
                                                                have qq334 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                have qq340 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 44320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 30715692 2500 1)
                                                                have qq344 := fun (qq335 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq336 : HeckeWeil.Money.scale 10000
                                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have qq338 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4432 6931 _ _ _
                                                                  (@HeckeWeil.Money.payLeft 30718192 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 30718192 _))) (@HeckeWeil.Money.payScale 4432 10000 _ _ _ (@HeckeWeil.Money.payRight 44320000 _ _ _ _
                                                                  (@HeckeWeil.Money.payLeaf 44320000 44320000 _))) qq335 :); have qq339 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4431 10000 _ _ _
                                                                  (@HeckeWeil.Money.payRight 44310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44330000 44310000 _))) (@HeckeWeil.Money.payScale 4431 6932 _ _ _
                                                                  (@HeckeWeil.Money.payLeft 30715692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 30715692 _))) qq336 :); have qq343 := (fun (qq337 : HeckeWeil.Money.scale 4 (Real.log
                                                                  (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have qq341 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 2500 4 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _
                                                                  (@HeckeWeil.Money.payLeaf 44320000 10000 _))) qq340 qq337 :); have qq342 := (HeckeWeil.Money.stepTT _ _ _ qq338 (HeckeWeil.Money.stepTT _ _ _ qq339 qq341) :);
                                                                  (HeckeWeil.Money.crash _ qq342 :) :); (HeckeWeil.Money.refuteLt _ _ qq343 :)
                                                                have qq345 := HeckeWeil.Money.protectCut _ qq344 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                                                have qq346 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                                                                  (HeckeWeil.Money.Bridge.dyadic _ _ _ qq334 2) HeckeWeil.Money.DB.onePos qq345
                                                                have qq347 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq327 (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq332 qq333) qq346
                                                                have qq348 := HeckeWeil.Money.payRight _ _ _ qq331 _ (@HeckeWeil.Money.payLeft 4096000 _ _ qq34 _ (@HeckeWeil.Money.payRight 4096000 qq28 _ qq24 _
                                                                  (@HeckeWeil.Money.payRight 4096000 _ _ qq27 _ qq115)))
                                                                let qq349 := qq331 + qq35
                                                                have qq350 := HeckeWeil.Money.payScale 1000 4096 qq349 (qq331 + (qq24 + (qq27 + (HeckeWeil.Money.scale 8192000 (Real.log
                                                                  (HeckeWeil.Money.NormLemma.qp 20 0)) + HeckeWeil.Money.scale 4096000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))) + qq34)) (Real.log
                                                                  (HeckeWeil.Money.NormLemma.qp 20 0)) qq348
                                                                have qq351 := HeckeWeil.Money.payLeaf 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007148152000 17991000 (Real.log
                                                                  (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                have qq352 := HeckeWeil.Money.payRight _ _ _
                                                                  (HeckeWeil.Money.scale 283934720000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004948706276 1 + HeckeWeil.Money.scale 4096000
                                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _
                                                                  (HeckeWeil.Money.payLeft _ _ _ qq6 _ qq351)
                                                                have qq353 := HeckeWeil.Money.payLeft _ _ _ qq35 _ (HeckeWeil.Money.payLeft _ _ _ qq38 _ qq352)
                                                                have qq354 := HeckeWeil.Money.payScale 1000 17991 qq349 qq39 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq353
                                                                have qq355 := HeckeWeil.Money.LogConst.powBound 20 1 4096 17991 rfl
                                                                have qq356 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq350 qq354 qq355
                                                                have qq360 := fun (qq1 : (¬21 * (qq3 * L u ^ 3) ≤ qq3 * L u ^ 4 :)) => have qq136 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ qq135 qq1) :);
                                                                  have qq137 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.stepLT _ _ _ qq123 qq136) :); have qq138 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                                  (HeckeWeil.Money.payRight _ _ _ qq102 _ qq113) (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq118 qq122) (HeckeWeil.Money.weakenEq _ _ qq137) :);
                                                                  have qq150 := (HeckeWeil.Money.protectCut _ qq149 (HeckeWeil.Money.stepLT _ _ _ qq123 qq136) :); have qq151 := (HeckeWeil.Money.weakenEq _ _
                                                                  (HeckeWeil.Money.DB.mulLogP _ _ qq150) :); have qq152 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq122 (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq140 qq144) qq151 :);
                                                                  have qq175 := (HeckeWeil.Money.protectCut _ qq174 qq150 (HeckeWeil.Money.relax _ _ (scale_pos q)) :); have qq176 := (HeckeWeil.Money.DB.mulLogP _ _
                                                                  (HeckeWeil.Money.protectCut _ qq168 qq175) :); have qq177 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq157 qq163 (HeckeWeil.Money.flipEq _ _ qq176) :);
                                                                  have qq178 := (HeckeWeil.Money.stepLL _ _ _ qq138 (HeckeWeil.Money.stepLL _ _ _ qq152 qq177) :); have qq179 := (HeckeWeil.Money.stepLL _ _ _
                                                                  (HeckeWeil.Money.stepLL _ _ _ qq94 qq111) qq178 :); have qq187 := (HeckeWeil.Money.DB.evenPos _ 4 (HeckeWeil.Money.protectCut _ qq168 qq175) :);
                                                                  have qq188 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ qq187 (scale_pos q)) :); have qq189 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq184 qq186
                                                                  (HeckeWeil.Money.flipEq _ _ qq188) :); have qq243 := (HeckeWeil.Money.protectCut _ qq232 (HeckeWeil.Money.DB.mulScale 99 0 qq4) (HeckeWeil.Money.DB.rpLog _ _ _ qq233 qq234)
                                                                  (HeckeWeil.Money.protectCut _ qq168 qq175) qq242 :); have qq244 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ qq243) :);
                                                                  have qq245 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq199 qq204 qq244 :); have qq286 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq189 qq245) qq285 :);
                                                                  have qq302 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 4096000 _ qq276 _ qq13 (@HeckeWeil.Money.payRight 4096000 qq38 qq194 qq275 qq13 qq185))
                                                                  (HeckeWeil.Money.payRight _ _ _ qq301 _ qq300) (@HeckeWeil.Money.DB.logPosLt _ qq25 (HeckeWeil.Money.DB.mulPP _ _ qq187 (scale_pos q)) qq136) :);
                                                                  have qq322 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right qq30) _ _ _ (HeckeWeil.Money.Bridge.right qq4) qq243 qq321 :);
                                                                  have qq323 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq306 qq308 qq322 :); have qq357 := (HeckeWeil.Money.stepLL _ _ _ qq323 (HeckeWeil.Money.stepLL _ _ _ qq347 qq356) :);
                                                                  have qq358 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.stepLT _ _ _ qq298 qq302) qq357 :); have qq359 := (HeckeWeil.Money.stepLT _ _ _
                                                                  (HeckeWeil.Money.stepLL _ _ _ qq77 qq179) (HeckeWeil.Money.stepTT _ _ _ qq286 qq358) :); (HeckeWeil.Money.crash _ qq359 :)
                                                                exact Classical.byContradiction qq360)
  constructor <;> linarith

end Plan
end Budget
end OAI.NumberTheory.ShaFiniteness
