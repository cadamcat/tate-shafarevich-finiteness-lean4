-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Gauge.Buckets
public import OAI.NumberTheory.ShaFiniteness.Gauge.Ramp
public import OAI.NumberTheory.ShaFiniteness.Gauge.Short
public import OAI.NumberTheory.ShaFiniteness.Gauge.Gain
public import OAI.NumberTheory.ShaFiniteness.Fee.Nonneg

/-!
# Gauge conditions and budget comparison
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness
open Filter OAI.NumberTheory.RankCircuits NSA OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj
open OAI.NumberTheory.RankCircuits.Square (Stamp)

set_option synthInstance.maxSize 4096

open Pas Gauge Ramp
variable {D : Script}

namespace Gauge.Ramp
variable {g : Gauge D} (r : g.Ramp)

def delta := 2 * slack D * r.slot.t

def wider := Fee.shorten r.delta ∘ r.thinner

def bands := icomp (bucket r.N g.J) (hpGet g.port)

theorem even_bands (h : r.Eligible) : Cabinet.Even r.bands := by
  intro i j
  obtain ⟨π,hπ,_⟩ := Op.perm_bucket (K := D.K) (G := Gate) g.port h.dvd i j
  exact ⟨π,hπ⟩

theorem delta_pos : 0 < r.delta :=
  mul_pos (mul_pos (by norm_num) (slack_pos D)) r.slot.t_pos

set_option maxHeartbeats 4000000 in
theorem fits_slot (h : r.Eligible) : r.slot.t ≤ sts ((g.J : ℝˢ) / D.n) := by
  have hn : 0 < (D.n : ℝˢ) := Op.cast_pos (Fits.large D.S)
  have l : std r.slot.t ≤ ((g.J : ℝˢ) / D.n) := by
    rw [le_div_iff₀ hn, mul_comm]
    have a := h.padding
    unfold order at a
    (suffices q0 : ∀ (capture : ℕ), ∀ (x8 : ℕ), (Nat.cast (nat_lit 2) * Stamp.m r.slot capture ≤ x8) → @LE.le ℝ Real.partialOrder.toLE (@HMul.hMul ℝ ℝ ℝ (@instHMul ℝ Real.commRing.toMonoidWithZero.toMulOneClass.toMul)
       (Nat.cast capture) r.slot.t) (Nat.cast x8) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        let q7 := Square.Slot.m (std r.slot) D.n
        have q17 := @instMulHy._proof_1 ℝ Real.commRing.toMonoidWithZero.toMulOneClass.toMul (hnatCast D.n) (std r.slot.t)
        have q35 := fun (q1 : ShelfModel.Stage) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ (Nat.cast 2)) :); have q33 := (fun
          (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 D.n q2) => have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (Square.Slot.m._proof_1 (std r.slot) D.n) _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ q2 (@Transfer.Prog.models_push q1
          (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 _ _)) q3) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ (fun i => Stamp.m r.slot (q2 i)) q8 q9 :);
          have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2 q7) _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (2 * q7) _ (fun i => Nat.cast 2 * Stamp.m r.slot (q2 i))
          (@Transfer.Prog.models_empty q1) q11 :); have q31 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 g.J q4) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _ q4 q12 q5 :);
          have q14 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q13 :); have q30 := (fun (q15 : Reidx q1) (q16 : ∀ (i : ShelfModel.Sample), Nat.cast 2 * Stamp.m r.slot (q2 (q15.run i)) ≤ q4 (q15.run i)) =>
          have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ (fun i => q2 (q15.run i)) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q3 q15) :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _
          (@hnatCast._proof_1 ℝ Real.instNatCast D.n) _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast D.n) _ (fun i => Nat.cast (q2 (q15.run i))) (@Transfer.Prog.models_empty q15.stage) q19 :);
          have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (std r.slot.t) _ (fun i => r.slot.t) q20 (@Transfer.tr_std q15.stage ℝ r.slot.t) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
          (hnatCast D.n * std r.slot.t) _ (fun i => Nat.cast (q2 (q15.run i)) * r.slot.t) (@Transfer.Prog.models_empty q15.stage) (Transfer.Prog.rep_read _ _ _ _ _ q17 _ q21) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ g.J _ (fun i => q4 (q15.run i)) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q5 q15) :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast g.J) _ q23 :);
          have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast g.J) _ (fun i => Nat.cast (q4 (q15.run i))) q22 q24 :); have q26 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q25 :); have q28 := (fun
          (q27 : ShelfModel.Sample) => q0 _ _ (q16 q27) :); (Transfer.doneBase q15.stage _ (Transfer.finish _ _ q26 q28) :) :); (Transfer.dischargeProof _ _ _ a _ q14 q30 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q1 Type ℕ) q31 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q33 :)
        exact Transfer.doneClose _ _ q35); clear a; intro capture capture a)
    apply (Nat.le_ceil _).trans
    exact_mod_cast (le_trans (Nat.le_mul_of_pos_left _ (by decide)) a)
  exact ((HasSt.of_std _).le (has_sts (by (set_option backward.isDefEq.respectTransparency false in
                                           have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                           let q3 : (Hy ℝ) := hnatCast D.n
                                           let q4 := hnatCast g.J / q3
                                           have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                           let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                           let q8 := Tropic.Step.one q7
                                           have q10 := fun (q5 : Tropic.Good q7 false false q8) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q5)
                                           let q12 := Tropic.Op.inv q7 q3
                                           have q16 := fun (q11 : Tropic.Good q7 false false q3) => have q13 := (Iff.mpr (Tropic.Step.inv_good q7 q3 q12 rfl false false) q11 :); have q14 := (Iff.mp
                                             (Tropic.Step.inv_good q7 q3 q12 rfl true true) (Tropic.Step.of_zero _ _ true q13) :); (@Iff.mp (0 < q3) (¬Tropic.Good q7 true true q3) (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q3) hn q14 :)
                                           have q17 := Tropic.spot_intro q7 ({ base := 11, env := Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q4) (Tropic.fork q7 2 (fun h => q3) (Tropic.fork q7 3 (fun h => q12) fun h =>
                                             hnatCast g.J)) }) 2 q3 11 rfl rfl
                                           have q18 := Tropic.spot_intro q7 ({ base := 11, env := Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q4) (Tropic.fork q7 2 (fun h => q3) (Tropic.fork q7 3 (fun h => q12) fun h =>
                                             hnatCast g.J)) }) 3 q12 11 rfl rfl
                                           have q19 := Tropic.Mag.ofInv _ _ _ _ q17 _ _ q18 (@Eq.refl (Hy ℝ) q12) q16
                                           let q20 := Tropic.Step.two q7
                                           have q21 := Tropic.Mag.ofUnit _ _ q20 _ (Tropic.Mag.negUnit _ _ _ q19)
                                           have q22 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ (@Tropic.spot_intro q7 _ 0 q8 11 rfl rfl))) _ q21
                                           have q28 := Tropic.spot_intro q7 ({ base := 11, env := Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q4) (Tropic.fork q7 2 (fun h => q3) (Tropic.fork q7 3 (fun h => q12) fun h =>
                                             hnatCast g.J)) }) 0 q8 11 rfl rfl
                                           have q29 := Tropic.spot_intro q7 ({ base := 11, env := Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q4) (Tropic.fork q7 2 (fun h => q3) (Tropic.fork q7 3 (fun h => q12) fun h =>
                                             hnatCast g.J)) }) 1 q4 11 rfl rfl
                                           have q30 := Tropic.checked q7 ({ base := 11, env := Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q4) (Tropic.fork q7 2 (fun h => q3) (Tropic.fork q7 3 (fun h => q12) fun h =>
                                             hnatCast g.J)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                             (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                             (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 11 4))))))) 11 rfl rfl
                                           have q32 := fun (q1 : ¬Growth.Grow 2 q4 1) => have q25 := (fun (q23 : Tropic.Good q7 false false (hnatCast g.J)) => have q24 := (Tropic.Step.prod_left q7 (hnatCast g.J) q12 q4 (Tropic.Op.divRow q7
                                             (hnatCast g.J) q3) q23 :); (Tropic.Step.cmp_z q7 q20 q4 q8 q1 q24 :) :); have q26 := (Tropic.Mag.weak _ _ _ q20 _ _ (@Tropic.spot_intro q7 _ 4 _ 11 rfl rfl) _ _ q17 (@fits D g) q25
                                             (Tropic.Mag.rootMark q7 q20) :); have q27 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ q20 _ (@Tropic.Mag.ofMul q7 _ _ _ (@Tropic.spot_intro q7 _ 4 _ 11 rfl rfl) q12 _ q18 q4 _
                                             (@Tropic.spot_intro q7 _ 1 q4 11 rfl rfl) (@Tropic.Op.divRow q7 _ q3) (@Tropic.Step.cmp_z q7 q20 q4 q8 q1))) _ q26 :); have q31 := (Tropic.Mag.forceOut _ _ _ q20 _ _ q28 _ _ q29 q1 q10 _
                                             (Tropic.Mag.plus _ _ _ _ q22 _ q27) q30 :); (Tropic.Mag.finish _ _ q31 :)
                                           exact Classical.byContradiction q32)))).mpr (.of_le l)

end Gauge.Ramp

namespace CoreStamp
variable {s : Stamp} (h : CoreStamp s)
include h

theorem width : s.width ≤ s.t := by
  rw [OAI.NumberTheory.RankCircuits.Square.Stamp.width, h.2]
  linarith [s.t_pos]

theorem nu : s.nu ≤ 1 := by
  rw [←s.rate_mul]
  exact (mul_le_mul s.rate_le_inv_a (h.width.trans_eq h.1.symm) s.width_pos.le
    (inv_pos.mpr s.pos).le).trans_eq (inv_mul_cancel₀ s.pos.ne')

end CoreStamp

namespace Square
variable (S : Square D)

/-- Uniform ordinary bounds including all thinner orders. -/
def ThinBound (C : ℝ) : Prop :=
  ∀ {s : Stamp}, CoreStamp s → ∀ t : S.menu, t.val.Thin s → S.ordinary t ≤ C * s.t

def Forward {g : Gauge D} (r : g.Ramp) (h : g.OK) (hs : r.slot ∈ S.menu) : Prop :=
  let s : S.menu := ⟨_,hs⟩
  (S.slot s).gain (S.shrink s (r.probe h)) (S.probe s (r.probe h)) ≤
    (S.slot s).gain (S.slot s).base (S.web s r.bands r.wider)

variable (hm : S.menu = ⊤)
include hm

theorem entry {C : ℝ} (hC : 0 ≤ C) (hb : S.ThinBound C) {g : Gauge D}
    (r : g.Ramp) (hr : r.Eligible) (hs : r.slot ∈ S.menu) :
    let s : S.menu := ⟨_,hs⟩;
    -((C+1) * r.slot.t) ≤ ((S.slot s).can s.val.width).price (S.web s r.bands r.thinner) := by
  intro s
  apply S.price_web_lb s _ _ (r.even_bands hr)
  intro i
  cases he : r.thinner i with
  | none =>
    rw [S.suffix_none]
    exact le_trans (neg_nonpos.mpr (mul_nonneg (by linarith) r.slot.t_pos.le))
      (S.ordinary_nonneg s)
  | some v =>
    let t : S.menu := ⟨v, hm.symm ▸ Menu.mem_top _⟩
    have h : t.val.Thin s.val := r.thin i v he
    apply le_trans _ (S.price_suffix h)
    have nu : t.val.nu ≤ 1 := by
      rw [←t.val.rate_mul, h.rate]
      exact (mul_le_mul_of_nonneg_left h.width_le s.val.rate_pos.le).trans
        ((s.val.rate_mul).le.trans hr.core.nu)
    rw [neg_le_neg_iff, add_mul]
    exact add_le_add (hb hr.core t h)
      ((mul_comm _ _).le.trans (mul_le_mul nu hr.core.width s.val.width_pos.le zero_le_one))

theorem drift {g : Gauge D} (r : g.Ramp) (hr : r.Eligible) (hs : r.slot ∈ S.menu) :
    let s : S.menu := ⟨_,hs⟩
    (S.slot s).gain (S.slot s).base (S.web s r.bands r.wider) -
      (S.slot s).gain (S.slot s).base (S.web s r.bands r.thinner) ≤ 12 * r.slot.t := by
  intro s
  obtain ⟨le,d⟩ := S.web_shorten hm s r.bands r.delta_pos.le r.thin
  apply ((S.slot s).gain_sub_le le).trans
  have b : 6 * s.val.t * rdLog D.K / s.val.a = 6 * rdLog D.K := by
    have e : s.val.a = s.val.t := hr.core.1
    rw [e]
    field_simp [s.val.t_pos.ne']
  rw [b]
  have hz := rdLog_nonneg D.K
  apply (mul_le_mul_of_nonneg_right d (show 0 ≤ 6 * rdLog D.K by positivity)).trans
  rw [delta, slack, show s.val.ell = _ from hr.core.2]
  field_simp
  nlinarith [r.slot.t_pos]

theorem opening {C : ℝ} (hC : 0 ≤ C) (hb : S.ThinBound C)
    (hf : ∀ (g : Gauge D) h (r : g.Ramp) hs, r.Eligible → S.Forward r h hs) :
    Opening (2*C + 32) D S.fee := by
  have ok (s) : s ∈ S.menu := hm.symm ▸ Menu.mem_top _
  constructor
  · intro t ht
    let s : S.menu := ⟨t,ok t⟩
    rw [S.fee_ordinary s]
    exact (hb ht s (.refl t)).trans (mul_le_mul_of_nonneg_right (by linarith) t.t_pos.le)
  intro g h r hr
  let s : S.menu := ⟨_,ok r.slot⟩
  let p := r.probe h
  let j := sts ((g.J : ℝˢ) / D.n)
  have hv : Fee.Valid S.menu (r.fee h) := hm.symm ▸ r.valid_top h
  change S.fee ⟨s.val,some p⟩ ≤ _ * j
  rw [S.fee_extra hv, Cabinet.extra]
  have hj : r.slot.t ≤ j := r.fits_slot hr
  have hz : 0 ≤ 2*j := by linarith [r.slot.t_pos]
  have low := S.probe_sep_lb s p s.val.width hz h.cost
  rw [S.price_gain s p (S.good_probe s p), (S.slot s).price_gain_can (S.good_web s p.block p.thinner),
    Plate.capacity, S.slot_vol, s.val.rate_mul] at low
  have bound : 2*j * s.val.nu ≤ 2*j := mul_le_of_le_one_right hz hr.core.nu
  have e := S.entry hm hC hb r hr s.prop
  have d := S.drift hm r hr s.prop
  have fw := hf g h r s.prop hr
  have o := hb hr.core s (.refl r.slot)
  unfold Forward at fw
  rw [show S.web s p.block p.thinner = S.web s r.bands r.thinner from rfl] at low
  linarith only [low,bound,e,d,fw,o,hj,hz,mul_le_mul_of_nonneg_left hj hC]

end Square
end OAI.NumberTheory.ShaFiniteness
