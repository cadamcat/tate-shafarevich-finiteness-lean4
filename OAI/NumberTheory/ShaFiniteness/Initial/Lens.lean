-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Initial.Arc

/-!
# Vanishing-depth implication
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Init

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Square NSA Growth HX Filter OAI.NumberTheory.HeckeWeil.AR
set_option synthInstance.maxSize 4096
open Play (lip)


private theorem transfer (z : Station) {s t r p k x} (h : z.Pairing t r p k)
    (hs : z.Live s) (hrs : r ≤ s)
    (hx : z.Width x) (q) (hq : z.G.res ((r.t - t.t) * p.log / r.b) = q) :
    (z.ey s p x).preimage ((z.Y s p .canon).rollIm q) ≤
    (z.ey t p x).preimage ((z.Y t p .canon).rollIm q) := by
  have b := z.lo_ker_le h; rw [hq] at b
  have lift : (z.lo t r p).preimage ((z.Lens t r p).rollIm q) ≤ (z.Y t p .canon).rollIm q := by
    rw [← show (z.lo t r p).image ((z.Y t p .canon).rollIm q) = (z.Lens t r p).rollIm q by
      rw [Hom.image_rollIm,(z.lo_surj h).range]; rfl, Hom.preimage_image]
    exact sup_le b le_rfl
  intro _ a ha
  rw [Hom.mem_preimage] at ha ⊢
  apply lift
  rw [Hom.mem_preimage, ← Hom.comp_apply, z.lo_ey h hx, Hom.comp_apply,
    ← z.resY_ey hs hrs h.has hx, Hom.comp_apply]
  exact Hom.apply_mem_rollIm _ (Hom.apply_mem_rollIm _ ha)

namespace Strip
variable {u : Cutting} {x} (X : Strip u x) (v : FinPlace u.d.K) (s t : Stamp)

theorem lens
    (ha : s.a ≤ v.1.val * t.a)
    (hb : v.1.val * t.b ≤ s.b)
    (ht : t.t ≤ s.t) {a} (h : a ∈ X.B.base v) (k : X.ey s v a = 0) :
    X.ey t v a ∈ ((u.plate t).base v).down
        ((s.t - t.t) * Real.log v.1.val / (v.1.val * t.b)) := by
  have p1 : (1 : ℝ) < v.1.val := by exact_mod_cast v.1.prop.one_lt
  have p := lt_trans zero_lt_one p1
  let r : Stamp := {
    a := v.1.val * t.a
    b := v.1.val * t.b
    pos := mul_pos p t.pos
    lt := mul_lt_mul_of_pos_left t.lt p
    t := s.t
    t_pos := s.t_pos
    b_le := (mul_le_mul_of_nonneg_left t.b_le p.le).trans_eq (mul_left_comm _ _ _)
  }
  have pair : u.z.Pairing (lip t) (lip r) (std v.1) 1 := by
    refine ⟨u.lip_live _, u.lip_live _, u.has _, by (suffices q0 : @LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1) from (by
                                                        set_option backward.isDefEq.respectTransparency false in
                                                        have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                                        have q2 := Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) q1 (@Transfer.tr_std ShelfModel.Stage.first ℕ 0)
                                                        have q3 := Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q2 (@Transfer.tr_std ShelfModel.Stage.first ℕ 1)
                                                        have q4 := Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q3
                                                        exact Transfer.finish _ _ q4 (fun (q5 : ShelfModel.Sample) => q0))); decide, ?_, ?_⟩
    all_goals (first
               | (suffices q0 : @Eq ℝ r.a (@HMul.hMul ℝ ℝ ℝ _ (@HPow.hPow ℝ ℕ ℝ _ (Nat.cast v.fst.val) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) t.a) from (by
                     set_option backward.isDefEq.respectTransparency false in
                     have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                     have q2 := Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ (lip r) _ (fun i => r) q1 (@Transfer.tr_std ShelfModel.Stage.first Stamp r)
                     have q3 := Transfer.Prog.rep_read _ _ _ _ _ (Slot.I._proof_1 (lip r)) _ q2
                     have q4 := Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ (Slot.I (lip r)) _ (fun i => r.toBand) q1 q3
                     have q5 := Transfer.Prog.rep_read _ _ _ _ _ (HB.a._proof_1 (Slot.I (lip r))) _ q4
                     let q6 := std v.fst
                     let q7 := HPrime.num q6
                     have q8 := @instMulHy._proof_1 ℝ Real.instMul (@HPow.hPow (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℕ)) (NSA.Obj.El (fixed ℝ)) _ q7 1) (Slot.a (lip t))
                     have q9 := @hnatCast._proof_1 ℝ Real.instNatCast (HPrime.nat q6)
                     have q10 := @Transfer.tr_std ShelfModel.Stage.first Nat.Primes v.fst
                     have q11 := Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ q6 _ (fun i => v.fst) q1 q10
                     have q12 := Transfer.Prog.rep_read _ _ _ _ _ (HPrime.nat._proof_1 q6) _ q11
                     have q13 := Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HPrime.nat q6) _ (fun i => v.fst.val) q1 q12
                     have q14 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q7 _ (fun i => Nat.cast v.fst.val) q1 (Transfer.Prog.rep_read _ _ _ _ _ q9 _ q13)
                     have q15 := Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q14 (@Transfer.tr_std ShelfModel.Stage.first ℕ 1)
                     have q16 := Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℝ ℕ NPow.toPow q7 1) _ q15
                     have q17 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (@HPow.hPow (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℕ)) (NSA.Obj.El (fixed ℝ)) _ q7 1) _ ((fun i =>
                       Nat.cast v.fst.val ^ 1 : (ShelfModel.Sample → ℝ)) :) q1 q16
                     have q18 := Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ (lip t) _ (fun i => t) q1 (@Transfer.tr_std ShelfModel.Stage.first Stamp t)
                     have q19 := Transfer.Prog.rep_read _ _ _ _ _ (Slot.I._proof_1 (lip t)) _ q18
                     have q20 := Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ (Slot.I (lip t)) _ (fun i => t.toBand) q1 q19
                     have q21 := Transfer.Prog.rep_read _ _ _ _ _ (HB.a._proof_1 (Slot.I (lip t))) _ q20
                     have q22 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Slot.a (lip t)) _ (fun i => t.a) q17 q21
                     have q23 := Transfer.tr_eq _ _ (Slot.a (lip r)) _ _ _ q5 (Transfer.Prog.rep_read _ _ _ _ _ q8 _ q22)
                     exact Transfer.finish _ _ q23 (fun (q24 : ShelfModel.Sample) => q0)))
               | (suffices q0 : @Eq ℝ r.b (@HMul.hMul ℝ ℝ ℝ _ (@HPow.hPow ℝ ℕ ℝ _ (Nat.cast v.fst.val) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) t.b) from (by
                     set_option backward.isDefEq.respectTransparency false in
                     have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                     have q2 := Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ (lip r) _ (fun i => r) q1 (@Transfer.tr_std ShelfModel.Stage.first Stamp r)
                     have q3 := Transfer.Prog.rep_read _ _ _ _ _ (Slot.I._proof_1 (lip r)) _ q2
                     have q4 := Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ (Slot.I (lip r)) _ (fun i => r.toBand) q1 q3
                     have q5 := Transfer.Prog.rep_read _ _ _ _ _ (HB.b._proof_1 (Slot.I (lip r))) _ q4
                     let q6 := std v.fst
                     let q7 := HPrime.num q6
                     have q8 := @instMulHy._proof_1 ℝ Real.instMul (@HPow.hPow (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℕ)) (NSA.Obj.El (fixed ℝ)) _ q7 1) (Slot.b (lip t))
                     have q9 := @hnatCast._proof_1 ℝ Real.instNatCast (HPrime.nat q6)
                     have q10 := @Transfer.tr_std ShelfModel.Stage.first Nat.Primes v.fst
                     have q11 := Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ q6 _ (fun i => v.fst) q1 q10
                     have q12 := Transfer.Prog.rep_read _ _ _ _ _ (HPrime.nat._proof_1 q6) _ q11
                     have q13 := Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HPrime.nat q6) _ (fun i => v.fst.val) q1 q12
                     have q14 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q7 _ (fun i => Nat.cast v.fst.val) q1 (Transfer.Prog.rep_read _ _ _ _ _ q9 _ q13)
                     have q15 := Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q14 (@Transfer.tr_std ShelfModel.Stage.first ℕ 1)
                     have q16 := Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℝ ℕ NPow.toPow q7 1) _ q15
                     have q17 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (@HPow.hPow (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℕ)) (NSA.Obj.El (fixed ℝ)) _ q7 1) _ ((fun i =>
                       Nat.cast v.fst.val ^ 1 : (ShelfModel.Sample → ℝ)) :) q1 q16
                     have q18 := Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ (lip t) _ (fun i => t) q1 (@Transfer.tr_std ShelfModel.Stage.first Stamp t)
                     have q19 := Transfer.Prog.rep_read _ _ _ _ _ (Slot.I._proof_1 (lip t)) _ q18
                     have q20 := Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ (Slot.I (lip t)) _ (fun i => t.toBand) q1 q19
                     have q21 := Transfer.Prog.rep_read _ _ _ _ _ (HB.b._proof_1 (Slot.I (lip t))) _ q20
                     have q22 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Slot.b (lip t)) _ (fun i => t.b) q17 q21
                     have q23 := Transfer.tr_eq _ _ (Slot.b (lip r)) _ _ _ q5 (Transfer.Prog.rep_read _ _ _ _ _ q8 _ q22)
                     exact Transfer.finish _ _ q23 (fun (q24 : ShelfModel.Sample) => q0)))); rw [pow_one]
  have sub : r ≤ s := ⟨Band.subset_iff.mpr ⟨ha,hb⟩, le_rfl⟩
  let R := (s.t - t.t) * Real.log v.1.val / (v.1.val * t.b)
  have R0 : 0 ≤ R :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr ht) (Real.log_pos p1).le) (mul_pos p t.pos').le
  have g := transfer u.z pair (u.lip_live s) (lip_mono sub) X.width (u.z.G.ofReal R) (by
    rw [← Scale.res_std]; apply congrArg; (suffices q0 : (r.t - t.t) * Real.log (Nat.cast v.fst.val) / r.b = R from (by
                                              set_option backward.isDefEq.respectTransparency false in
                                              let q1 := Slot.t (lip r) - Slot.t (lip t)
                                              let q2 := std v.fst
                                              let q3 := q1 * HPrime.log q2
                                              have q4 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q3 (Slot.b (lip r))
                                              have q5 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                              have q6 := @instMulHy._proof_1 ℝ Real.instMul q1 (HPrime.log q2)
                                              have q7 := @instSubHy._proof_1 ℝ Real.instSub (Slot.t (lip r)) (Slot.t (lip t))
                                              have q8 := Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ (lip r) _ (fun i => r) q5 (@Transfer.tr_std ShelfModel.Stage.first Stamp r)
                                              have q9 := Transfer.Prog.rep_read _ _ _ _ _ (Slot.t._proof_1 (lip r)) _ q8
                                              have q10 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Slot.t (lip r)) _ (fun i => r.t) q5 q9
                                              have q11 := Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ (lip t) _ (fun i => t) q5 (@Transfer.tr_std ShelfModel.Stage.first Stamp t)
                                              have q12 := Transfer.Prog.rep_read _ _ _ _ _ (Slot.t._proof_1 (lip t)) _ q11
                                              have q13 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Slot.t (lip t)) _ (fun i => t.t) q10 q12
                                              have q14 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q1 _ (fun i => r.t - t.t) q5 (Transfer.Prog.rep_read _ _ _ _ _ q7 _ q13)
                                              have q15 := @hnatCast._proof_1 ℝ Real.instNatCast (HPrime.nat q2)
                                              have q16 := @Transfer.tr_std ShelfModel.Stage.first Nat.Primes v.fst
                                              have q17 := Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ q2 _ (fun i => v.fst) q5 q16
                                              have q18 := Transfer.Prog.rep_read _ _ _ _ _ (HPrime.nat._proof_1 q2) _ q17
                                              have q19 := Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HPrime.nat q2) _ (fun i => v.fst.val) q5 q18
                                              have q20 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (HPrime.num q2) _ (fun i => Nat.cast v.fst.val) q5 (Transfer.Prog.rep_read _ _ _ _ _ q15 _ q19)
                                              have q21 := Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (HPrime.num q2)) _ q20
                                              have q22 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (HPrime.log q2) _ (fun i => Real.log (Nat.cast v.fst.val)) q14 q21
                                              have q23 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q3 _ (fun i => (r.t - t.t) * Real.log (Nat.cast v.fst.val)) q5 (Transfer.Prog.rep_read _ _ _ _ _ q6 _ q22)
                                              have q24 := Transfer.Prog.rep_read _ _ _ _ _ (Slot.I._proof_1 (lip r)) _ q8
                                              have q25 := Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ (Slot.I (lip r)) _ (fun i => r.toBand) q5 q24
                                              have q26 := Transfer.Prog.rep_read _ _ _ _ _ (HB.b._proof_1 (Slot.I (lip r))) _ q25
                                              have q27 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Slot.b (lip r)) _ (fun i => r.b) q23 q26
                                              have q28 := Transfer.tr_eq _ _ _ _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q4 _ q27) (@Transfer.tr_std ShelfModel.Stage.first ℝ R)
                                              exact Transfer.finish _ _ q28 (fun (q29 : ShelfModel.Sample) => q0))); rfl)
  rw [← X.link.base] at h
  rw [ey, ← tile_hot_base]
  refine RC.Heat.Link.rollTest _ ((u.tile s).hot v) _
    (.ofReal _ _) (.ofReal _ _) R0 R0 g h ?_
  rw [ey] at k
  erw [k]
  exact Tower.Lat.zero_mem _

end OAI.NumberTheory.ShaFiniteness.Init.Strip
