-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseASpeed
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseABus
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostCodec
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DSLArithmetic
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bound

/-!
# Local descriptions after wiring the kits

Small kits give fast looms (no knowledge of the internal construction
of the kits needed). We check local operations on bits:

* Any function of O(1) tile records can be done by table lookup.
* Headers are longer; the preamble test is a conjunction over positions.
* For linkage across a cable we also check the correct neighboring pid.
  It's fine to try all *axes*, not all *slots*. The raw slot index doesn't
  actually have to be extracted.
* Arithmetic on clipping parameters only needs modest bit budgets.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Bus

variable {s : Scale}

/-- The required Kit size bounds. -/
structure Small (B : Bus s) : Prop where
  dim : Nat.card B.D ≤ s.B 1
  rows : Nat.card B.kit.R ≤ 2^(s.B 200)
  charge (r : B.kit.R) (d : B.D) : |B.kit.charge r d| ≤ 2^(s.B 1)
  slope (d : B.D) : |B.gate.slope d| ≤ 1
  limit (d : B.D) : |B.gate.limit d| ≤ s.D

variable {B : Bus s}

open Codec

set_option exponentiation.threshold 6000

abbrev recordCodec (B : Bus s) : Codec B.Record :=
  s.headerCodec.prod (tiny _)

namespace Small

local notation "W" => s.mesoWidth
local notation "K" => s.loomBudget
local notation "Q" => s.B (10^9)
local notation "R" => s.B (10^10)
local notation "Z" => s.B (10^12)

theorem tile_len (h : B.Small) : (tiny B.kit.R).len ≤ s.B 200 := by
  rw [len_tiny, Nat.clog_le_iff_le_pow (by decide)]
  exact h.rows

theorem narrow (h : B.Small) : (tiny B.kit.R).len ≤ max 4 W :=
  le_trans (by (set_option backward.isDefEq.respectTransparency false in
                have q1 := @Knit.finite (Scale.arity s) B.D B.kit.toKnit
                have q2 := BoundCore.R_trans true (len (tiny B.kit.R)) (s.B 200) (BoundCore.v s { n := 0, b := 200, t := 0, c := 1 }) (tile_len h) (BoundCore.R_of_eq true _ _ (BoundCore.v_B s 200))
                have q3 := BoundCore.lt_of_dom s ({ n := 0, b := 200, t := 0, c := 1 }) ({ n := 0, b := 1000, t := 0, c := 1 }) rfl
                have q4 := BoundCore.R_of_eq false _ _ (BoundCore.v_B s 1000)
                exact Nat.le_trans q2 (Nat.le_trans (Nat.le_of_lt q3) q4))) (le_max_right _ W)

variable {σ : Type} {S : Signals σ}

theorem preamble (h : B.Small) {r : σ → B.Record} (hr : B.recordCodec.Easy W S 0 r) :
    Test W S Q (fun x => B.Preamble (r x)) := by
  have first (a) : Bit W S 0 (fun x => s.headerBit (r x).1 a) := hr.fst _
  let check (a) := (hr.snd.gate_test h.narrow (fun t => B.kit.terminal t = some (s.early a))).imp
    ((hr.snd.gate h.narrow B.kit.bit).eq (first a))
  have hl : s.headerLen ≤ 3*s.L+2 := s.header_len
  exact (Test.all check).mono (by
    rw [Nat.card_fin, Nat.mul_zero]
    (set_option backward.isDefEq.respectTransparency false in
     have q1 := BoundCore.R_of_eq true _ _ (BoundCore.v_B s 1000000)
     have q2 := BoundCore.R_mul _ _ _ _ _ _ (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 3)) q1
     have q3 := BoundCore.lt_of_dom s ({ n := 0, b := 0, t := 0, c := 2 }) ({ n := 0, b := 1000000, t := 0, c := 1 }) rfl
     have q4 := BoundCore.R_trans _ _ _ _ (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 2)) (Nat.le_of_lt q3)
     have q5 := BoundCore.R_add s true (3 * Scale.L s) 2 ({ n := 0, b := 1000000, t := 0, c := 3 }) 3 1 q2 q4
     have q6 := BoundCore.R_trans true (Scale.headerLen s) (3 * Scale.L s + 2) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 4 }) hl q5
     have q7 := BoundCore.R_add s true 0 1 ({ n := 0, b := 0, t := 0, c := 0 }) 0 1 (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 0)) (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 1))
     have q8 := BoundCore.R_add _ _ _ _ ({ n := 0, b := 0, t := 0, c := 1 }) _ _ q7 (@BoundCore.R_add s _ _ _ _ 1 1 (@BoundCore.R_add s _ _ _ _ 1 0 q7 (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 0))) (BoundCore.R_of_eq true _ _
       (BoundCore.v_lit s 1)))
     have q9 := BoundCore.R_add _ _ _ _ ({ n := 0, b := 0, t := 0, c := 3 }) _ _ q8 (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 1))
     have q10 := BoundCore.R_add _ _ _ _ ({ n := 0, b := 0, t := 0, c := 4 }) _ _ q9 (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 1))
     have q11 := BoundCore.R_mul _ _ _ _ _ ({ n := 0, b := 0, t := 0, c := 5 }) q6 q10
     have q12 := BoundCore.lt_of_dom s ({ n := 0, b := 1000000, t := 0, c := 20 }) ({ n := 0, b := 1000000000, t := 0, c := 1 }) rfl
     have q13 := BoundCore.R_of_eq false _ _ (BoundCore.v_B s 1000000000)
     exact @Nat.le_trans _ (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 20 }) _ q11 (Nat.le_trans (Nat.le_of_lt q12) q13)))

theorem link (h : B.Small) {d d' : σ → Dart B.Record}
    (hd : (B.recordCodec.prod port).Easy W S 0 d)
    (hd' : (B.recordCodec.prod port).Easy W S 0 d') :
    Test W S R (fun x => B.Linked (d x) (d' x)) := by
  have tiles := (hd.fst.snd.prod hd.snd).prod (hd'.fst.snd.prod hd'.snd)
  have hr := hd.fst.fst
  have hr' := hd'.fst.fst
  have gate (p : Dart B.kit.R × Dart B.kit.R → Prop) :
      Test W S 1 (fun x => p (B.forget (d x), B.forget (d' x))) :=
    (tiles.gate_test (by
      apply le_trans _ (le_max_right _ _)
      simp only [len_prod, len_port]
      change (tiny B.kit.R).len + 2 + ((tiny B.kit.R).len + 2) ≤ W
      (set_option backward.isDefEq.respectTransparency false in
       have q1 := @Knit.finite (Scale.arity s) B.D B.kit.toKnit
       have q2 := BoundCore.R_trans true (len (tiny B.kit.R)) (s.B 200) (BoundCore.v s { n := 0, b := 200, t := 0, c := 1 }) (tile_len h) (BoundCore.R_of_eq true _ _ (BoundCore.v_B s 200))
       have q3 := BoundCore.lt_of_dom s ({ n := 0, b := 0, t := 0, c := 2 }) ({ n := 0, b := 200, t := 0, c := 1 }) rfl
       have q4 := BoundCore.R_trans _ _ _ _ (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 2)) (Nat.le_of_lt q3)
       have q5 := BoundCore.R_add s true (len (tiny B.kit.R)) 2 ({ n := 0, b := 200, t := 0, c := 1 }) 1 1 q2 q4
       have q6 := BoundCore.R_add _ _ _ _ ({ n := 0, b := 200, t := 0, c := 2 }) _ _ q5 q5
       have q7 := BoundCore.lt_of_dom s ({ n := 0, b := 200, t := 0, c := 4 }) ({ n := 0, b := 1000, t := 0, c := 1 }) rfl
       have q8 := BoundCore.R_of_eq false _ _ (BoundCore.v_B s 1000)
       exact @Nat.le_trans _ (BoundCore.v s { n := 0, b := 200, t := 0, c := 4 }) _ q6 (Nat.le_trans (Nat.le_of_lt q7) q8))) p).mono (by simp)
  have outer (i) :=
    (gate (fun a => B.Bridge a.1 a.2 i)).and
      ((hr'.fst.eq (s.easy_neighbor hr.fst i)).and (hr'.snd.snd.eq hr.snd.snd))
  have inner := (gate (fun a => B.Internal a.1 a.2)).and (hr'.eq hr)
  exact (inner.or (Test.ex outer)).mono (by
    rw [Nat.card_fin]
    (set_option backward.isDefEq.respectTransparency false in
     have q1 := BoundCore.lt_of_dom s ({ n := 0, b := 0, t := 0, c := 1 }) ({ n := 0, b := 1000000, t := 0, c := 1 }) rfl
     have q2 := BoundCore.R_trans _ _ _ _ (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 1)) (Nat.le_of_lt q1)
     have q3 := BoundCore.R_of_eq true _ _ (BoundCore.v_B s 1000000)
     have q4 := BoundCore.R_mul _ _ _ _ _ _ (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 3)) q3
     have q5 := BoundCore.lt_of_dom s ({ n := 0, b := 0, t := 0, c := 2 }) ({ n := 0, b := 1000000, t := 0, c := 1 }) rfl
     have q6 := BoundCore.R_trans _ _ _ _ (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 2)) (Nat.le_of_lt q5)
     have q7 := BoundCore.R_add s true (3 * Scale.L s) 2 ({ n := 0, b := 1000000, t := 0, c := 3 }) 3 1 q4 q6
     have q8 := BoundCore.R_trans true (len (Scale.headerCodec s)) (3 * Scale.L s + 2) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 4 }) (Scale.header_len s) q7
     have q9 := BoundCore.R_add s true 0 0 ({ n := 0, b := 0, t := 0, c := 0 }) 0 0 (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 0)) (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 0))
     have q10 := BoundCore.R_add _ _ _ _ _ _ _ q9 (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 2))
     have q11 := BoundCore.R_mul _ _ _ _ _ ({ n := 0, b := 0, t := 0, c := 2 }) q8 q10
     let q12 := len (Scale.headerCodec s) * (0 + 0 + 2)
     have q13 := BoundCore.R_add s true 1 q12 ({ n := 0, b := 1000000, t := 0, c := 1 }) 1 8 q2 q11
     have q14 := BoundCore.R_add _ _ _ _ ({ n := 0, b := 1000000, t := 0, c := 9 }) _ _ q13 q2
     have q15 := BoundCore.lt_of_dom s ({ n := 0, b := 1000000, t := 0, c := 10 }) ({ n := 0, b := 2000000, t := 0, c := 1 }) rfl
     have q16 := BoundCore.R_trans _ _ (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 10 }) _ q14 (Nat.le_of_lt q15)
     have q17 := BoundCore.R_trans true (len (Scale.pidCodec s)) (Scale.L s) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (Eq.le (Scale.pid_len s)) q3
     have q18 := BoundCore.R_add s true 0 1 ({ n := 0, b := 0, t := 0, c := 0 }) 0 1 (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 0)) (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 1))
     have q19 := BoundCore.R_add s true 0 (0 + 1) ({ n := 0, b := 0, t := 0, c := 0 }) 0 1 (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 0)) q18
     have q20 := BoundCore.R_add _ _ _ _ ({ n := 0, b := 0, t := 0, c := 1 }) _ _ q19 (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 2))
     have q21 := BoundCore.R_mul _ _ _ _ _ ({ n := 0, b := 0, t := 0, c := 3 }) q17 q20
     have q22 := BoundCore.R_mul _ _ _ _ _ _ (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 2)) q3
     have q23 := BoundCore.R_add s true (2 * Scale.L s) 1 ({ n := 0, b := 1000000, t := 0, c := 2 }) 2 1 q22 q2
     have q24 := BoundCore.R_trans true (len (Scale.pinCodec s)) (2 * Scale.L s + 1) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 3 }) (Scale.pin_len s) q23
     have q25 := BoundCore.R_mul _ _ _ _ _ ({ n := 0, b := 0, t := 0, c := 2 }) q24 q10
     let q26 := len (Scale.pidCodec s) * (0 + (0 + 1) + 2)
     let q27 := len (Scale.pinCodec s) * (0 + 0 + 2)
     have q28 := BoundCore.R_add s true q26 q27 ({ n := 0, b := 1000000, t := 0, c := 3 }) 3 6 q21 q25
     have q29 := BoundCore.R_add _ _ _ _ ({ n := 0, b := 1000000, t := 0, c := 9 }) _ _ q28 q2
     have q30 := BoundCore.R_add _ _ 1 _ ({ n := 0, b := 1000000, t := 0, c := 1 }) 1 _ q2 q29
     have q31 := BoundCore.R_add _ _ _ _ ({ n := 0, b := 1000000, t := 0, c := 11 }) _ _ q30 q2
     have q32 := BoundCore.R_add _ _ _ _ ({ n := 0, b := 1000000, t := 0, c := 12 }) _ _ q31 q2
     have q33 := BoundCore.R_mul _ _ _ _ _ ({ n := 0, b := 1000000, t := 0, c := 13 }) q3 q32
     have q34 := BoundCore.R_add s true (1 + q12 + 1) (Scale.L s * (1 + (q26 + q27 + 1) + 1 + 1)) ({ n := 0, b := 2000000, t := 0, c := 1 }) 1 13 q16 q33
     have q35 := BoundCore.lt_of_dom s ({ n := 0, b := 0, t := 0, c := 1 }) ({ n := 0, b := 2000000, t := 0, c := 1 }) rfl
     have q36 := BoundCore.R_trans _ _ _ _ (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 1)) (Nat.le_of_lt q35)
     have q37 := BoundCore.R_add _ _ _ _ ({ n := 0, b := 2000000, t := 0, c := 14 }) _ _ q34 q36
     have q38 := BoundCore.lt_of_dom s ({ n := 0, b := 2000000, t := 0, c := 15 }) ({ n := 0, b := 10000000000, t := 0, c := 1 }) rfl
     have q39 := BoundCore.R_of_eq false _ _ (BoundCore.v_B s 10000000000)
     exact @Nat.le_trans _ (BoundCore.v s { n := 0, b := 2000000, t := 0, c := 15 }) _ q37 (Nat.le_trans (Nat.le_of_lt q38) q39)))

theorem test (h : B.Small) :
    Test W B.recordCodec.env.src K B.loom.test := by
  have hr : B.recordCodec.env.Easy W B.recordCodec.env.src 0 id := .id _
  exact ((h.preamble hr.self).and
    (Test.all fun i => h.link (hr.self.prod (.const i)) (hr.nbr i))).mono (by
      rw [Nat.card_fin]; (set_option backward.isDefEq.respectTransparency false in
                          have q1 := BoundCore.R_of_eq true _ _ (BoundCore.v_B s 1000000000)
                          have q2 := BoundCore.lt_of_dom s ({ n := 0, b := 1000000000, t := 0, c := 1 }) ({ n := 0, b := 10000000000, t := 0, c := 1 }) rfl
                          have q3 := BoundCore.R_of_eq true _ _ (BoundCore.v_B s 10000000000)
                          have q4 := BoundCore.lt_of_dom s ({ n := 0, b := 0, t := 0, c := 1 }) ({ n := 0, b := 10000000000, t := 0, c := 1 }) rfl
                          have q5 := BoundCore.R_trans _ _ _ _ (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 1)) (Nat.le_of_lt q4)
                          have q6 := BoundCore.R_add s true (s.B (10 ^ 10)) 1 ({ n := 0, b := 10000000000, t := 0, c := 1 }) 1 1 q3 q5
                          have q7 := BoundCore.R_mul _ _ _ _ _ ({ n := 0, b := 10000000000, t := 0, c := 2 }) (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 4)) q6
                          have q8 := BoundCore.R_add s true (s.B (10 ^ 9)) (4 * (s.B (10 ^ 10) + 1)) ({ n := 0, b := 10000000000, t := 0, c := 1 }) 1 8 (BoundCore.R_trans _ _ _ _ q1 (Nat.le_of_lt q2)) q7
                          have q9 := BoundCore.R_add _ _ _ _ ({ n := 0, b := 10000000000, t := 0, c := 9 }) _ _ q8 q5
                          have q10 := BoundCore.lt_of_dom s ({ n := 0, b := 10000000000, t := 0, c := 10 }) ({ n := 0, b := 100000000000000000000, t := 0, c := 1 }) rfl
                          have q11 := BoundCore.R_of_eq false _ _ (BoundCore.v_B s 100000000000000000000)
                          exact @Nat.le_trans _ (BoundCore.v s { n := 0, b := 10000000000, t := 0, c := 10 }) _ q9 (Nat.le_trans (Nat.le_of_lt q10) q11)))

theorem pin_bound (i : s.Pin) : (i.val : ℤ).natAbs ≤ s.D := by
  simpa using Nat.le_of_lt_succ i.isLt

theorem step_bound (h : B.Small) (i : s.Pin) (d : B.D) :
    (B.gate.slope d * s.shift i).natAbs ≤ s.D := by
  rw [Int.natAbs_mul, Scale.shift, Int.natAbs_neg]
  have h₁ : (B.gate.slope d).natAbs ≤ 1 := by
    apply Int.ofNat_le.mp; simpa using h.slope d
  exact (Nat.mul_le_mul h₁ (pin_bound i)).trans_eq (Nat.one_mul _)

theorem offset_bound (h : B.Small) (i : s.Pin) (d : B.D) :
    (B.offset i d).natAbs ≤ s.D + s.D := by
  have h₂ : (B.gate.limit d).natAbs ≤ s.D := by
    apply Int.ofNat_le.mp; simpa using h.limit d
  exact (Int.natAbs_sub_le ..).trans (Nat.add_le_add (h.step_bound i d) h₂)

theorem charge_tile (h : B.Small) (t : B.kit.R) (d : B.D) :
    (B.kit.charge t d).natAbs ≤ 2^(s.B 1) := by
  have : ((B.kit.charge t d).natAbs : ℤ) ≤ ((2^(s.B 1) : ℕ) : ℤ) := by
    simpa using h.charge t d
  exact Int.ofNat_le.mp this

theorem exp_bound (h : B.Small) (r : B.Record) :
    (B.loom.exp r).natAbs ≤ 2^Q := by
  have hs : (B.bonus s.shift r).natAbs ≤ s.D := by
    rw [bonus]
    split
    · rw [Scale.shift, Int.natAbs_neg]
      exact pin_bound _
    · exact Nat.zero_le _
  exact (Int.natAbs_add_le ..).trans
    ((Nat.add_le_add hs (h.charge_tile ..)).trans (by (set_option backward.isDefEq.respectTransparency false in
                                                       have q1 := BoundCore.L_pow _ _ _ _ _ _ (BoundCore.R_of_eq true _ _ (BoundCore.L_N s)) (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 2))
                                                       have q2 := BoundCore.L_pow s true 2 (s.B 1) ({ n := 0, b := 0, t := 0, c := 1 }) ({ n := 0, b := 1, t := 0, c := 1 }) (BoundCore.L_lit_hi s 2 1 rfl) (BoundCore.R_of_eq true _ _
                                                         (BoundCore.v_B s 1))
                                                       have q3 := BoundCore.lt_of_dom s ({ n := 0, b := 1, t := 0, c := 1 }) ({ n := 0, b := 1000000, t := 0, c := 2 }) rfl
                                                       have q4 := BoundCore.R_trans _ _ (Nat.pow 2 (BoundCore.v s { n := 0, b := 1, t := 0, c := 1 })) _ q2 (Nat.le_of_lt (BoundCore.two_lt q3))
                                                       let q5 := BoundCore.v s { n := 0, b := 1000000, t := 0, c := 2 }
                                                       have q6 := BoundCore.lt_of_dom s ({ n := 0, b := 0, t := 0, c := 1 }) ({ n := 0, b := 1000000, t := 0, c := 1 }) rfl
                                                       have q7 := BoundCore.R_trans _ _ _ _ (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 1)) (Nat.le_of_lt q6)
                                                       have q8 := BoundCore.R_add s true q5 1 ({ n := 0, b := 1000000, t := 0, c := 2 }) 2 1 (Nat.le_refl q5) q7
                                                       have q9 := BoundCore.R_two _ _ (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 3 }) q8
                                                       have q10 := BoundCore.R_trans true (Scale.D s + 2 ^ s.B 1) (Nat.pow 2 (Nat.add q5 1)) (Nat.pow 2 (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 3 }))
                                                         (BoundCore.L_add _ _ q5 q1 q4) q9
                                                       have q11 := BoundCore.lt_of_dom s ({ n := 0, b := 1000000, t := 0, c := 3 }) ({ n := 0, b := 1000000000, t := 0, c := 1 }) rfl
                                                       have q12 := BoundCore.R_of_eq false _ _ (BoundCore.v_B s 1000000000)
                                                       have q13 := BoundCore.L_pow s false 2 (s.B (10 ^ 9)) ({ n := 0, b := 0, t := 0, c := 1 }) ({ n := 0, b := 1000000000, t := 0, c := 1 }) (BoundCore.L_lit_lo s 2 1 rfl) q12
                                                       have q14 := Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt q11)) q13
                                                       exact Nat.le_trans q10 q14)))

theorem charge_bound (h : B.Small) (r : B.Record) (d : B.D) :
    (B.loom.charge r d).natAbs ≤ 2^Q := by
  have hs : (B.bonus B.offset r d).natAbs ≤ s.D+s.D := by
    rw [bonus]
    split
    · exact h.offset_bound ..
    · exact Nat.zero_le _
  exact (Int.natAbs_add_le ..).trans
    ((Nat.add_le_add (h.charge_tile ..) hs).trans (by (set_option backward.isDefEq.respectTransparency false in
                                                       have q1 := BoundCore.L_pow s true 2 (s.B 1) ({ n := 0, b := 0, t := 0, c := 1 }) ({ n := 0, b := 1, t := 0, c := 1 }) (BoundCore.L_lit_hi s 2 1 rfl) (BoundCore.R_of_eq true _ _
                                                         (BoundCore.v_B s 1))
                                                       have q2 := BoundCore.lt_of_dom s ({ n := 0, b := 1, t := 0, c := 1 }) ({ n := 0, b := 1000000, t := 0, c := 3 }) rfl
                                                       have q3 := BoundCore.R_trans _ _ (Nat.pow 2 (BoundCore.v s { n := 0, b := 1, t := 0, c := 1 })) _ q1 (Nat.le_of_lt (BoundCore.two_lt q2))
                                                       have q4 := BoundCore.L_pow _ _ _ _ _ _ (BoundCore.R_of_eq true _ _ (BoundCore.L_N s)) (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 2))
                                                       let q5 := BoundCore.v s { n := 0, b := 1000000, t := 0, c := 2 }
                                                       have q6 := BoundCore.lt_of_dom s ({ n := 0, b := 0, t := 0, c := 1 }) ({ n := 0, b := 1000000, t := 0, c := 1 }) rfl
                                                       have q7 := BoundCore.R_trans _ _ _ _ (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 1)) (Nat.le_of_lt q6)
                                                       have q8 := BoundCore.R_add s true q5 1 ({ n := 0, b := 1000000, t := 0, c := 2 }) 2 1 (Nat.le_refl q5) q7
                                                       let q9 := BoundCore.v s { n := 0, b := 1000000, t := 0, c := 3 }
                                                       have q10 := BoundCore.R_trans true (Scale.D s + Scale.D s) (Nat.pow 2 (Nat.add q5 1)) (Nat.pow 2 q9) (BoundCore.L_add _ _ q5 q4 q4) (BoundCore.R_two _ _ q9 q8)
                                                       have q11 := BoundCore.R_add s true q9 1 ({ n := 0, b := 1000000, t := 0, c := 3 }) 3 1 (Nat.le_refl q9) q7
                                                       have q12 := BoundCore.R_two _ _ (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 4 }) q11
                                                       have q13 := BoundCore.R_trans true (2 ^ s.B 1 + (Scale.D s + Scale.D s)) (Nat.pow 2 (Nat.add q9 1)) (Nat.pow 2 (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 4 }))
                                                         (BoundCore.L_add _ _ _ q3 q10) q12
                                                       have q14 := BoundCore.lt_of_dom s ({ n := 0, b := 1000000, t := 0, c := 4 }) ({ n := 0, b := 1000000000, t := 0, c := 1 }) rfl
                                                       have q15 := BoundCore.R_of_eq false _ _ (BoundCore.v_B s 1000000000)
                                                       have q16 := BoundCore.L_pow s false 2 (s.B (10 ^ 9)) ({ n := 0, b := 0, t := 0, c := 1 }) ({ n := 0, b := 1000000000, t := 0, c := 1 }) (BoundCore.L_lit_lo s 2 1 rfl) q15
                                                       have q17 := Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt q14)) q16
                                                       exact Nat.le_trans q13 q17)))

theorem fast (h : B.Small) : B.loom.Fast B.recordCodec := by
  let src := B.recordCodec.src
  have r : B.recordCodec.Easy W src 0 id := .id _
  have mark : Bit W src 1 (fun t => B.marked t.2) :=
    (r.snd.gate h.narrow B.marked).mono (by rw [Nat.mul_zero])
  have anchor : Test W src Q (fun t => B.marked t.2 ∧ t.1.1 = s.origin) :=
    (mark.test.and (r.fst.fst.eq_const s.origin)).mono (by
      rw [s.pid_len]
      (set_option backward.isDefEq.respectTransparency false in
       have q1 := BoundCore.lt_of_dom s ({ n := 0, b := 0, t := 0, c := 1 }) ({ n := 0, b := 1000000, t := 0, c := 1 }) rfl
       have q2 := BoundCore.R_trans _ _ _ _ (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 1)) (Nat.le_of_lt q1)
       have q3 := BoundCore.R_of_eq true _ _ (BoundCore.v_B s 1000000)
       have q4 := BoundCore.R_add s true 0 2 ({ n := 0, b := 0, t := 0, c := 0 }) 0 2 (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 0)) (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 2))
       have q5 := BoundCore.R_mul _ _ _ _ _ ({ n := 0, b := 0, t := 0, c := 2 }) q3 q4
       have q6 := BoundCore.R_add s true 1 (Scale.L s * (0 + 2)) ({ n := 0, b := 1000000, t := 0, c := 1 }) 1 2 q2 q5
       have q7 := BoundCore.R_add _ _ _ _ ({ n := 0, b := 1000000, t := 0, c := 3 }) _ _ q6 q2
       have q8 := BoundCore.lt_of_dom s ({ n := 0, b := 1000000, t := 0, c := 4 }) ({ n := 0, b := 1000000000, t := 0, c := 1 }) rfl
       have q9 := BoundCore.R_of_eq false _ _ (BoundCore.v_B s 1000000000)
       exact @Nat.le_trans _ (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 4 }) _ q7 (Nat.le_trans (Nat.le_of_lt q8) q9)))
  have shift : Digits W src R (fun t => s.shift t.1.2.2) :=
    (r.fst.snd.snd.fin_val.cast.neg Q
      (fun _ => (pin_bound _).trans (by (set_option backward.isDefEq.respectTransparency false in
                                         have q1 := BoundCore.L_pow _ _ _ _ _ _ (BoundCore.R_of_eq true _ _ (BoundCore.L_N s)) (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 2))
                                         have q2 := BoundCore.lt_of_dom s ({ n := 0, b := 1000000, t := 0, c := 2 }) ({ n := 0, b := 1000000000, t := 0, c := 1 }) rfl
                                         have q3 := BoundCore.R_of_eq false _ _ (BoundCore.v_B s 1000000000)
                                         have q4 := BoundCore.L_pow s false 2 (s.B (10 ^ 9)) ({ n := 0, b := 0, t := 0, c := 1 }) ({ n := 0, b := 1000000000, t := 0, c := 1 }) (BoundCore.L_lit_lo s 2 1 rfl) q3
                                         have q5 := Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt q2)) q4
                                         exact @Nat.le_trans _ (Nat.pow 2 (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 2 })) _ q1 q5)))).mono (by 
                                                                 (set_option backward.isDefEq.respectTransparency false in
                                                                  have q1 := BoundCore.R_of_eq true _ _ (BoundCore.v_B s 1000000000)
                                                                  have q2 := BoundCore.lt_of_dom s ({ n := 0, b := 0, t := 0, c := 2 }) ({ n := 0, b := 1000000000, t := 0, c := 1 }) rfl
                                                                  have q3 := BoundCore.R_trans _ _ _ _ (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 2)) (Nat.le_of_lt q2)
                                                                  have q4 := BoundCore.R_add s true (s.B (10 ^ 9)) 2 ({ n := 0, b := 1000000000, t := 0, c := 1 }) 1 1 q1 q3
                                                                  have q5 := BoundCore.R_add s true 0 3 ({ n := 0, b := 0, t := 0, c := 0 }) 0 3 (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 0)) (BoundCore.R_of_eq true _ _
                                                                    (BoundCore.v_lit s 3))
                                                                  have q6 := BoundCore.R_mul _ _ _ _ ({ n := 0, b := 1000000000, t := 0, c := 2 }) ({ n := 0, b := 0, t := 0, c := 3 }) q4 q5
                                                                  have q7 := BoundCore.lt_of_dom s ({ n := 0, b := 1000000000, t := 0, c := 6 }) ({ n := 0, b := 10000000000, t := 0, c := 1 }) rfl
                                                                  have q8 := BoundCore.R_of_eq false _ _ (BoundCore.v_B s 10000000000)
                                                                  exact @Nat.le_trans _ (BoundCore.v s { n := 0, b := 1000000000, t := 0, c := 6 }) _ q6 (Nat.le_trans (Nat.le_of_lt q7) q8)))
  have offset (d : B.D) : Digits W src Z (fun t => B.offset t.1.2.2 d) := by
    have a : Digits W src 0 (fun _ => B.gate.slope d) := .const _
    have b : Digits W src 0 (fun _ => B.gate.limit d) := .const _
    have c := a.mul shift Q (fun _ => (h.step_bound _ d).trans (by (set_option backward.isDefEq.respectTransparency false in
                                                                    have q1 := BoundCore.L_pow _ _ _ _ _ _ (BoundCore.R_of_eq true _ _ (BoundCore.L_N s)) (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 2))
                                                                    have q2 := BoundCore.lt_of_dom s ({ n := 0, b := 1000000, t := 0, c := 2 }) ({ n := 0, b := 1000000000, t := 0, c := 1 }) rfl
                                                                    have q3 := BoundCore.R_of_eq false _ _ (BoundCore.v_B s 1000000000)
                                                                    have q4 := BoundCore.L_pow s false 2 (s.B (10 ^ 9)) ({ n := 0, b := 0, t := 0, c := 1 }) ({ n := 0, b := 1000000000, t := 0, c := 1 }) (BoundCore.L_lit_lo s 2 1 rfl) q3
                                                                    have q5 := Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt q2)) q4
                                                                    exact @Nat.le_trans _ (Nat.pow 2 (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 2 })) _ q1 q5)))
    exact (c.sub b Q (fun _ => (h.offset_bound _ d).trans (by (set_option backward.isDefEq.respectTransparency false in
                                                               have q1 := BoundCore.L_pow _ _ _ _ _ _ (BoundCore.R_of_eq true _ _ (BoundCore.L_N s)) (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 2))
                                                               let q2 := BoundCore.v s { n := 0, b := 1000000, t := 0, c := 2 }
                                                               have q3 := BoundCore.lt_of_dom s ({ n := 0, b := 0, t := 0, c := 1 }) ({ n := 0, b := 1000000, t := 0, c := 1 }) rfl
                                                               have q4 := BoundCore.R_trans _ _ _ _ (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 1)) (Nat.le_of_lt q3)
                                                               have q5 := BoundCore.R_add s true q2 1 ({ n := 0, b := 1000000, t := 0, c := 2 }) 2 1 (Nat.le_refl q2) q4
                                                               have q6 := BoundCore.R_two _ _ (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 3 }) q5
                                                               have q7 := BoundCore.R_trans true (Scale.D s + Scale.D s) (Nat.pow 2 (Nat.add q2 1)) (Nat.pow 2 (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 3 }))
                                                                 (BoundCore.L_add _ _ q2 q1 q1) q6
                                                               have q8 := BoundCore.lt_of_dom s ({ n := 0, b := 1000000, t := 0, c := 3 }) ({ n := 0, b := 1000000000, t := 0, c := 1 }) rfl
                                                               have q9 := BoundCore.R_of_eq false _ _ (BoundCore.v_B s 1000000000)
                                                               have q10 := BoundCore.L_pow s false 2 (s.B (10 ^ 9)) ({ n := 0, b := 0, t := 0, c := 1 }) ({ n := 0, b := 1000000000, t := 0, c := 1 }) (BoundCore.L_lit_lo s 2 1 rfl) q9
                                                               have q11 := Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt q8)) q10
                                                               exact Nat.le_trans q7 q11)))).mono
      (by (set_option backward.isDefEq.respectTransparency false in
           have q1 := BoundCore.R_of_eq true _ _ (BoundCore.v_B s 1000000000)
           have q2 := BoundCore.lt_of_dom s ({ n := 0, b := 0, t := 0, c := 2 }) ({ n := 0, b := 1000000000, t := 0, c := 1 }) rfl
           have q3 := BoundCore.R_trans _ _ _ _ (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 2)) (Nat.le_of_lt q2)
           have q4 := BoundCore.R_add s true (s.B (10 ^ 9)) 2 ({ n := 0, b := 1000000000, t := 0, c := 1 }) 1 1 q1 q3
           have q5 := BoundCore.le_of_zeros s ({ n := 0, b := 0, t := 0, c := 0 }) ({ n := 0, b := 10000000000, t := 0, c := 0 })
           have q6 := BoundCore.R_trans _ _ _ (BoundCore.v s { n := 0, b := 10000000000, t := 0, c := 0 }) (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 0)) q5
           have q7 := BoundCore.R_of_eq true _ _ (BoundCore.v_B s 10000000000)
           have q8 := BoundCore.R_add s true 0 (s.B (10 ^ 10)) ({ n := 0, b := 10000000000, t := 0, c := 0 }) 0 1 q6 q7
           have q9 := BoundCore.lt_of_dom s ({ n := 0, b := 1000000000, t := 0, c := 6 }) ({ n := 0, b := 10000000000, t := 0, c := 1 }) rfl
           have q10 := BoundCore.R_trans _ _ (BoundCore.v s { n := 0, b := 1000000000, t := 0, c := 6 }) _ (@BoundCore.R_mul s _ _ _ _ _ (@BoundCore.R_of_eq _ _ _ (@BoundCore.v_lit s 3)) q4) (Nat.le_of_lt q9)
           have q11 := BoundCore.R_add _ _ _ _ ({ n := 0, b := 10000000000, t := 0, c := 1 }) _ _ q8 q10
           have q12 := BoundCore.R_mul _ _ _ _ ({ n := 0, b := 1000000000, t := 0, c := 2 }) ({ n := 0, b := 10000000000, t := 0, c := 2 }) q4 q11
           have q13 := BoundCore.le_of_zeros s ({ n := 0, b := 0, t := 0, c := 0 }) ({ n := 0, b := 11000000000, t := 0, c := 0 })
           have q14 := BoundCore.R_trans _ _ _ (BoundCore.v s { n := 0, b := 11000000000, t := 0, c := 0 }) (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 0)) q13
           let q15 := s.B (10 ^ 9) + 2
           have q16 := BoundCore.R_add s true (q15 * (0 + s.B (10 ^ 10) + 3 * q15)) 0 ({ n := 0, b := 11000000000, t := 0, c := 4 }) 4 0 q12 q14
           have q17 := BoundCore.lt_of_dom s ({ n := 0, b := 0, t := 0, c := 3 }) ({ n := 0, b := 11000000000, t := 0, c := 1 }) rfl
           have q18 := BoundCore.R_trans _ _ _ _ (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 3)) (Nat.le_of_lt q17)
           have q19 := BoundCore.R_mul _ _ _ _ ({ n := 0, b := 1000000000, t := 0, c := 2 }) ({ n := 0, b := 11000000000, t := 0, c := 5 }) q4 (BoundCore.R_add _ _ _ _ _ _ _ q16 q18)
           have q20 := BoundCore.lt_of_dom s ({ n := 0, b := 12000000000, t := 0, c := 10 }) ({ n := 0, b := 1000000000000, t := 0, c := 1 }) rfl
           have q21 := BoundCore.R_of_eq false _ _ (BoundCore.v_B s 1000000000000)
           exact @Nat.le_trans _ (BoundCore.v s { n := 0, b := 12000000000, t := 0, c := 10 }) _ q19 (Nat.le_trans (Nat.le_of_lt q20) q21)))
  have zero : Digits W src 0 (fun _ => 0) := .const _
  have tile (d : B.D) : Digits W src 1 (fun t => B.kit.charge t.2 d) :=
    (r.snd.gate_digits h.narrow (fun v => B.kit.charge v d)).mono (by rw [Nat.mul_zero])
  have le : 2^Q ≤ 2^K := by (set_option backward.isDefEq.respectTransparency false in
                             have q1 := BoundCore.R_of_eq true _ _ (BoundCore.v_B s 1000000000)
                             have q2 := BoundCore.L_pow s true 2 (s.B (10 ^ 9)) ({ n := 0, b := 0, t := 0, c := 1 }) ({ n := 0, b := 1000000000, t := 0, c := 1 }) (BoundCore.L_lit_hi s 2 1 rfl) q1
                             have q3 := BoundCore.lt_of_dom s ({ n := 0, b := 1000000000, t := 0, c := 1 }) ({ n := 0, b := 100000000000000000000, t := 0, c := 1 }) rfl
                             have q4 := BoundCore.R_of_eq false _ _ (BoundCore.v_B s 100000000000000000000)
                             have q5 := BoundCore.L_pow s false 2 (Scale.loomBudget s) ({ n := 0, b := 0, t := 0, c := 1 }) ({ n := 0, b := 100000000000000000000, t := 0, c := 1 }) (BoundCore.L_lit_lo s 2 1 rfl) q4
                             have q6 := Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt q3)) q5
                             exact @Nat.le_trans _ (Nat.pow 2 (BoundCore.v s { n := 0, b := 1000000000, t := 0, c := 1 })) _ q2 q6)
  refine {
    dim := h.dim
    row_fast := (s.fast_headerCodec.prod (fast_short h.narrow)).mono
      (by (set_option exponentiation.threshold 6000 in set_option backward.isDefEq.respectTransparency false in
           have q1 := BoundCore.R_of_eq true _ _ (BoundCore.v_B s 1000000000)
           have q2 := @Knit.finite (Scale.arity s) B.D B.kit.toKnit
           let q3 := len (tiny B.kit.R)
           have q4 := BoundCore.R_trans true q3 (s.B 200) (BoundCore.v s { n := 0, b := 200, t := 0, c := 1 }) (tile_len h) (BoundCore.R_of_eq true _ _ (BoundCore.v_B s 200))
           have q5 := BoundCore.lt_of_dom s ({ n := 0, b := 0, t := 0, c := 1 }) ({ n := 0, b := 200, t := 0, c := 1 }) rfl
           have q6 := BoundCore.R_trans _ _ _ _ (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 1)) (Nat.le_of_lt q5)
           have q7 := BoundCore.R_add s true q3 1 ({ n := 0, b := 200, t := 0, c := 1 }) 1 1 q4 q6
           have q8 := BoundCore.lt_of_dom s ({ n := 0, b := 200, t := 0, c := 2 }) ({ n := 0, b := 1000000000, t := 0, c := 1 }) rfl
           have q9 := BoundCore.R_trans _ _ (BoundCore.v s { n := 0, b := 200, t := 0, c := 2 }) _ q7 (Nat.le_of_lt q8)
           have q10 := BoundCore.R_add s true (s.B (10 ^ 9) :) (q3 + 1) ({ n := 0, b := 1000000000, t := 0, c := 1 }) 1 1 q1 q9
           have q11 := BoundCore.lt_of_dom s ({ n := 0, b := 0, t := 0, c := 1 }) ({ n := 0, b := 1000000000, t := 0, c := 1 }) rfl
           have q12 := BoundCore.R_trans _ _ _ _ (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 1)) (Nat.le_of_lt q11)
           have q13 := BoundCore.R_add _ _ _ _ ({ n := 0, b := 1000000000, t := 0, c := 2 }) _ _ q10 q12
           have q14 := BoundCore.lt_of_dom s ({ n := 0, b := 1000000000, t := 0, c := 3 }) ({ n := 0, b := 100000000000000000000, t := 0, c := 1 }) rfl
           have q15 := BoundCore.R_of_eq false _ _ (BoundCore.v_B s 100000000000000000000)
           exact @Nat.le_trans _ (BoundCore.v s { n := 0, b := 1000000000, t := 0, c := 3 }) _ q13 (Nat.le_trans (Nat.le_of_lt q14) q15)))
    test := h.test
    mark := mark.mono (s.B_pos _)
    label := (r.fst.fst.prod r.fst.snd.fst).mono (Nat.zero_le _)
    weight := (r.snd.gate_digits h.narrow B.kit.wt).mono (by rw [Nat.mul_zero]; (set_option backward.isDefEq.respectTransparency false in
                                                                                 have q1 := BoundCore.R_add s true 0 1 ({ n := 0, b := 0, t := 0, c := 0 }) 0 1 (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 0)) (BoundCore.R_of_eq true _ _
                                                                                   (BoundCore.v_lit s 1))
                                                                                 have q2 := BoundCore.lt_of_dom s ({ n := 0, b := 0, t := 0, c := 1 }) ({ n := 0, b := 100000000000000000000, t := 0, c := 1 }) rfl
                                                                                 have q3 := BoundCore.R_of_eq false _ _ (BoundCore.v_B s 100000000000000000000)
                                                                                 exact @Nat.le_trans _ (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) _ q1 (Nat.le_trans (Nat.le_of_lt q2) q3)))
    exp := ((Digits.ite anchor shift zero).add (tile B.gate.τ) Q h.exp_bound).mono (by (set_option backward.isDefEq.respectTransparency false in
                                                                                        have q1 := BoundCore.R_of_eq true _ _ (BoundCore.v_B s 1000000000)
                                                                                        have q2 := BoundCore.lt_of_dom s ({ n := 0, b := 0, t := 0, c := 2 }) ({ n := 0, b := 1000000000, t := 0, c := 1 }) rfl
                                                                                        have q3 := BoundCore.R_trans _ _ _ _ (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 2)) (Nat.le_of_lt q2)
                                                                                        have q4 := BoundCore.R_add s true (s.B (10 ^ 9)) 2 ({ n := 0, b := 1000000000, t := 0, c := 1 }) 1 1 q1 q3
                                                                                        have q5 := BoundCore.lt_of_dom s ({ n := 0, b := 1000000000, t := 0, c := 1 }) ({ n := 0, b := 10000000000, t := 0, c := 1 }) rfl
                                                                                        have q6 := BoundCore.R_of_eq true _ _ (BoundCore.v_B s 10000000000)
                                                                                        have q7 := BoundCore.R_add s true (s.B (10 ^ 9)) (s.B (10 ^ 10)) ({ n := 0, b := 10000000000, t := 0, c := 1 }) 1 1 (BoundCore.R_trans _ _ _ _ q1
                                                                                          (Nat.le_of_lt q5)) q6
                                                                                        have q8 := BoundCore.le_of_zeros s ({ n := 0, b := 0, t := 0, c := 0 }) ({ n := 0, b := 10000000000, t := 0, c := 0 })
                                                                                        have q9 := BoundCore.R_trans _ _ _ (BoundCore.v s { n := 0, b := 10000000000, t := 0, c := 0 }) (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 0)) q8
                                                                                        have q10 := BoundCore.R_add _ _ _ _ ({ n := 0, b := 10000000000, t := 0, c := 2 }) _ _ q7 q9
                                                                                        have q11 := BoundCore.lt_of_dom s ({ n := 0, b := 0, t := 0, c := 1 }) ({ n := 0, b := 10000000000, t := 0, c := 1 }) rfl
                                                                                        have q12 := BoundCore.R_trans _ _ _ _ (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 1)) (Nat.le_of_lt q11)
                                                                                        have q13 := BoundCore.R_add _ _ _ _ ({ n := 0, b := 10000000000, t := 0, c := 3 }) _ _ (BoundCore.R_add _ _ _ _ _ _ _ q10 q12) q12
                                                                                        have q14 := BoundCore.lt_of_dom s ({ n := 0, b := 0, t := 0, c := 2 }) ({ n := 0, b := 10000000000, t := 0, c := 1 }) rfl
                                                                                        have q15 := BoundCore.R_trans _ _ _ _ (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 2)) (Nat.le_of_lt q14)
                                                                                        have q16 := BoundCore.R_add _ _ _ _ ({ n := 0, b := 10000000000, t := 0, c := 4 }) _ _ q13 q15
                                                                                        have q17 := BoundCore.R_mul _ _ _ _ ({ n := 0, b := 1000000000, t := 0, c := 2 }) ({ n := 0, b := 10000000000, t := 0, c := 5 }) q4 q16
                                                                                        have q18 := BoundCore.lt_of_dom s ({ n := 0, b := 11000000000, t := 0, c := 10 }) ({ n := 0, b := 100000000000000000000, t := 0, c := 1 }) rfl
                                                                                        have q19 := BoundCore.R_of_eq false _ _ (BoundCore.v_B s 100000000000000000000)
                                                                                        exact @Nat.le_trans _ (BoundCore.v s { n := 0, b := 11000000000, t := 0, c := 10 }) _ q17 (Nat.le_trans (Nat.le_of_lt q18) q19)))
    exp_small := fun t => (h.exp_bound t).trans le
    charge := fun d => ?_
    charge_small := fun t d => (h.charge_bound t d).trans le
  }
  have bonus : Digits W src (Q+Z+0+1) (fun t => B.bonus B.offset t d) :=
    (Digits.ite anchor (offset d) zero).congr (by intro t; rw [Bus.bonus]; split <;> rfl)
  exact ((tile d).add bonus Q (fun t => h.charge_bound t d)).mono (by (set_option backward.isDefEq.respectTransparency false in
                                                                       have q1 := BoundCore.R_of_eq true _ _ (BoundCore.v_B s 1000000000)
                                                                       have q2 := BoundCore.lt_of_dom s ({ n := 0, b := 0, t := 0, c := 2 }) ({ n := 0, b := 1000000000, t := 0, c := 1 }) rfl
                                                                       have q3 := BoundCore.R_trans _ _ _ _ (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 2)) (Nat.le_of_lt q2)
                                                                       have q4 := BoundCore.R_add s true (s.B (10 ^ 9)) 2 ({ n := 0, b := 1000000000, t := 0, c := 1 }) 1 1 q1 q3
                                                                       have q5 := BoundCore.lt_of_dom s ({ n := 0, b := 0, t := 0, c := 1 }) ({ n := 0, b := 1000000000000, t := 0, c := 1 }) rfl
                                                                       have q6 := BoundCore.R_trans _ _ _ _ (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 1)) (Nat.le_of_lt q5)
                                                                       have q7 := BoundCore.lt_of_dom s ({ n := 0, b := 1000000000, t := 0, c := 1 }) ({ n := 0, b := 1000000000000, t := 0, c := 1 }) rfl
                                                                       have q8 := BoundCore.R_of_eq true _ _ (BoundCore.v_B s 1000000000000)
                                                                       have q9 := BoundCore.R_add s true (s.B (10 ^ 9)) (s.B (10 ^ 12)) ({ n := 0, b := 1000000000000, t := 0, c := 1 }) 1 1 (BoundCore.R_trans _ _ _ _ q1 (Nat.le_of_lt q7)) q8
                                                                       have q10 := BoundCore.le_of_zeros s ({ n := 0, b := 0, t := 0, c := 0 }) ({ n := 0, b := 1000000000000, t := 0, c := 0 })
                                                                       have q11 := BoundCore.R_trans _ _ _ (BoundCore.v s { n := 0, b := 1000000000000, t := 0, c := 0 }) (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 0)) q10
                                                                       have q12 := BoundCore.R_add _ _ _ _ ({ n := 0, b := 1000000000000, t := 0, c := 2 }) _ _ q9 q11
                                                                       have q13 := BoundCore.R_add _ _ 1 _ ({ n := 0, b := 1000000000000, t := 0, c := 1 }) 1 _ q6 (BoundCore.R_add _ _ _ _ _ _ _ q12 q6)
                                                                       have q14 := BoundCore.lt_of_dom s ({ n := 0, b := 0, t := 0, c := 2 }) ({ n := 0, b := 1000000000000, t := 0, c := 1 }) rfl
                                                                       have q15 := BoundCore.R_trans _ _ _ _ (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 2)) (Nat.le_of_lt q14)
                                                                       have q16 := BoundCore.R_add _ _ _ _ ({ n := 0, b := 1000000000000, t := 0, c := 4 }) _ _ q13 q15
                                                                       have q17 := BoundCore.R_mul _ _ _ _ ({ n := 0, b := 1000000000, t := 0, c := 2 }) ({ n := 0, b := 1000000000000, t := 0, c := 5 }) q4 q16
                                                                       have q18 := BoundCore.lt_of_dom s ({ n := 0, b := 1001000000000, t := 0, c := 10 }) ({ n := 0, b := 100000000000000000000, t := 0, c := 1 }) rfl
                                                                       have q19 := BoundCore.R_of_eq false _ _ (BoundCore.v_B s 100000000000000000000)
                                                                       exact @Nat.le_trans _ (BoundCore.v s { n := 0, b := 1001000000000, t := 0, c := 10 }) _ q17 (Nat.le_trans (Nat.le_of_lt q18) q19)))

end Small
end Bus

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
