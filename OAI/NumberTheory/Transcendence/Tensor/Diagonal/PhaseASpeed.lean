-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseALoom
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DSLArithmetic
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bound

/-!
# Local descriptions through mesoscopic certification

A fast loom with small vertex labels and a cheap local test gives a
locally describable soup. The only changes are the separator certificate,
the peer environment, and socket charges. This is a bit-level check of
the costs.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
variable {flavor : Flavor} [Working flavor]

open Codec

set_option exponentiation.threshold 6000

abbrev Scale.loomBudget (s : Scale) := s.B (10^20)

namespace Loom

variable {s : Scale}

local notation "w" => s.mesoWidth
local notation "k" => s.loomBudget
local notation "cap" => s.B (10^200)

structure Fast (L : Loom s) (row : Codec L.R) : Prop where
  dim : Nat.card L.D ≤ s.B 1
  row_fast : row.Fast w k
  test : Test w row.env.src k L.test
  mark : Bit w row.src k L.mark
  label : (Soup.inputCodec s).Easy w row.src k L.label
  weight : Digits w row.src k L.weight
  exp : Digits w row.src k L.exp
  exp_small (r) : (L.exp r).natAbs ≤ 2^k
  charge (d) : Digits w row.src k (fun r => L.charge r d)
  charge_small (r d) : (L.charge r d).natAbs ≤ 2^k

variable {L : Loom s} {row : Codec L.R}

local notation "receipt" => bool.prod (Soup.inputCodec s)
local notation "names" => Codec.fin s.mesoNames

private theorem row_fast (h : L.Fast row) (P : L.CutParams)
    (hn : ∀ {σ : Type} {S : Signals σ} {f : σ → L.R}, row.Easy w S 0 f →
      (names).Easy w S 0 (fun i => P.name (f i))) :
    (((row.prod P.sep.codec).env).subtype P.good).Fast w cap := by
  let σ := Env P.Color
  let src := (row.prod P.sep.codec).env.src
  have self : (row.prod P.sep.codec).env.Easy w src 0 id := .id _
  have first : row.env.Easy w src 0 (fun e : σ => e.map Prod.fst) :=
    easy_env_iff.mpr ⟨self.self.fst, fun i => (self.nbr i).fst.fst.prod (self.nbr i).snd⟩
  have second : ((names).prod P.sep.codec).env.Easy w src 0
      (fun e : σ => e.map fun p => (P.name p.1,p.2)) :=
    easy_env_iff.mpr ⟨(hn self.self.fst).prod self.self.snd, fun i =>
      ((hn (self.nbr i).fst.fst).prod (self.nbr i).fst.snd).prod (self.nbr i).snd⟩
  have t := (h.test.comp first).and (P.sep.test_easy.comp second)
  exact (((h.row_fast.prod P.sep.fast).env).subtype t).mono (by
    simp only [Nat.mul_zero, Nat.zero_add]; (set_option backward.isDefEq.respectTransparency false in
                                             have q1 := BoundCore.R_add s true (Scale.loomBudget s) (Scale.mesoBudget s)
                                               ({ n := 0, b := 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) 1 1 (@BoundCore.R_trans _ _ _ _
                                               (@BoundCore.R_of_eq _ _ _ (@BoundCore.v_B s 100000000000000000000)) (@Nat.le_of_lt _ _ (@BoundCore.lt_of_dom s _ _ rfl))) (@BoundCore.R_of_eq _ _ _
                                               (@BoundCore.v_B s 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
                                             have q2 := BoundCore.lt_of_dom s ({ n := 0, b := 0, t := 0, c := 1 })
                                               ({ n := 0, b := 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) rfl
                                             have q3 := BoundCore.R_trans _ _ _ _ (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 1)) (Nat.le_of_lt q2)
                                             have q4 := BoundCore.R_add _ _ _ _ ({ n := 0, b := 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 2 }) _ _ q1 q3
                                             have q5 := BoundCore.R_mul _ _ _ _ _ ({ n := 0, b := 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 3 })
                                               (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 5)) q4
                                             have q6 := BoundCore.R_add s true (5 * (Scale.loomBudget s + Scale.mesoBudget s + 1)) 24
                                               ({ n := 0, b := 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 15 }) 15 1 q5 (@BoundCore.R_trans _ _ _ _
                                               (@BoundCore.R_of_eq _ _ _ (@BoundCore.v_lit s 24)) (@Nat.le_of_lt _ _ (@BoundCore.lt_of_dom s _ _ rfl)))
                                             have q7 := BoundCore.R_add _ _ _ _ ({ n := 0, b := 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 16 }) _ _ q6 q4
                                             have q8 := BoundCore.R_add _ _ _ _ ({ n := 0, b := 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 19 }) _ _ q7 q3
                                             have q9 := BoundCore.lt_of_dom s ({ n := 0, b := 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 20 })
                                               ({ n := 0, b := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) rfl
                                             have q10 := BoundCore.v_B s 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                                             have q11 := Nat.le_trans (Nat.le_of_lt q9) (BoundCore.R_of_eq false _ _ q10)
                                             exact @Nat.le_trans _ (BoundCore.v s { n := 0, b := 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 20 }) _ q8 q11))

private theorem ticket_easy {σ : Type} {S : Signals σ} {b : σ → Bool} {a : σ → s.pid × Bool}
    (hb : Bit w S k b) (ha : (Soup.inputCodec s).Easy w S k a)
    (v : Bool → ℤ) (hv : ∀ i, (v i).natAbs ≤ 1) :
    (receipt).Emits w S (k+1+(k+1)) (fun x => ticket (v (b x)) (a x)) := by
  have key (p : Bool) : (receipt).Easy w S (k+1) (fun x => (p,a x)) :=
    Easy.prod (.const _) (ha.mono (Nat.le_succ _))
  have bound (i) : (v i).natAbs ≤ 2^(k+1) := (hv i).trans (Nat.one_le_pow _ _ (by decide))
  exact Emits.add
    (.single (key true) (fun i => hb.map (fun j => (v j).testBit i))
      (fun x => bound _) (Nat.zero_lt_succ _))
    (.single (key false) (fun i => hb.map (fun j => (-v j).testBit i))
      (fun x => by simpa using bound (b x)) (Nat.zero_lt_succ _))

private theorem tiny_fast (h : L.Fast row) : (tiny L.D).Fast w k := by
  have len : (tiny L.D).len ≤ s.B 1 := by
    rw [len_tiny, Nat.clog_le_iff_le_pow (by decide)]
    exact h.dim.trans Nat.lt_two_pow_self.le
  exact (fast_short (len.trans ((show s.B 1 ≤ w by (set_option backward.isDefEq.respectTransparency false in
                                                    have q1 := BoundCore.lt_of_dom s ({ n := 0, b := 1, t := 0, c := 1 }) ({ n := 0, b := 1000, t := 0, c := 1 }) rfl
                                                    have q2 := BoundCore.R_of_eq false _ _ (BoundCore.v_B s 1000)
                                                    exact Nat.le_trans (BoundCore.R_of_eq true _ _ (BoundCore.v_B s 1)) (Nat.le_trans (Nat.le_of_lt q1) q2))).trans
    (le_max_right ..)))).mono (by (set_option backward.isDefEq.respectTransparency false in
                                   have q1 := @finiteD s L
                                   have q2 := BoundCore.R_trans true (Codec.len (tiny L.D)) (s.B 1) (BoundCore.v s { n := 0, b := 1, t := 0, c := 1 }) len (BoundCore.R_of_eq true _ _ (BoundCore.v_B s 1))
                                   have q3 := BoundCore.lt_of_dom s ({ n := 0, b := 0, t := 0, c := 1 }) ({ n := 0, b := 1, t := 0, c := 1 }) rfl
                                   have q4 := BoundCore.R_trans _ _ _ _ (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 1)) (Nat.le_of_lt q3)
                                   have q5 := BoundCore.R_add s true (Codec.len (tiny L.D)) 1 ({ n := 0, b := 1, t := 0, c := 1 }) 1 1 q2 q4
                                   have q6 := BoundCore.lt_of_dom s ({ n := 0, b := 1, t := 0, c := 2 }) ({ n := 0, b := 100000000000000000000, t := 0, c := 1 }) rfl
                                   have q7 := BoundCore.R_of_eq false _ _ (BoundCore.v_B s 100000000000000000000)
                                   exact @Nat.le_trans _ (BoundCore.v s { n := 0, b := 1, t := 0, c := 2 }) _ q5 (Nat.le_trans (Nat.le_of_lt q6) q7)))

private theorem fastA (h : L.Fast row) (P : L.CutParams)
    (hn : ∀ {σ : Type} {S : Signals σ} {f : σ → L.R}, row.Easy w S 0 f →
      (names).Easy w S 0 (fun i => P.name (f i))) :
    P.soup.FastA := by
  let color := row.prod P.sep.codec
  let dart := color.prod port
  let rowC := color.env.subtype P.good
  let coord := (receipt).sum ((tiny L.D).sum (dart.prod dart))
  have rk : row.len * 0 + k ≤ k := by rw [Nat.mul_zero, Nat.zero_add]
  have kc : k ≤ cap := by (set_option backward.isDefEq.respectTransparency false in
                           have q1 := BoundCore.R_of_eq true _ _ (BoundCore.v_B s 100000000000000000000)
                           have q2 := BoundCore.lt_of_dom s ({ n := 0, b := 100000000000000000000, t := 0, c := 1 })
                             ({ n := 0, b := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) rfl
                           have q3 := BoundCore.v_B s 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                           have q4 := Nat.le_trans (Nat.le_of_lt q2) (BoundCore.R_of_eq false _ _ q3)
                           exact Nat.le_trans q1 q4)
  have input : rowC.Easy w rowC.src 0 id := .id _
  have self : color.env.Easy w rowC.src 0 (fun r : P.Row => r.val) := input.val
  have base : row.Easy w rowC.src 0 P.base := self.self.fst
  refine ⟨{
    row := rowC
    key := names
    coord := coord
    row_fast := row_fast h P hn
    key_fast := ?_
    coord_fast := ?_
    key_easy := (P.sep.key_easy.comp self.self.snd).mono (by
      rw [Nat.mul_zero, Nat.zero_add]; (set_option backward.isDefEq.respectTransparency false in
                                        have q1 := BoundCore.v_B s 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                                        have q2 := BoundCore.lt_of_dom s ({ n := 0, b := 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 })
                                          ({ n := 0, b := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) rfl
                                        have q3 := BoundCore.v_B s 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                                        have q4 := Nat.le_trans (Nat.le_of_lt q2) (BoundCore.R_of_eq false _ _ q3)
                                        exact Nat.le_trans (BoundCore.R_of_eq true _ _ q1) q4))
    threshold_easy := .const false
    weight_easy := (h.weight.comp base).mono (rk.trans kc)
    exp_small := fun r => (h.exp_small _).trans (Nat.pow_le_pow_right (by decide) kc)
    exp_easy := (h.exp.comp base).mono (rk.trans kc)
    charge_emits := ?_
    ext_emits := ?_
  }⟩
  · have clog : Nat.clog 2 s.mesoNames ≤ s.loomBudget :=
      (Nat.clog_le_iff_le_pow (by decide)).mpr le_rfl
    exact (fast_fin _).mono (by (set_option backward.isDefEq.respectTransparency false in
                                 have q1 := BoundCore.R_of_eq true _ _ (BoundCore.v_B s 100000000000000000000)
                                 have q2 := BoundCore.R_trans true (Nat.clog 2 (Scale.mesoNames s)) (Scale.loomBudget s) (BoundCore.v s { n := 0, b := 100000000000000000000, t := 0, c := 1 }) clog q1
                                 have q3 := BoundCore.lt_of_dom s ({ n := 0, b := 0, t := 0, c := 3 }) ({ n := 0, b := 100000000000000000000, t := 0, c := 1 }) rfl
                                 have q4 := BoundCore.R_trans _ _ _ _ (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 3)) (Nat.le_of_lt q3)
                                 have q5 := BoundCore.R_add s true (Nat.clog 2 (Scale.mesoNames s)) 3 ({ n := 0, b := 100000000000000000000, t := 0, c := 1 }) 1 1 q2 q4
                                 have q6 := BoundCore.R_mul _ _ _ _ ({ n := 0, b := 100000000000000000000, t := 0, c := 2 }) _ q5 (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 3))
                                 have q7 := BoundCore.lt_of_dom s ({ n := 0, b := 100000000000000000000, t := 0, c := 6 })
                                   ({ n := 0, b := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) rfl
                                 have q8 := BoundCore.v_B s 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                                 have q9 := Nat.le_trans (Nat.le_of_lt q7) (BoundCore.R_of_eq false _ _ q8)
                                 exact @Nat.le_trans _ (BoundCore.v s { n := 0, b := 100000000000000000000, t := 0, c := 6 }) _ q6 q9))
  · have r : (receipt).Fast w k :=
      (fast_bool.prod ((fast_word _).prod fast_bool)).mono (by rw [Nat.card_fin]; (set_option backward.isDefEq.respectTransparency false in
                                                                                   have q1 := BoundCore.lt_of_dom s ({ n := 0, b := 0, t := 0, c := 1 }) ({ n := 0, b := 1000000, t := 0, c := 1 }) rfl
                                                                                   have q2 := BoundCore.R_trans _ _ _ _ (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 1)) (Nat.le_of_lt q1)
                                                                                   have q3 := BoundCore.R_of_eq true _ _ (BoundCore.v_B s 1000000)
                                                                                   have q4 := BoundCore.R_add s true (Scale.L s) 1 ({ n := 0, b := 1000000, t := 0, c := 1 }) 1 1 q3 q2
                                                                                   have q5 := BoundCore.R_add _ _ _ _ ({ n := 0, b := 1000000, t := 0, c := 2 }) _ _ q4 q2
                                                                                   have q6 := BoundCore.R_add _ _ 1 _ ({ n := 0, b := 1000000, t := 0, c := 1 }) 1 _ q2 q5
                                                                                   have q7 := BoundCore.R_add _ _ _ _ ({ n := 0, b := 1000000, t := 0, c := 4 }) _ _ q6 q2
                                                                                   have q8 := BoundCore.lt_of_dom s ({ n := 0, b := 1000000, t := 0, c := 5 }) ({ n := 0, b := 100000000000000000000, t := 0, c := 1 }) rfl
                                                                                   have q9 := BoundCore.R_of_eq false _ _ (BoundCore.v_B s 100000000000000000000)
                                                                                   exact @Nat.le_trans _ (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 5 }) _ q7 (Nat.le_trans (Nat.le_of_lt q8) q9)))
    have d := (h.row_fast.prod P.sep.fast).prod fast_port
    exact (r.sum ((tiny_fast h).sum (d.prod d))).mono (by (set_option backward.isDefEq.respectTransparency false in
                                                           let q1 := Scale.loomBudget s
                                                           have q2 := BoundCore.R_add s true q1 (Scale.mesoBudget s)
                                                             ({ n := 0, b := 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) 1 1 (@BoundCore.R_trans _ _ _ _
                                                             (@BoundCore.R_of_eq _ _ _ (@BoundCore.v_B s 100000000000000000000)) (@Nat.le_of_lt _ _ (@BoundCore.lt_of_dom s _ _ rfl))) (@BoundCore.R_of_eq _ _ _
                                                             (@BoundCore.v_B s 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
                                                           have q3 := BoundCore.lt_of_dom s ({ n := 0, b := 0, t := 0, c := 1 })
                                                             ({ n := 0, b := 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) rfl
                                                           have q4 := BoundCore.R_trans _ _ _ _ (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 1)) (Nat.le_of_lt q3)
                                                           have q5 := BoundCore.R_add _ _ _ _ ({ n := 0, b := 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 2 }) _ _ q2 q4
                                                           have q6 := BoundCore.lt_of_dom s ({ n := 0, b := 0, t := 0, c := 3 })
                                                             ({ n := 0, b := 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) rfl
                                                           have q7 := BoundCore.R_trans _ _ _ _ (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 3)) (Nat.le_of_lt q6)
                                                           have q8 := BoundCore.R_add _ _ _ _ ({ n := 0, b := 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 3 }) _ _ q5 q7
                                                           have q9 := BoundCore.R_add _ _ _ _ ({ n := 0, b := 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 4 }) _ _ q8 q4
                                                           have q10 := BoundCore.R_add _ _ _ _
                                                             ({ n := 0, b := 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 5 }) _ _ q9 q9
                                                           have q11 := BoundCore.R_add _ _ _ _
                                                             ({ n := 0, b := 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 10 }) _ _ q10 q4
                                                           have q12 := BoundCore.R_of_eq true _ _ (BoundCore.v_B s 100000000000000000000)
                                                           have q13 := BoundCore.lt_of_dom s ({ n := 0, b := 100000000000000000000, t := 0, c := 1 })
                                                             ({ n := 0, b := 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) rfl
                                                           have q14 := BoundCore.R_add _ _ q1 _ ({ n := 0, b := 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) 1 _
                                                             (BoundCore.R_trans _ _ _ _ q12 (Nat.le_of_lt q13)) q11
                                                           have q15 := BoundCore.R_mul _ _ _ _ _ ({ n := 0, b := 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 12 })
                                                             (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 3)) q14
                                                           let q16 := q1 + Scale.mesoBudget s + 1 + 3 + 1
                                                           let q17 := 3 * (q1 + (q16 + q16 + 1))
                                                           have q18 := BoundCore.R_add s true q17 5
                                                             ({ n := 0, b := 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 36 }) 36 1 q15 (@BoundCore.R_trans _ _ _ _
                                                             (@BoundCore.R_of_eq _ _ _ (@BoundCore.v_lit s 5)) (@Nat.le_of_lt _ _ (@BoundCore.lt_of_dom s _ _ rfl)))
                                                           have q19 := BoundCore.R_add _ _ q1 _ ({ n := 0, b := 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) 1 _
                                                             (BoundCore.R_trans _ _ _ _ q12 (Nat.le_of_lt q13)) q18
                                                           have q20 := BoundCore.R_mul _ _ _ _ _ ({ n := 0, b := 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 38 })
                                                             (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 3)) q19
                                                           have q21 := BoundCore.R_add s true (3 * (q1 + (q17 + 5))) 5
                                                             ({ n := 0, b := 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 114 }) 114 1 q20 (@BoundCore.R_trans _ _ _ _
                                                             (@BoundCore.R_of_eq _ _ _ (@BoundCore.v_lit s 5)) (@Nat.le_of_lt _ _ (@BoundCore.lt_of_dom s _ _ rfl)))
                                                           have q22 := BoundCore.lt_of_dom s ({ n := 0, b := 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 115 })
                                                             ({ n := 0, b := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) rfl
                                                           have q23 := BoundCore.v_B s 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                                                           have q24 := Nat.le_trans (Nat.le_of_lt q22) (BoundCore.R_of_eq false _ _ q23)
                                                           exact @Nat.le_trans _ (BoundCore.v s { n := 0, b := 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 115 }) _ q21 q24))
  · let := Fintype.ofFinite L.D
    have m := ticket_easy ((h.mark.comp base).mono rk) ((h.label.comp base).mono rk)
      (fun b => if b then 1 else 0) (by decide)
    have c : (tiny L.D).Emits w rowC.src k (fun r => L.charge (P.base r)) :=
      Emits.dense (fun d => ((h.charge d).comp base).mono rk)
        (fun r d => h.charge_small _ _) (by rw [← Nat.card_eq_fintype_card]; (set_option backward.isDefEq.respectTransparency false in
                                                                              have q1 := BoundCore.R_trans true (Nat.card L.D) (s.B 1) (BoundCore.v s { n := 0, b := 1, t := 0, c := 1 }) (Fast.dim h) (BoundCore.R_of_eq true _ _
                                                                                (BoundCore.v_B s 1))
                                                                              have q2 := BoundCore.lt_of_dom s ({ n := 0, b := 1, t := 0, c := 1 }) ({ n := 0, b := 100000000000000000000, t := 0, c := 1 }) rfl
                                                                              have q3 := BoundCore.R_of_eq false _ _ (BoundCore.v_B s 100000000000000000000)
                                                                              exact Nat.le_trans q1 (Nat.le_trans (Nat.le_of_lt q2) q3)))
    have p (i) : (dart.prod dart).Easy w rowC.src 1 (fun r => P.sock r i) :=
      ((self.self.prod (.const i)).prod (self.nbr i)).mono (by decide)
    exact (m.sumElim (c.sumElim (emits_socketCharge p le_rfl))).mono (by (set_option backward.isDefEq.respectTransparency false in
                                                                          have q1 := BoundCore.R_of_eq true _ _ (BoundCore.v_B s 100000000000000000000)
                                                                          have q2 := BoundCore.lt_of_dom s ({ n := 0, b := 0, t := 0, c := 1 }) ({ n := 0, b := 100000000000000000000, t := 0, c := 1 }) rfl
                                                                          have q3 := BoundCore.R_trans _ _ _ _ (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 1)) (Nat.le_of_lt q2)
                                                                          have q4 := BoundCore.R_add s true (Scale.loomBudget s) 1 ({ n := 0, b := 100000000000000000000, t := 0, c := 1 }) 1 1 q1 q3
                                                                          have q5 := BoundCore.R_add _ _ _ _ ({ n := 0, b := 100000000000000000000, t := 0, c := 2 }) _ _ q4 q4
                                                                          have q6 := BoundCore.R_add s true 1 1 ({ n := 0, b := 0, t := 0, c := 1 }) 1 1 (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 1)) (BoundCore.R_of_eq true _ _
                                                                            (BoundCore.v_lit s 1))
                                                                          have q7 := BoundCore.R_mul _ _ _ _ _ ({ n := 0, b := 0, t := 0, c := 2 }) (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 4)) q6
                                                                          have q8 := BoundCore.lt_of_dom s ({ n := 0, b := 0, t := 0, c := 8 }) ({ n := 0, b := 100000000000000000000, t := 0, c := 1 }) rfl
                                                                          have q9 := BoundCore.R_trans _ _ (BoundCore.v s { n := 0, b := 0, t := 0, c := 8 }) _ q7 (Nat.le_of_lt q8)
                                                                          have q10 := BoundCore.R_add s true (Scale.loomBudget s) (4 * (1 + 1)) ({ n := 0, b := 100000000000000000000, t := 0, c := 1 }) 1 1 q1 q9
                                                                          have q11 := BoundCore.R_add _ _ _ _ ({ n := 0, b := 100000000000000000000, t := 0, c := 4 }) _ _ q5 q10
                                                                          have q12 := BoundCore.lt_of_dom s ({ n := 0, b := 100000000000000000000, t := 0, c := 6 })
                                                                            ({ n := 0, b := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) rfl
                                                                          have q13 := BoundCore.v_B s 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                                                                          have q14 := Nat.le_trans (Nat.le_of_lt q12) (BoundCore.R_of_eq false _ _ q13)
                                                                          exact @Nat.le_trans _ (BoundCore.v s { n := 0, b := 100000000000000000000, t := 0, c := 6 }) _ q11 q14))
  · exact ((ticket_easy (.const true) (.id _) (fun _ => -1) (by decide)).inl _).mono
      (by (set_option backward.isDefEq.respectTransparency false in
           have q1 := BoundCore.R_of_eq true _ _ (BoundCore.v_B s 100000000000000000000)
           have q2 := BoundCore.lt_of_dom s ({ n := 0, b := 0, t := 0, c := 1 }) ({ n := 0, b := 100000000000000000000, t := 0, c := 1 }) rfl
           have q3 := BoundCore.R_trans _ _ _ _ (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 1)) (Nat.le_of_lt q2)
           have q4 := BoundCore.R_add s true (Scale.loomBudget s) 1 ({ n := 0, b := 100000000000000000000, t := 0, c := 1 }) 1 1 q1 q3
           have q5 := BoundCore.R_add _ _ _ _ ({ n := 0, b := 100000000000000000000, t := 0, c := 2 }) _ _ q4 q4
           have q6 := BoundCore.lt_of_dom s ({ n := 0, b := 100000000000000000000, t := 0, c := 4 })
             ({ n := 0, b := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) rfl
           have q7 := BoundCore.v_B s 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
           have q8 := Nat.le_trans (Nat.le_of_lt q6) (BoundCore.R_of_eq false _ _ q7)
           exact @Nat.le_trans _ (BoundCore.v s { n := 0, b := 100000000000000000000, t := 0, c := 4 }) _ q5 q8))

theorem exists_soup [HasMeso] (h : L.Fast row) (hr : L.Regular) :
    ∃ A : Soup s, A.SmallA ∧ A.FastA ∧ ∀ x, A.val x = L.val x := by
  have hm : 2^row.len ≤ s.mesoNames :=
    Nat.pow_le_pow_right (by decide) h.row_fast.len_le
  obtain ⟨sep⟩ := HasMeso.scheme s
  let P : L.CutParams := ⟨sep, row.embedFin hm⟩
  exact ⟨P.soup, P.smallA hr h.dim, fastA h P ((easy_embedFin_iff hm).mpr), P.soup_val hr⟩

end Loom

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
