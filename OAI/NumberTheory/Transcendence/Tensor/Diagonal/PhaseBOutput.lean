-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseBRows
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.Final
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SoupCalculus
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bound
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Second cut of the tensor diagonal: assembling the smaller soup

The public coordinates, gate dimensions and volume check are
global. The root count check is local to a key. All remaining checks
are local to a worker, i.e. key and packet count.

This file constructs the output soup `Stage.output`, and proves
its value is exactly the sum of compressed bundle values. The
re-indexing lemma is `Jobs.Faithful.tally`: the heart here is the
iff for validity at each aggregate (`aggregate_valid`) and the
ability to read out a kit execution in each valid worker fiber
(`localize`, using `Rows`).

The second half checks fast local description of this smaller soup;
we finally deduce phase B.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
variable {flavor : Flavor} [Working flavor]

open Classical

set_option exponentiation.threshold 6000

/-! ### Row statistics -/

private theorem total_at {X C : Type} (q : X → C → ℤ) (m : Multiset X) (c : C) :
    Jobs.total q m c = Jobs.total (fun r => q r c) m := by
  obtain ⟨V, _, f, rfl⟩ := Multiset.exists_tab m
  simp only [Jobs.total, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    Multiset.map_tab, Multiset.sum_tab, Finset.sum_apply]

private theorem total_mix {X : Type} (p q : X → ℤ) (a : ℤ) (m : Multiset X) :
    Jobs.total (fun r => p r + a * q r) m = Jobs.total p m + a * Jobs.total q m := by
  obtain ⟨V, _, f, rfl⟩ := Multiset.exists_tab m
  simp [Jobs.total, Multiset.sum_tab, Finset.mul_sum]

namespace Stage

variable {s : Scale} {A : Starter s} (E : Stage A)

def post (r : E.Row) : A.Public → ℤ :=
  if E.Anchor (E.tile r) then postAt (E.packet r).1 (E.packet r).2.val else 0

def unitCharge (r : E.Row) : ℤ :=
  if E.Anchor (E.tile r) then 1 else 0

def fee (t : E.Tile) := (E.kit t.1).charge t.2

def score (t : E.Tile) := (E.kit t.1).wt t.2

def mix (r : E.Row) (d : E.C.D) (a : ℤ) :=
  E.fee (E.tile r) d + a * E.post r A.hot

abbrev aggregate := Jobs.aggregate E.emit

variable (p : A.Profile) (v : Jobs.Choices E.State p)

theorem total_post (c : A.Public) :
    Jobs.total (fun r => E.post r c) (E.aggregate p v) = A.net p c := by
  rw [← total_at, aggregate, Jobs.aggregate, map_sum]
  refine congrFun (Finset.sum_congr rfl fun j _ => ?_) c
  exact E.anchor_sum _ (v j) (fun a => postAt a.1 a.2.val)

theorem total_unit :
    Jobs.total E.unitCharge (E.aggregate p v) = (Capsule.volume p : ℤ) := by
  rw [aggregate, Jobs.aggregate, map_sum, Capsule.volume, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simpa [Capsule.length] using! E.anchor_sum _ (v j) (fun _ => (1:ℤ))

theorem total_fee :
    Jobs.total (fun r => E.fee (E.tile r)) (E.aggregate p v) = E.cost p v := by
  rw [aggregate, Jobs.aggregate, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (((v j).rows.map _).map _).sum = _
  rw [Multiset.map_map]
  rfl

theorem total_blend (d : E.C.D) (a : ℤ) :
    Jobs.total (fun r => E.mix r d a) (E.aggregate p v) =
      E.cost p v d + a * A.temperature p := by
  unfold mix
  rw [total_mix, total_post, ← total_at, total_fee]
  rfl

/-! ### The soup -/

local instance colorFinite : Finite E.Color := by
  let aux (n) : Finite (E.kit n).K := (E.C.tiny n).finiteKey
  exact inferInstance

abbrev Small := Option E.C.D
abbrev Coord := A.Public ⊕ E.Small ⊕ A.Key ⊕ (A.Worker × E.Local)

def tax (r : E.Row) (d : E.Small) : ℤ :=
  d.elim (E.unitCharge r) (fun a => E.mix r a (E.gate.slope a))

def offset (d : E.Small) : ℤ :=
  - d.elim (quota s : ℤ) E.gate.limit

def perKey (r : E.Row) := postAt (E.key r) (E.root (E.tile r))

def perWorker (r : E.Row) (u : A.Worker × E.Local) :=
  if u.1 = E.tag r then E.check r u.2 else 0

/-- The output rows are the decorated kit records.

Charge components:
* packets posted into the original public coordinates;
* grammar acceptance plus one volume coordinate, with constant offsets supplied
  at the exterior;
* key uniqueness via root count (threshold 1);
* per-worker check charges from `Rows` (threshold zero).

The output exponent adds the packet contribution to the kit fee exponent. -/
abbrev output : Soup s where
  Row := E.Row
  Coord := E.Coord
  Key := A.Key
  key := E.key
  cap := volume s * s.B 1
  charge r := Sum.elim (E.post r)
    (Sum.elim (E.tax r) (Sum.elim (E.perKey r) (E.perWorker r)))
  extCharge a b := Sum.elim (A.publicExt a b) (Sum.elim (once s E.offset a) 0)
  threshold := Sum.elim A.publicThreshold (Sum.elim (fun _ => false)
    (Sum.elim (fun _ => true) (fun _ => false)))
  exp r := E.mix r E.gate.τ 1
  weight r := E.score (E.tile r)
  weight_bound r := (E.kit _).cheap (E.tile r).2

theorem small : E.output.SmallB := by
  change volume s * s.B 1 ≤ _
  (set_option exponentiation.threshold 6000 in set_option backward.isDefEq.respectTransparency false in
   have q1 := BoundCore.R_mul _ _ (volume s) _
     ({ n := 1, b := 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) _
     (@BoundCore.R_mul s _ _ _ _ _ (@BoundCore.R_of_eq _ _ _ (@BoundCore.v_N s)) (@BoundCore.R_of_eq _ _ _
     (@BoundCore.v_B s 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
     (BoundCore.R_of_eq true _ _ (BoundCore.v_B s 1))
   have q2 := BoundCore.lt_of_dom s
     ({ n := 1, b := 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001, t := 0, c := 1 })
     ({ n := 1, b := 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) rfl
   have q3 := BoundCore.v_B s 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
   have q4 := BoundCore.R_of_eq ((false : Bool) :) (((s.B (peak - gap / 10)) : ℕ) :)
     (((BoundCore.v s { n := 0, b := 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) : ℕ) :) q3
   have q5 := BoundCore.R_mul _ _ _ _ _ _ (BoundCore.R_of_eq false _ _ (BoundCore.v_N s)) q4
   exact @Nat.le_trans _ (BoundCore.v s { n := 1, b := 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001, t := 0, c := 1 }) _ q1
     (Nat.le_trans (Nat.le_of_lt q2) q5))

def ChargesOK (x : s.Input) (m : Multiset E.Row) :=
  ∀ c, E.output.charges m c + ∑ a, E.output.extCharge a (x a) c ≤
    (E.output.threshold c).toNat

theorem charges_iff (x : s.Input) (m : Multiset E.Row) :
    E.ChargesOK x m ↔
      (∀ c, Jobs.total (fun r => E.post r c) m + ∑ a, A.publicExt a (x a) c ≤
        (A.publicThreshold c).toNat) ∧
      (∀ d, Jobs.total (fun r => E.tax r d) m + E.offset d ≤ 0) ∧
      (∀ k, Jobs.total (fun r => E.perKey r k) m ≤ 1) ∧
      ∀ u, Jobs.total (fun r => E.perWorker r u) m ≤ 0 := by
  change (∀ c, Jobs.total E.output.charge m c + _ ≤ _) ↔ _
  simp_rw [total_at]
  simp only [Coord, Sum.forall, Sum.elim_inl, Sum.elim_inr, sum_once, Pi.zero_apply,
    Finset.sum_const_zero, add_zero]
  rfl

theorem total_worker (m : Multiset E.Row) (w : A.Worker) (c : E.Local) :
    Jobs.total (fun r => E.perWorker r (w, c)) m =
      Jobs.total (fun r => E.check r c) (Jobs.fiber E.tag m w) := by
  simp only [Jobs.total, Jobs.fiber, AddMonoidHom.coe_mk, ZeroHom.coe_mk, sum_filter_post]
  simp only [perWorker, eq_comm (a := w)]
  congr 2
  funext r; split_ifs <;> rfl

private theorem roots_fiber (m : Multiset E.Row) (w : A.Worker) :
    E.roots (Jobs.fiber E.tag m w) ≤ Jobs.total (fun r => E.perKey r w.1) m := by
  simp only [roots, Jobs.total, Jobs.fiber, AddMonoidHom.coe_mk, ZeroHom.coe_mk, sum_filter_post]
  obtain ⟨V, _, f, rfl⟩ := Multiset.exists_tab m
  simp only [Multiset.map_tab, Multiset.sum_tab, perKey, postAt_apply]
  refine Finset.sum_le_sum fun a _ => ?_
  split
  · rename_i h; subst w; simp [tag]
  · split
    · exact E.root_nonneg _
    · exact le_rfl

theorem localize (x : s.Input) (m : Multiset E.Row) (h : E.output.Valid x m)
    (w : A.Worker) (hne : Jobs.fiber E.tag m w ≠ 0) :
    ∃ j, A.worker j = w ∧ ∃ v, E.emit j v = Jobs.fiber E.tag m w := by
  obtain ⟨_, _, hk, hw⟩ := (E.charges_iff x m).mp h.charges
  exact E.decode w _ hne (fun _ hr => ((Jobs.mem_fiber _).mp hr).2)
    ((E.roots_fiber ..).trans (hk _))
    (fun c => (E.total_worker m w c) ▸ hw (w, c))

/-! ### Validity of an aggregate -/

theorem worker_checks (hd : Jobs.Distinct A.worker p) (u : A.Worker × E.Local) :
    Jobs.total (fun r => E.perWorker r u) (E.aggregate p v) ≤ 0 := by
  rcases u with ⟨w, c⟩
  rw [total_worker]
  by_cases h : ∃ j : p, A.worker j.val = w
  · obtain ⟨j, rfl⟩ := h
    rw [aggregate, E.faithful.read hd]
    exact E.good_emit _ _ _
  · rw [aggregate, E.faithful.read_miss _ _ _ (not_exists.mp h), map_zero]

private theorem key_job (k : A.Key) (j : A.Job) (t : E.State j) :
    Jobs.total (fun r => E.perKey r k) (E.emit j t) =
      if k = j.key then 1 else 0 := by
  obtain ⟨V, _, f, hf⟩ := Multiset.exists_tab (E.emit j t)
  have hk (a : V) : E.key (f a) = j.key :=
    congrArg Prod.fst (E.emit_tagged j t _ (hf ▸ Multiset.mem_tab.mpr ⟨a, rfl⟩))
  rw [← E.roots_emit j t, ← hf]
  simp only [roots, Jobs.total, AddMonoidHom.coe_mk, ZeroHom.coe_mk, perKey,
    Multiset.map_tab, Multiset.sum_tab, postAt_apply, hk]
  split <;> simp_all

theorem key_checks :
    (∀ k, Jobs.total (fun r => E.perKey r k) (E.aggregate p v) ≤ 1) ↔
      Jobs.Distinct Capsule.key p := by
  simp only [aggregate, Jobs.aggregate, map_sum, key_job, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_le_one,
    Finset.card_le_one_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h _ _ e => h _ rfl e, fun h _ _ _ e f => h (e.symm.trans f)⟩

theorem tax_checks :
    (∀ d, Jobs.total (fun r => E.tax r d) (E.aggregate p v) + E.offset d ≤ 0) ↔
      Capsule.volume p ≤ quota s ∧ E.Accept p v := by
  simp only [Small, Option.forall, tax, offset, Option.elim_none, Option.elim_some,
    total_unit, total_blend, ← sub_eq_add_neg, sub_nonpos, Int.ofNat_le]
  rfl

theorem aggregate_charges (x : s.Input) (hd : Jobs.Distinct A.worker p) :
    E.ChargesOK x (E.aggregate p v) ↔ A.Allowed x p ∧ E.Accept p v := by
  rw [charges_iff, key_checks, tax_checks]
  simp_rw [total_post]
  exact ⟨fun ⟨a, ⟨vol, h⟩, d, _⟩ => ⟨⟨d, vol, a⟩, h⟩, fun ⟨hp, h⟩ =>
    ⟨hp.admits, ⟨hp.volume, h⟩, hp.distinct, E.worker_checks _ _ hd⟩⟩

theorem aggregate_size :
    (E.aggregate p v).card = ∑ j : p, (v j).rows.card := by
  simp [aggregate, Jobs.aggregate, Multiset.card_sum, emit]

theorem aggregate_exponent :
    E.output.exponent (E.aggregate p v) = E.exponent p v :=
  (E.total_blend p v _ _).trans (by rw [one_mul, add_comm]; rfl)

/-- Exact public validity at output = profile validity and gate acceptance.
In particular the bounds from compression give size and exponent
bounds, *conditional* on the RHS. -/
theorem aggregate_valid (x : s.Input) (hd : Jobs.Distinct A.worker p) :
    E.output.Valid x (E.aggregate p v) ↔ A.Allowed x p ∧ E.Accept p v := by
  refine ⟨fun hv => (E.aggregate_charges p v x hd).mp hv.charges, fun h => ?_⟩
  obtain ⟨hs, hl, hu⟩ := E.bounds h.1 h.2
  exact ⟨(E.aggregate_size p v).trans_le hs,
    hl.trans_eq (E.aggregate_exponent p v).symm,
    (E.aggregate_exponent p v).trans_le hu,
    (E.aggregate_charges p v x hd).mpr h⟩

theorem aggregate_term :
    E.output.term (E.aggregate p v) = E.term p v := by
  rw [Soup.term, aggregate_exponent, aggregate, Jobs.aggregate,
      Starter.weights_sum, term]
  refine congrArg (_ * ·) (congrArg Int.cast (Finset.prod_congr rfl fun j _ => ?_))
  rw [Soup.weights, emit, Multiset.map_map]
  rfl

/-- Reassembly, exactly. -/
theorem value_eq (x : s.Input) :
    E.output.val x = E.value x := by
  refine (E.faithful.tally _ _ (A.Allowed x) E.Accept (E.localize x)
    (fun p h _ _ e => h.distinct (congrArg Prod.fst e))
    (fun p hd v => E.aggregate_valid p v x hd)).trans ?_
  refine finsum_congr fun p => ?_
  rw [bundle_eq]
  exact finsum_congr fun _ => E.aggregate_term _ _

/-! ## Output complexity

Index is *very numerous*, but has very-short encoding; the same
for tiles, colors and local token queries. The key and packet, on
the other hand, may use bit strings much longer than the fan-in
budget, but they interact simply with the local fields.
-/

open Codec

abbrev w (s : Scale) := s.B 30000
abbrev budget (s : Scale) := s.B (10^600)

abbrev rawCodec : Codec E.Raw :=
  (A.data.key.prod (tiny E.Tile)).prod A.packetCodec

abbrev rowCodec : Codec E.Row := E.rawCodec.subtype E.Allowed

abbrev workerCodec (A : Starter s) := A.data.key.prod (tiny (Index s))

abbrev localCodec : Codec E.Local :=
  ((tiny E.Color).prod (tiny E.Color)).sum
    ((tiny (Index s)).prod (tiny (Query s)))

abbrev coordCodec : Codec E.Coord :=
  A.publicCodec.sum ((tiny E.Small).sum
    (A.data.key.sum ((workerCodec A).prod E.localCodec)))

private theorem short {X : Type} [Finite X]
    (h : Nat.card X ≤ 2 ^ s.B 20000) :
    (tiny X).Fast (w s) (s.B 21000) := by
  have hlen : Nat.clog 2 (Nat.card X) ≤ s.B 20000 :=
    (Nat.clog_le_iff_le_pow (by decide)).mpr h
  exact (fast_tiny _).mono (by (set_option backward.isDefEq.respectTransparency false in
                                have q1 := BoundCore.R_of_eq true _ _ (BoundCore.v_B s 20000)
                                have q2 := BoundCore.R_trans true (Nat.clog 2 (Nat.card X)) (s.B 20000) (BoundCore.v s { n := 0, b := 20000, t := 0, c := 1 }) hlen q1
                                have q3 := BoundCore.lt_of_dom s ({ n := 0, b := 0, t := 0, c := 3 }) ({ n := 0, b := 20000, t := 0, c := 1 }) rfl
                                have q4 := BoundCore.R_trans _ _ _ _ (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 3)) (Nat.le_of_lt q3)
                                have q5 := BoundCore.R_add s true (Nat.clog 2 (Nat.card X)) 3 ({ n := 0, b := 20000, t := 0, c := 1 }) 1 1 q2 q4
                                have q6 := BoundCore.R_mul _ _ _ _ ({ n := 0, b := 20000, t := 0, c := 2 }) _ q5 (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 3))
                                have q7 := BoundCore.lt_of_dom s ({ n := 0, b := 20000, t := 0, c := 6 }) ({ n := 0, b := 21000, t := 0, c := 1 }) rfl
                                have q8 := BoundCore.R_of_eq false _ _ (BoundCore.v_B s 21000)
                                exact @Nat.le_trans _ (BoundCore.v s { n := 0, b := 20000, t := 0, c := 6 }) _ q6 (Nat.le_trans (Nat.le_of_lt q7) q8)))

private theorem short_sigma {F : Index s → Type} [∀ n, Finite (F n)]
    (h : ∀ n, Nat.card (F n) ≤ 2 ^ s.B 10100) :
    Nat.card (Sigma F) ≤ 2 ^ s.B 20000 := by
  rw [Nat.card_sigma]
  refine (Finset.sum_le_sum (fun n _ => h n)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  (set_option backward.isDefEq.respectTransparency false in
   have q1 := BoundCore.L_B s 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
   have q2 := BoundCore.lt_of_dom s
     ({ n := 0, b := 0, t := 1, c := 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 })
     ({ n := 0, b := 10100, t := 0, c := 1 }) rfl
   have q3 := BoundCore.R_trans _ _ _ _ (BoundCore.R_of_eq true _ _ q1) (Nat.le_of_lt (BoundCore.two_lt q2))
   have q4 := BoundCore.R_of_eq true _ _ (BoundCore.v_B s 10100)
   have q5 := BoundCore.L_pow s true 2 (s.B 10100) ({ n := 0, b := 0, t := 0, c := 1 }) ({ n := 0, b := 10100, t := 0, c := 1 }) (BoundCore.L_lit_hi s 2 1 rfl) q4
   have q6 := BoundCore.L_mul s true (packetLimit s) (2 ^ s.B 10100) ({ n := 0, b := 10100, t := 0, c := 1 }) 1 1 q3 q5
   have q7 := BoundCore.lt_of_dom s ({ n := 0, b := 10100, t := 0, c := 2 }) ({ n := 0, b := 20000, t := 0, c := 1 }) rfl
   have q8 := BoundCore.R_of_eq false _ _ (BoundCore.v_B s 20000)
   have q9 := BoundCore.L_pow s false 2 (s.B 20000) ({ n := 0, b := 0, t := 0, c := 1 }) ({ n := 0, b := 20000, t := 0, c := 1 }) (BoundCore.L_lit_lo s 2 1 rfl) q8
   have q10 := Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt q7)) q9
   exact @Nat.le_trans _ (Nat.pow 2 (BoundCore.v s { n := 0, b := 10100, t := 0, c := 2 })) _ q6 q10)

private theorem tile_fast : (tiny E.Tile).Fast (w s) (s.B 21000) :=
  short (short_sigma (fun n => (E.C.tiny n).records))

private theorem tile_len : (tiny E.Tile).len ≤ max 4 (w s) := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   have q1 := BoundCore.R_of_eq true _ _ (BoundCore.v_B s 21000)
   have q2 := @Finite.of_fintype (Index s) (Fin.fintype (packetLimit s))
   have q5 := fun (q3 : Index s) => @Knit.finite (terminals q3) E.C.D ((kit E q3).toKnit)
   have q6 := @Finite.instSigma _ _ q2 q5
   have q7 := BoundCore.R_trans true (len (tiny (Tile E))) (s.B 21000) (BoundCore.v s { n := 0, b := 21000, t := 0, c := 1 }) (Fast.len_le (@tile_fast _ qi1 s A E)) q1
   have q8 := BoundCore.lt_of_dom s ({ n := 0, b := 21000, t := 0, c := 1 }) ({ n := 0, b := 30000, t := 0, c := 1 }) rfl
   have q9 := BoundCore.R_of_eq false _ _ (BoundCore.v_B s 30000)
   have q10 := BoundCore.R_trans false (max 4 (w s)) (w s) (BoundCore.v s { n := 0, b := 30000, t := 0, c := 1 }) (Nat.le_max_right 4 (w s)) q9
   exact Nat.le_trans q7 (Nat.le_trans (Nat.le_of_lt q8) q10))

private theorem small_card : Nat.card E.Small ≤ s.B 2 := by
  let := Fintype.ofFinite E.C.D
  rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   have q1 := @Grammar.Compression.dim _ qi1 s recutIndex 10000 (Index s) terminals E.S E.C
   have q2 := BoundCore.R_trans true (Nat.card E.C.D) (s.B 1) (BoundCore.v s { n := 0, b := 1, t := 0, c := 1 }) q1 (BoundCore.R_of_eq true _ _ (BoundCore.v_B s 1))
   have q3 := BoundCore.lt_of_dom s ({ n := 0, b := 0, t := 0, c := 1 }) ({ n := 0, b := 1, t := 0, c := 1 }) rfl
   have q4 := BoundCore.R_trans _ _ _ _ (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 1)) (Nat.le_of_lt q3)
   have q5 := BoundCore.R_add s true (Nat.card E.C.D) 1 ({ n := 0, b := 1, t := 0, c := 1 }) 1 1 q2 q4
   have q6 := BoundCore.lt_of_dom s ({ n := 0, b := 1, t := 0, c := 2 }) ({ n := 0, b := 2, t := 0, c := 1 }) rfl
   have q7 := Nat.le_trans (Nat.le_of_lt q6) (BoundCore.R_of_eq false _ _ (BoundCore.v_B s 2))
   exact @Nat.le_trans _ (BoundCore.v s { n := 0, b := 1, t := 0, c := 2 }) _ q5 q7)

private theorem query_card : Fintype.card (Query s) ≤ s.B (10^240) := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  (set_option backward.isDefEq.respectTransparency false in
   have qq1 := BoundCore.R_mul _ _ _ _ _ _ (@BoundCore.R_of_eq _ _ _
     (@BoundCore.v_B s 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
     (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 2))
   have qq2 := BoundCore.lt_of_dom s
     ({ n := 0, b := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 2 })
     ({ n := 0, b := 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) rfl
   have qq3 := BoundCore.v_B s 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
   have qq4 := Nat.le_trans (Nat.le_of_lt qq2) (BoundCore.R_of_eq false _ _ qq3)
   exact @Nat.le_trans _ (BoundCore.v s { n := 0, b := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 2 }) _ qq1 qq4)

private theorem widen : width s ≤ w s := by (set_option backward.isDefEq.respectTransparency false in
                                             have q1 := BoundCore.R_of_eq true _ _ (BoundCore.v_B s 1000)
                                             have q2 := BoundCore.lt_of_dom s ({ n := 0, b := 1000, t := 0, c := 1 }) ({ n := 0, b := 30000, t := 0, c := 1 }) rfl
                                             have q3 := BoundCore.R_of_eq false _ _ (BoundCore.v_B s 30000)
                                             exact Nat.le_trans q1 (Nat.le_trans (Nat.le_of_lt q2) q3))

private theorem coord_fast : E.coordCodec.Fast (w s) (budget s) := by
  have C : (tiny E.Color).Fast (w s) (s.B 21000) := by
    let aux (n) : Finite (E.kit n).K := (E.C.tiny n).finiteKey
    exact short (short_sigma (fun n => (E.C.tiny n).alphabet))
  have I : (tiny (Index s)).Fast (w s) (s.B 21000) :=
    short (by rw [Nat.card_fin]; (set_option backward.isDefEq.respectTransparency false in
                                  have q1 := BoundCore.R_of_eq false _ _ (BoundCore.v_B s 20000)
                                  have q2 := BoundCore.L_pow s false 2 (s.B 20000) ({ n := 0, b := 0, t := 0, c := 1 }) ({ n := 0, b := 20000, t := 0, c := 1 }) (BoundCore.L_lit_lo s 2 1 rfl) q1
                                  have q3 := BoundCore.lt_of_dom s
                                    ({ n := 0, b := 0, t := 1, c := 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 })
                                    ({ n := 0, b := 20000, t := 0, c := 1 }) rfl
                                  have q4 := Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt q3)) q2
                                  have q5 := BoundCore.L_B s 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                                  exact Nat.le_trans (BoundCore.R_of_eq true _ _ q5) q4))
  have D : (tiny E.Small).Fast (w s) (s.B 21000) :=
    short (by (set_option backward.isDefEq.respectTransparency false in
               rename_i qi1
               have q1 := BoundCore.R_trans true (Nat.card (Small E)) (s.B 2) (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 1, c := 2 })) (@small_card _ qi1 s A E) (BoundCore.R_of_eq true _ _ (BoundCore.L_B s 2))
               have q2 := BoundCore.lt_of_dom s ({ n := 0, b := 0, t := 1, c := 2 }) ({ n := 0, b := 20000, t := 0, c := 1 }) rfl
               have q3 := BoundCore.R_of_eq false _ _ (BoundCore.v_B s 20000)
               have q4 := BoundCore.L_pow s false 2 (s.B 20000) ({ n := 0, b := 0, t := 0, c := 1 }) ({ n := 0, b := 20000, t := 0, c := 1 }) (BoundCore.L_lit_lo s 2 1 rfl) q3
               have q5 := Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt q2)) q4
               exact Nat.le_trans q1 q5))
  have Q : (tiny (Query s)).Fast (w s) (s.B 21000) :=
    short (by rw [Nat.card_eq_fintype_card]; (set_option backward.isDefEq.respectTransparency false in
                                              have q1 := BoundCore.R_of_eq false _ _ (BoundCore.v_B s 20000)
                                              have q2 := BoundCore.L_pow s false 2 (s.B 20000) ({ n := 0, b := 0, t := 0, c := 1 }) ({ n := 0, b := 20000, t := 0, c := 1 }) (BoundCore.L_lit_lo s 2 1 rfl) q1
                                              have q3 := BoundCore.lt_of_dom s
                                                ({ n := 0, b := 0, t := 1, c := 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 })
                                                ({ n := 0, b := 20000, t := 0, c := 1 }) rfl
                                              have q4 := Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt q3)) q2
                                              have q5 := BoundCore.R_trans true (Fintype.card (Query s)) (s.B (10 ^ 240)) (Nat.pow 2
                                                (BoundCore.v s { n := 0, b := 0, t := 1, c := 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 }))
                                                (@query_card s) (@BoundCore.R_of_eq _ _ _
                                                (@BoundCore.L_B s 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
                                              exact Nat.le_trans q5 q4))
  have L := (C.prod C).sum (I.prod Q)
  have K := A.data.key_fast.widen widen
  exact ((A.public_fast.widen widen).sum (D.sum (K.sum ((K.prod I).prod L)))).mono
    (by (set_option backward.isDefEq.respectTransparency false in
         let q1 := s.B 21000
         have q2 := BoundCore.R_add s true (fuel s) q1
           ({ n := 0, b := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) 1 1
           (@BoundCore.R_of_eq _ _ _ (@BoundCore.v_B s 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
           (@BoundCore.R_trans _ _ _ _ (@BoundCore.R_of_eq _ _ _ (@BoundCore.v_B s 21000)) (@Nat.le_of_lt _ _ (@BoundCore.lt_of_dom s _ _ rfl)))
         have q3 := BoundCore.lt_of_dom s ({ n := 0, b := 0, t := 0, c := 1 })
           ({ n := 0, b := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) rfl
         have q4 := BoundCore.R_trans _ _ _ _ (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 1)) (Nat.le_of_lt q3)
         have q5 := BoundCore.R_add _ _ _ _
           ({ n := 0, b := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 2 }) _ _ q2 q4
         have q6 := BoundCore.R_of_eq true _ _ (BoundCore.v_B s 21000)
         have q7 := BoundCore.R_add s true q1 q1 ({ n := 0, b := 21000, t := 0, c := 1 }) 1 1 q6 q6
         have q8 := BoundCore.lt_of_dom s ({ n := 0, b := 0, t := 0, c := 1 }) ({ n := 0, b := 21000, t := 0, c := 1 }) rfl
         have q9 := BoundCore.R_trans _ _ _ _ (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 1)) (Nat.le_of_lt q8)
         have q10 := BoundCore.R_add _ _ _ _ ({ n := 0, b := 21000, t := 0, c := 2 }) _ _ q7 q9
         have q11 := BoundCore.R_add _ _ _ _ ({ n := 0, b := 21000, t := 0, c := 3 }) _ _ q10 q10
         have q12 := BoundCore.R_mul _ _ _ _ _ ({ n := 0, b := 21000, t := 0, c := 6 }) (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 3)) q11
         have q13 := BoundCore.lt_of_dom s ({ n := 0, b := 0, t := 0, c := 5 }) ({ n := 0, b := 21000, t := 0, c := 1 }) rfl
         have q14 := BoundCore.R_trans _ _ _ _ (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 5)) (Nat.le_of_lt q13)
         let q15 := q1 + q1 + 1
         let q16 := 3 * (q15 + q15)
         have q17 := BoundCore.R_add s true q16 5 ({ n := 0, b := 21000, t := 0, c := 18 }) 18 1 q12 q14
         have q18 := BoundCore.lt_of_dom s ({ n := 0, b := 21000, t := 0, c := 19 })
           ({ n := 0, b := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) rfl
         have q19 := BoundCore.R_trans _ _ (BoundCore.v s { n := 0, b := 21000, t := 0, c := 19 }) _ q17 (Nat.le_of_lt q18)
         have q20 := BoundCore.R_add _ _ _ _
           ({ n := 0, b := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 3 }) _ _ q5 q19
         have q21 := BoundCore.R_add _ _ _ _
           ({ n := 0, b := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 4 }) _ _ q20 q4
         have q22 := BoundCore.R_add _ _ (fuel s) _
           ({ n := 0, b := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) 1 _
           (@BoundCore.R_of_eq _ _ _ (@BoundCore.v_B s 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) q21
         have q23 := BoundCore.R_mul _ _ _ _ _
           ({ n := 0, b := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 6 })
           (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 3)) q22
         let q24 := 3 * (fuel s + (fuel s + q1 + 1 + (q16 + 5) + 1))
         have q25 := BoundCore.R_add s true q24 5
           ({ n := 0, b := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 18 }) 18 1 q23
           (@BoundCore.R_trans _ _ _ _ (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 5)) (@Nat.le_of_lt _ _ (@BoundCore.lt_of_dom s _ _ rfl)))
         have q26 := BoundCore.lt_of_dom s ({ n := 0, b := 21000, t := 0, c := 1 })
           ({ n := 0, b := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) rfl
         have q27 := BoundCore.R_add _ _ q1 _
           ({ n := 0, b := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) 1 _
           (BoundCore.R_trans _ _ _ _ q6 (Nat.le_of_lt q26)) q25
         have q28 := BoundCore.R_mul _ _ _ _ _
           ({ n := 0, b := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 20 })
           (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 3)) q27
         let q29 := 3 * (q1 + (q24 + 5))
         have q30 := BoundCore.R_add s true q29 5
           ({ n := 0, b := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 60 }) 60 1 q28
           (@BoundCore.R_trans _ _ _ _ (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 5)) (@Nat.le_of_lt _ _ (@BoundCore.lt_of_dom s _ _ rfl)))
         have q31 := BoundCore.lt_of_dom s
           ({ n := 0, b := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 61 })
           ({ n := 0, b := 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) rfl
         have q32 := BoundCore.R_trans _ _
           (BoundCore.v s { n := 0, b := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 61 }) _ q30
           (Nat.le_of_lt q31)
         let q33 := q29 + 5
         have q34 := BoundCore.R_add s true (s.B (10 ^ 210)) q33
           ({ n := 0, b := 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) 1 1
           (@BoundCore.R_of_eq _ _ _ (@BoundCore.v_B s 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) q32
         have q35 := BoundCore.R_mul _ _ _ _ _
           ({ n := 0, b := 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 2 })
           (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 3)) q34
         have q36 := BoundCore.R_add s true (3 * (s.B (10 ^ 210) + q33)) 5
           ({ n := 0, b := 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 6 }) 6 1 q35
           (@BoundCore.R_trans _ _ _ _ (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 5)) (@Nat.le_of_lt _ _ (@BoundCore.lt_of_dom s _ _ rfl)))
         have q37 := BoundCore.lt_of_dom s
           ({ n := 0, b := 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 7 })
           ({ n := 0, b := 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) rfl
         have q38 := BoundCore.v_B s 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
         have q39 := Nat.le_trans (Nat.le_of_lt q37) (BoundCore.R_of_eq false _ _ q38)
         exact @Nat.le_trans _ (BoundCore.v s { n := 0, b := 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 7 }) _ q36 q39))

private theorem threshold_easy :
    Bit (w s) E.coordCodec.src (budget s) E.output.threshold := by
  exact (((A.data.threshold_easy.widen widen).sumElim (.const (k := 0) _)).sumElim
    ((Bit.const (k := 0) _).sumElim
      ((Bit.const (k := 0) _).sumElim (.const (k := 0) _)))).mono (by (set_option backward.isDefEq.respectTransparency false in
                                                                       have q1 := BoundCore.v_B s 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                                                                       have q2 := BoundCore.le_of_zeros s ({ n := 0, b := 0, t := 0, c := 0 })
                                                                         ({ n := 0, b := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 0 })
                                                                       have q3 := BoundCore.R_trans _ _ _
                                                                         (BoundCore.v s { n := 0, b := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 0 })
                                                                         (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 0)) q2
                                                                       have q4 := BoundCore.R_add s true (fuel s) 0
                                                                         ({ n := 0, b := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) 1 0
                                                                         (BoundCore.R_of_eq true _ _ q1) q3
                                                                       have q5 := BoundCore.lt_of_dom s ({ n := 0, b := 0, t := 0, c := 1 })
                                                                         ({ n := 0, b := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) rfl
                                                                       have q6 := BoundCore.R_trans _ _ _ _ (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 1)) (Nat.le_of_lt q5)
                                                                       have q7 := BoundCore.R_add _ _ _ _ ({ n := 0, b := 0, t := 0, c := 1 }) _ _ (@BoundCore.R_add s _ _ _ _ 0 1 (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 0))
                                                                         (@BoundCore.R_add s _ _ _ _ 0 1 (@BoundCore.R_add s _ _ _ _ 0 0 (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 0)) (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 0)))
                                                                         (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 1)))) (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 1))
                                                                       have q8 := BoundCore.lt_of_dom s ({ n := 0, b := 0, t := 0, c := 2 })
                                                                         ({ n := 0, b := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) rfl
                                                                       have q9 := BoundCore.R_trans _ _ (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) _ q7 (Nat.le_of_lt q8)
                                                                       have q10 := BoundCore.R_add _ _ _ _
                                                                         ({ n := 0, b := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 2 }) _ _
                                                                         (BoundCore.R_add _ _ _ _ _ _ _ q4 q6) q9
                                                                       have q11 := BoundCore.R_add _ _ _ _
                                                                         ({ n := 0, b := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 3 }) _ _ q10 q6
                                                                       have q12 := BoundCore.lt_of_dom s
                                                                         ({ n := 0, b := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 4 })
                                                                         ({ n := 0, b := 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) rfl
                                                                       have q13 := BoundCore.v_B s 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                                                                       have q14 := Nat.le_trans (Nat.le_of_lt q12) (BoundCore.R_of_eq false _ _ q13)
                                                                       exact @Nat.le_trans _ (BoundCore.v s { n := 0, b := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 4 }) _ q11 q14))

private theorem row_fast : E.rowCodec.Fast (w s) (budget s) := by
  have F := ((A.data.key_fast.widen widen).prod E.tile_fast).prod (A.packet_fast.widen widen)
  have h := Easy.id (w := w s) (k := 0) E.rawCodec
  refine (F.subtype (((h.fst.snd.gate_test E.tile_len E.Anchor).not).imp
    (h.snd.eq_const A.blank))).mono ?_
  rw [Nat.mul_zero]; (set_option backward.isDefEq.respectTransparency false in
                      have q1 := BoundCore.R_add s true (fuel s) (s.B 21000)
                        ({ n := 0, b := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) 1 1
                        (@BoundCore.R_of_eq _ _ _ (@BoundCore.v_B s 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
                        (@BoundCore.R_trans _ _ _ _ (@BoundCore.R_of_eq _ _ _ (@BoundCore.v_B s 21000)) (@Nat.le_of_lt _ _ (@BoundCore.lt_of_dom s _ _ rfl)))
                      have q2 := BoundCore.lt_of_dom s ({ n := 0, b := 0, t := 0, c := 1 })
                        ({ n := 0, b := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) rfl
                      have q3 := BoundCore.R_trans _ _ _ _ (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 1)) (Nat.le_of_lt q2)
                      have q4 := BoundCore.R_add _ _ _ _
                        ({ n := 0, b := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 2 }) _ _ q1 q3
                      have q5 := BoundCore.lt_of_dom s
                        ({ n := 0, b := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 3 })
                        ({ n := 0, b := 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) rfl
                      have q6 := BoundCore.R_trans _ _
                        (BoundCore.v s { n := 0, b := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 3 }) _ q4
                        (Nat.le_of_lt q5)
                      have q7 := BoundCore.R_add s true (fuel s + s.B 21000 + 1) (s.B (10 ^ 225))
                        ({ n := 0, b := 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) 1 1 q6
                        (@BoundCore.R_of_eq _ _ _ (@BoundCore.v_B s 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
                      have q8 := BoundCore.lt_of_dom s ({ n := 0, b := 0, t := 0, c := 1 })
                        ({ n := 0, b := 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) rfl
                      have q9 := BoundCore.R_trans _ _ _ _ (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 1)) (Nat.le_of_lt q8)
                      have q10 := BoundCore.R_add _ _ _ _
                        ({ n := 0, b := 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 2 }) _ _ q7 q9
                      have q11 := BoundCore.R_add s true 0 1 ({ n := 0, b := 0, t := 0, c := 0 }) 0 1 (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 0)) (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 1))
                      have q12 := BoundCore.R_add _ _ _ _ ({ n := 0, b := 0, t := 0, c := 1 }) _ _ q11 (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 1))
                      have q13 := BoundCore.lt_of_dom s ({ n := 0, b := 0, t := 0, c := 2 })
                        ({ n := 0, b := 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) rfl
                      have q14 := BoundCore.R_trans _ _ (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) _ q12 (Nat.le_of_lt q13)
                      have q15 := BoundCore.R_add s true 0 2 ({ n := 0, b := 0, t := 0, c := 0 }) 0 2 (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 0)) (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 2))
                      have q16 := BoundCore.R_trans true (len (Starter.packetCodec A)) (s.B (10 ^ 225))
                        (BoundCore.v s { n := 0, b := 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 })
                        (Fast.len_le (@Starter.packet_fast s A)) (@BoundCore.R_of_eq _ _ _
                        (@BoundCore.v_B s 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
                      have q17 := BoundCore.R_mul _ _ _ _ _ ({ n := 0, b := 0, t := 0, c := 2 }) q16 q15
                      have q18 := BoundCore.R_add s true (0 + 1 + 1) (len (Starter.packetCodec A) * (0 + 2))
                        ({ n := 0, b := 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) 1 2 q14 q17
                      have q19 := BoundCore.R_add _ _ _ _
                        ({ n := 0, b := 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 3 }) _ _ q18 q9
                      have q20 := BoundCore.R_add _ _ _ _
                        ({ n := 0, b := 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 3 }) _ _ q10 q19
                      have q21 := BoundCore.R_add _ _ _ _
                        ({ n := 0, b := 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 7 }) _ _ q20 q9
                      have q22 := BoundCore.lt_of_dom s
                        ({ n := 0, b := 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 8 })
                        ({ n := 0, b := 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) rfl
                      have q23 := BoundCore.v_B s 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                      have q24 := Nat.le_trans (Nat.le_of_lt q22) (BoundCore.R_of_eq false _ _ q23)
                      exact @Nat.le_trans _ (BoundCore.v s { n := 0, b := 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 8 }) _ q21 q24)

private theorem key_easy {k} : A.data.key.Easy (w s) E.rowCodec.src k E.key :=
  (Easy.id E.rowCodec).val.fst.fst

private theorem packet_easy {k} : A.packetCodec.Easy (w s) E.rowCodec.src k E.packet :=
  (Easy.id E.rowCodec).val.snd

private theorem tile_easy : (tiny E.Tile).Easy (w s) E.rowCodec.src 0 E.tile :=
  (Easy.id E.rowCodec).val.fst.snd

private theorem anchor_easy :
    Test (w s) E.rowCodec.src 1 (fun r => E.Anchor (E.tile r)) := by
  simpa only [Nat.mul_zero] using E.tile_easy.gate_test E.tile_len E.Anchor

private theorem any_tile {X : Type} {c : Codec X} (f : E.Tile → X) :
    c.Easy (w s) E.rowCodec.src 1 (fun r => f (E.tile r)) := by
  simpa only [Nat.mul_zero] using E.tile_easy.gate_easy (d := c) E.tile_len f

private theorem any_amount (f : E.Tile → ℤ) :
    Digits (w s) E.rowCodec.src 1 (fun r => f (E.tile r)) := by
  simpa only [Nat.mul_zero] using E.tile_easy.gate_digits E.tile_len f

/-! ### Gate fees -/

private theorem post_emits :
    A.publicCodec.Emits (w s) E.rowCodec.src (s.B (10^250)) E.post :=
  (Emits.ite E.anchor_easy (A.posting E.packet_easy) (Emits.zero (k := 0))).mono
    (by (set_option backward.isDefEq.respectTransparency false in
         have q1 := BoundCore.R_add s true 1 (amountFuel s)
           ({ n := 0, b := 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) 1 1
           (@BoundCore.R_trans _ _ _ _ (@BoundCore.R_of_eq _ _ _ (@BoundCore.v_lit s 1)) (@Nat.le_of_lt _ _ (@BoundCore.lt_of_dom s _ _ rfl))) (@BoundCore.R_of_eq _ _ _
           (@BoundCore.v_B s 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
         have q2 := BoundCore.le_of_zeros s ({ n := 0, b := 0, t := 0, c := 0 })
           ({ n := 0, b := 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 0 })
         have q3 := BoundCore.R_trans _ _ _
           (BoundCore.v s { n := 0, b := 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 0 })
           (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 0)) q2
         have q4 := BoundCore.R_add _ _ _ _
           ({ n := 0, b := 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 2 }) _ _ q1 q3
         have q5 := BoundCore.lt_of_dom s ({ n := 0, b := 0, t := 0, c := 1 })
           ({ n := 0, b := 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) rfl
         have q6 := BoundCore.R_trans _ _ _ _ (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 1)) (Nat.le_of_lt q5)
         have q7 := BoundCore.lt_of_dom s
           ({ n := 0, b := 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 3 })
           ({ n := 0, b := 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) rfl
         have q8 := BoundCore.v_B s 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
         have q9 := Nat.le_trans (Nat.le_of_lt q7) (BoundCore.R_of_eq false _ _ q8)
         exact @Nat.le_trans _ (BoundCore.v s { n := 0, b := 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 3 }) _
           (BoundCore.R_add _ _ _ _ _ _ _ q4 q6) q9))

private theorem mix_fast (d : E.C.D) {a : ℤ} (ha : |a| ≤ 1) :
    Digits (w s) E.rowCodec.src (s.B (10^300)) (fun r => E.mix r d a) ∧
      ∀ r, (E.mix r d a).natAbs ≤ 2 ^ s.B (10^270) := by
  have hm (r : E.Row) : (a * E.post r A.hot).natAbs ≤ 2 ^ s.B (10^260) := by
    have : a.natAbs ≤ 1 := by simpa [← Int.ofNat_le]
    rw [Int.natAbs_mul]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q1 := Emits.bound_two (@post_emits _ qi1 s A E) r (Starter.hot A)
     let q2 := s.B (10 ^ 250)
     have q3 := BoundCore.R_add s true q2 q2
       ({ n := 0, b := 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) 1 1
       (@BoundCore.R_of_eq _ _ _ (@BoundCore.v_B s 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
       (@BoundCore.R_of_eq _ _ _ (@BoundCore.v_B s 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
     let q4 := q2 + q2
     have q5 := BoundCore.L_pow s true 2 q4 ({ n := 0, b := 0, t := 0, c := 1 })
       ({ n := 0, b := 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 2 })
       (BoundCore.L_lit_hi s 2 1 rfl) q3
     let q6 := Nat.pow 2 (BoundCore.v s { n := 0, b := 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 2 })
     have q7 := BoundCore.R_trans true (Int.natAbs (post E r (Starter.hot A))) (2 ^ q4) q6 q1 q5
     have q8 := BoundCore.R_trans true (Int.natAbs a) 1 (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 })) this (BoundCore.L_lit_hi s 1 0 rfl)
     have q9 := BoundCore.le_of_zeros s ({ n := 0, b := 0, t := 0, c := 0 })
       ({ n := 0, b := 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 0 })
     have q10 := BoundCore.R_two true (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 })
       (BoundCore.v s { n := 0, b := 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 0 }) q9
     have q11 := BoundCore.L_mul s true (Int.natAbs a) (Int.natAbs (post E r (Starter.hot A)))
       ({ n := 0, b := 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 0 }) 0 2
       (BoundCore.R_trans _ _ _ _ q8 q10) q7
     have q12 := BoundCore.lt_of_dom s
       ({ n := 0, b := 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 2 })
       ({ n := 0, b := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) rfl
     have q13 := BoundCore.L_pow s false 2 (s.B (10 ^ 260)) ({ n := 0, b := 0, t := 0, c := 1 })
       ({ n := 0, b := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 })
       (BoundCore.L_lit_lo s 2 1 rfl) (@BoundCore.R_of_eq _ _ _
       (@BoundCore.v_B s 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
     have q14 := Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt q12)) q13
     exact @Nat.le_trans _ q6 _ q11 q14)
  have hf (t : E.Tile) : (E.fee t d).natAbs ≤ 2 ^ s.B 1 := by
    rw [← Int.ofNat_le, Int.natCast_natAbs, Int.natCast_pow]
    exact (E.C.tiny _).charge t.2 d
  have h (r) : (E.mix r d a).natAbs ≤ 2 ^ s.B (10^270) := by
    refine (Int.natAbs_add_le ..).trans ?_
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q1 := BoundCore.L_pow s true 2 (s.B 1) ({ n := 0, b := 0, t := 0, c := 1 }) ({ n := 0, b := 1, t := 0, c := 1 }) (BoundCore.L_lit_hi s 2 1 rfl) (BoundCore.R_of_eq true _ _ (BoundCore.v_B s 1))
     have q2 := BoundCore.R_trans true (Int.natAbs (fee E (tile E r) d)) (2 ^ s.B 1) (Nat.pow 2 (BoundCore.v s { n := 0, b := 1, t := 0, c := 1 })) (hf (tile E r)) q1
     have q3 := BoundCore.lt_of_dom s ({ n := 0, b := 1, t := 0, c := 1 })
       ({ n := 0, b := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) rfl
     have q4 := BoundCore.R_trans _ _ _ _ q2 (Nat.le_of_lt (BoundCore.two_lt q3))
     let q5 := BoundCore.v s { n := 0, b := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }
     have q6 := BoundCore.v_B s 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
     have q7 := BoundCore.L_pow s true 2 (s.B (10 ^ 260)) ({ n := 0, b := 0, t := 0, c := 1 })
       ({ n := 0, b := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 })
       (BoundCore.L_lit_hi s 2 1 rfl) (BoundCore.R_of_eq true _ _ q6)
     have q8 := BoundCore.R_trans true (Int.natAbs (a * post E r (Starter.hot A))) (2 ^ s.B (10 ^ 260)) (Nat.pow 2 q5) (hm r) q7
     have q9 := BoundCore.lt_of_dom s ({ n := 0, b := 0, t := 0, c := 1 })
       ({ n := 0, b := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) rfl
     have q10 := BoundCore.R_trans _ _ _ _ (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 1)) (Nat.le_of_lt q9)
     have q11 := BoundCore.R_add s true q5 1
       ({ n := 0, b := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) 1 1
       (Nat.le_refl q5) q10
     let q12 := BoundCore.v s { n := 0, b := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 2 }
     have q13 := BoundCore.R_trans true (Int.natAbs (fee E (tile E r) d) + Int.natAbs (a * post E r (Starter.hot A))) (Nat.pow 2 (Nat.add q5 1)) (Nat.pow 2 q12) (BoundCore.L_add _ _ _ q4 q8) (BoundCore.R_two _ _ q12 q11)
     have q14 := BoundCore.lt_of_dom s
       ({ n := 0, b := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 2 })
       ({ n := 0, b := 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) rfl
     have q15 := BoundCore.L_pow s false 2 (s.B (10 ^ 270)) ({ n := 0, b := 0, t := 0, c := 1 })
       ({ n := 0, b := 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 })
       (BoundCore.L_lit_lo s 2 1 rfl) (@BoundCore.R_of_eq _ _ _
       (@BoundCore.v_B s 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
     have q16 := Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt q14)) q15
     exact Nat.le_trans q13 q16)
  have hp := E.post_emits.eval (Easy.const (k := 0) A.hot)
  refine ⟨((E.any_amount (E.fee · d)).add
    ((Digits.const (k := 0) a).mul hp _ hm) _ h).mono ?_, h⟩
  (set_option backward.isDefEq.respectTransparency false in
   have q1 := BoundCore.R_add s true (s.B (10 ^ 270)) 2
     ({ n := 0, b := 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) 1 1
     (@BoundCore.R_of_eq _ _ _ (@BoundCore.v_B s 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
     (@BoundCore.R_trans _ _ _ _ (@BoundCore.R_of_eq _ _ _ (@BoundCore.v_lit s 2)) (@Nat.le_of_lt _ _ (@BoundCore.lt_of_dom s _ _ rfl)))
   have q2 := BoundCore.R_add s true (s.B (10 ^ 260)) 2
     ({ n := 0, b := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) 1 1
     (@BoundCore.R_of_eq _ _ _ (@BoundCore.v_B s 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
     (@BoundCore.R_trans _ _ _ _ (@BoundCore.R_of_eq _ _ _ (@BoundCore.v_lit s 2)) (@Nat.le_of_lt _ _ (@BoundCore.lt_of_dom s _ _ rfl)))
   let q3 := s.B (10 ^ 250)
   have q4 := BoundCore.R_add s true q3 q3
     ({ n := 0, b := 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) 1 1
     (@BoundCore.R_of_eq _ _ _ (@BoundCore.v_B s 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
     (@BoundCore.R_of_eq _ _ _ (@BoundCore.v_B s 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
   have q5 := BoundCore.lt_of_dom s ({ n := 0, b := 0, t := 0, c := 2 })
     ({ n := 0, b := 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) rfl
   have q6 := BoundCore.R_trans _ _ _ _ (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 2)) (Nat.le_of_lt q5)
   have q7 := BoundCore.R_add _ _ _ _
     ({ n := 0, b := 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 2 }) _ _ q4 q6
   have q8 := BoundCore.le_of_zeros s ({ n := 0, b := 0, t := 0, c := 0 })
     ({ n := 0, b := 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 0 })
   have q9 := BoundCore.R_trans _ _ _
     (BoundCore.v s { n := 0, b := 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 0 })
     (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 0)) q8
   have q10 := BoundCore.v_B s 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
   have q11 := BoundCore.R_add s true 0 q3
     ({ n := 0, b := 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 0 }) 0 1 q9
     (BoundCore.R_of_eq true _ _ q10)
   have q12 := BoundCore.R_add _ _ _ _
     ({ n := 0, b := 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) _ _ q11 q6
   have q13 := BoundCore.R_trans true (len (Starter.publicCodec A)) (s.B (10 ^ 210))
     (BoundCore.v s { n := 0, b := 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 })
     (Fast.len_le (@Starter.public_fast s A)) (@BoundCore.R_of_eq _ _ _
     (@BoundCore.v_B s 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
   have q14 := BoundCore.R_mul _ _ _ _ _
     ({ n := 0, b := 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 2 }) q13 q12
   have q15 := BoundCore.R_add s true (len (Starter.publicCodec A) * (0 + q3 + 2)) q3
     ({ n := 0, b := 10000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 2 }) 2 1 q14
     (@BoundCore.R_trans _ q3 _ _ (BoundCore.R_of_eq true _ _ q10) (@Nat.le_of_lt _ _ (@BoundCore.lt_of_dom s _ _ rfl)))
   have q16 := BoundCore.lt_of_dom s ({ n := 0, b := 0, t := 0, c := 3 })
     ({ n := 0, b := 10000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) rfl
   have q17 := BoundCore.R_trans _ _ _ _ (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 3)) (Nat.le_of_lt q16)
   have q18 := BoundCore.R_add _ _ _ _
     ({ n := 0, b := 10000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 3 }) _ _ q15 q17
   have q19 := BoundCore.R_mul _ _ _ _
     ({ n := 0, b := 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 3 })
     ({ n := 0, b := 10000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 4 }) q7 q18
   have q20 := BoundCore.R_mul _ _ _ _ _
     ({ n := 0, b := 20000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 12 })
     (@BoundCore.R_of_eq _ _ _ (@BoundCore.v_B s 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) q19
   let q21 := Emits.evalCost (len (Starter.publicCodec A)) q3 0
   have q22 := BoundCore.le_of_zeros s ({ n := 0, b := 0, t := 0, c := 0 })
     ({ n := 0, b := 30000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 0 })
   have q23 := BoundCore.R_trans _ _ _
     (BoundCore.v s { n := 0, b := 30000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 0 })
     (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 0)) q22
   have q24 := BoundCore.R_add s true 0 q21
     ({ n := 0, b := 30000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 0 }) 0 12 q23 q20
   have q25 := BoundCore.lt_of_dom s
     ({ n := 0, b := 30000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 12 })
     ({ n := 0, b := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) rfl
   have q26 := BoundCore.R_trans _ _
     (BoundCore.v s { n := 0, b := 30000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 12 }) _ q24
     (Nat.le_of_lt q25)
   let q27 := 0 + q21
   let q28 := s.B (10 ^ 260) + 2
   let q29 := 3 * q28
   have q30 := BoundCore.R_add s true q27 q29
     ({ n := 0, b := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) 1 6 q26
     (@BoundCore.R_mul s _ _ _ _ _ (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 3)) q2)
   have q31 := BoundCore.R_mul _ _ _ _
     ({ n := 0, b := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 2 })
     ({ n := 0, b := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 7 }) q2 q30
   have q32 := BoundCore.R_add s true 1 (q28 * (q27 + q29))
     ({ n := 0, b := 200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) 1 14
     (@BoundCore.R_trans _ _ _ _ (@BoundCore.R_of_eq _ _ _ (@BoundCore.v_lit s 1)) (@Nat.le_of_lt _ _ (@BoundCore.lt_of_dom s _ _ rfl))) q31
   have q33 := BoundCore.lt_of_dom s ({ n := 0, b := 0, t := 0, c := 2 })
     ({ n := 0, b := 200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) rfl
   have q34 := BoundCore.R_trans _ _ _ _ (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 2)) (Nat.le_of_lt q33)
   have q35 := BoundCore.R_add _ _ _ _
     ({ n := 0, b := 200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 15 }) _ _ q32 q34
   have q36 := BoundCore.R_mul _ _ _ _
     ({ n := 0, b := 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 2 })
     ({ n := 0, b := 200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 16 }) q1 q35
   have q37 := BoundCore.lt_of_dom s
     ({ n := 0, b := 1000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 32 })
     ({ n := 0, b := 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) rfl
   have q38 := BoundCore.v_B s 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
   have q39 := Nat.le_trans (Nat.le_of_lt q37) (BoundCore.R_of_eq false _ _ q38)
   exact @Nat.le_trans _ (BoundCore.v s { n := 0, b := 1000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 32 }) _ q36 q39)

private theorem tax_emits :
    (tiny E.Small).Emits (w s) E.rowCodec.src (s.B (10^300)) E.tax := by
  let := Fintype.ofFinite E.Small
  refine .dense ?_ ?_ ?_
  · rintro (_ | d)
    · exact (E.any_amount (fun t => if E.Anchor t then 1 else 0)).mono (s.B_pos _)
    · exact (E.mix_fast d (E.C.slope d)).1
  · rintro r (_ | d)
    · change (E.unitCharge r).natAbs ≤ _
      unfold unitCharge
      split
      · exact Nat.one_le_pow _ _ (by decide)
      · exact Nat.zero_le _
    · exact ((E.mix_fast d (E.C.slope d)).2 r).trans (by (set_option backward.isDefEq.respectTransparency false in
                                                          have q1 := BoundCore.lt_of_dom s
                                                            ({ n := 0, b := 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 })
                                                            ({ n := 0, b := 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) rfl
                                                          have q2 := BoundCore.L_pow s false 2 (s.B (10 ^ 300)) ({ n := 0, b := 0, t := 0, c := 1 })
                                                            ({ n := 0, b := 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 })
                                                            (BoundCore.L_lit_lo s 2 1 rfl) (@BoundCore.R_of_eq _ _ _
                                                            (@BoundCore.v_B s 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
                                                          have q3 := Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt q1)) q2
                                                          have q4 := BoundCore.L_pow s true 2 (s.B (10 ^ 270)) ({ n := 0, b := 0, t := 0, c := 1 })
                                                            ({ n := 0, b := 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 })
                                                            (BoundCore.L_lit_hi s 2 1 rfl) (@BoundCore.R_of_eq _ _ _
                                                            (@BoundCore.v_B s 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
                                                          exact @Nat.le_trans _ (Nat.pow 2
                                                            (BoundCore.v s { n := 0, b := 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 })) _ q4 q3))
  · rw [← Nat.card_eq_fintype_card]; (set_option backward.isDefEq.respectTransparency false in
                                      rename_i qi1
                                      have q1 := BoundCore.R_trans true (Nat.card (Small E)) (s.B 2) (BoundCore.v s { n := 0, b := 2, t := 0, c := 1 }) (@small_card _ qi1 s A E) (BoundCore.R_of_eq true _ _ (BoundCore.v_B s 2))
                                      have q2 := BoundCore.lt_of_dom s ({ n := 0, b := 2, t := 0, c := 1 })
                                        ({ n := 0, b := 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) rfl
                                      have q3 := BoundCore.v_B s 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                                      have q4 := Nat.le_trans (Nat.le_of_lt q2) (BoundCore.R_of_eq false _ _ q3)
                                      exact Nat.le_trans q1 q4)

/-! ### Local checks -/

private theorem key_emits :
    A.data.key.Emits (w s) E.rowCodec.src 1 E.perKey := by
  refine .single E.key_easy (E.any_amount E.root) ?_ le_rfl
  intro r
  unfold root
  split <;> decide

private theorem ballot_emits :
    (tiny (Query s)).Emits (w s) E.rowCodec.src (s.B (10^250)) E.ballot := by
  refine .dense ?_ ?_ (by (set_option backward.isDefEq.respectTransparency false in
                           have q1 := BoundCore.R_trans true (Fintype.card (Query s)) (s.B (10 ^ 240))
                             (BoundCore.v s { n := 0, b := 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 })
                             (@query_card s) (@BoundCore.R_of_eq _ _ _
                             (@BoundCore.v_B s 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
                           have q2 := BoundCore.lt_of_dom s
                             ({ n := 0, b := 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 })
                             ({ n := 0, b := 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) rfl
                           have q3 := BoundCore.v_B s 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                           have q4 := Nat.le_trans (Nat.le_of_lt q2) (BoundCore.R_of_eq false _ _ q3)
                           exact Nat.le_trans q1 q4))
  · intro q
    have hw := A.word_easy (E.key_easy (k := 0)) E.packet_easy q.1
    let f (p : E.Tile × Bool) :=
      (if E.position p.1 = some q.1 then vote q.2 (E.tileBit p.1) else 0)
        - if E.Anchor p.1 then vote q.2 p.2 else 0
    refine ((E.tile_easy.prod (easy_bool_iff.mpr hw)).gate_digits ?_ f).mono ?_
    · rw [len_prod, len_bool]; (set_option backward.isDefEq.respectTransparency false in
                                rename_i qqi1
                                have qq1 := BoundCore.R_of_eq true _ _ (BoundCore.v_B s 21000)
                                have qq2 := @Finite.of_fintype (Index s) (Fin.fintype (packetLimit s))
                                have qq5 := fun (qq3 : Index s) => @Knit.finite (terminals qq3) E.C.D ((kit E qq3).toKnit)
                                have qq6 := @Finite.instSigma _ _ qq2 qq5
                                have qq7 := BoundCore.R_trans true (len (tiny (Tile E))) (s.B 21000) (BoundCore.v s { n := 0, b := 21000, t := 0, c := 1 }) (Fast.len_le (@tile_fast _ qqi1 s A E)) qq1
                                have qq8 := BoundCore.lt_of_dom s ({ n := 0, b := 0, t := 0, c := 1 }) ({ n := 0, b := 21000, t := 0, c := 1 }) rfl
                                have qq9 := BoundCore.R_trans _ _ _ _ (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 1)) (Nat.le_of_lt qq8)
                                have qq10 := BoundCore.R_add s true (len (tiny (Tile E))) 1 ({ n := 0, b := 21000, t := 0, c := 1 }) 1 1 qq7 qq9
                                have qq11 := BoundCore.lt_of_dom s ({ n := 0, b := 21000, t := 0, c := 2 }) ({ n := 0, b := 30000, t := 0, c := 1 }) rfl
                                have qq12 := BoundCore.R_of_eq false _ _ (BoundCore.v_B s 30000)
                                have qq13 := BoundCore.R_trans false (max 4 (w s)) (w s) (BoundCore.v s { n := 0, b := 30000, t := 0, c := 1 }) (Nat.le_max_right 4 (w s)) qq12
                                exact @Nat.le_trans _ (BoundCore.v s { n := 0, b := 21000, t := 0, c := 2 }) _ qq10 (Nat.le_trans (Nat.le_of_lt qq11) qq13))
    · rw [Nat.mul_zero]; (set_option backward.isDefEq.respectTransparency false in
                          have qq1 := BoundCore.R_add s true 0 1 ({ n := 0, b := 0, t := 0, c := 0 }) 0 1 (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 0)) (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 1))
                          have qq2 := BoundCore.lt_of_dom s ({ n := 0, b := 0, t := 0, c := 1 })
                            ({ n := 0, b := 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) rfl
                          have qq3 := BoundCore.v_B s 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                          have qq4 := Nat.le_trans (Nat.le_of_lt qq2) (BoundCore.R_of_eq false _ _ qq3)
                          exact @Nat.le_trans _ (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) _ qq1 qq4)
  · intro r q
    refine le_trans ?_ (Nat.one_le_pow _ _ (by decide))
    unfold ballot vote
    split_ifs <;> decide

private theorem token_emits :
    ((tiny (Index s)).prod (tiny (Query s))).Emits
      (w s) E.rowCodec.src (s.B (10^250)) E.token := by
  apply (E.ballot_emits.tag ((E.any_tile E.address).mono (s.B_pos _))).congr
  intro r q
  unfold token
  split <;> simp_all

private theorem check_emits :
    E.localCodec.Emits (w s) E.rowCodec.src (s.B (10^260)) E.check := by
  refine ((emits_socketCharge (sock := E.socket ∘ E.tile)
    (fun p => E.any_tile (E.socket · p)) le_rfl).sumElim E.token_emits).mono ?_
  (set_option backward.isDefEq.respectTransparency false in
   have q1 := BoundCore.R_add s true 1 1 ({ n := 0, b := 0, t := 0, c := 1 }) 1 1 (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 1)) (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 1))
   have q2 := BoundCore.R_mul _ _ _ _ _ ({ n := 0, b := 0, t := 0, c := 2 }) (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 4)) q1
   have q3 := BoundCore.lt_of_dom s ({ n := 0, b := 0, t := 0, c := 8 })
     ({ n := 0, b := 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) rfl
   have q4 := BoundCore.R_trans _ _ (BoundCore.v s { n := 0, b := 0, t := 0, c := 8 }) _ q2 (Nat.le_of_lt q3)
   have q5 := BoundCore.R_add s true (4 * (1 + 1)) (s.B (10 ^ 250))
     ({ n := 0, b := 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) 1 1 q4
     (@BoundCore.R_of_eq _ _ _ (@BoundCore.v_B s 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
   have q6 := BoundCore.lt_of_dom s
     ({ n := 0, b := 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 2 })
     ({ n := 0, b := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) rfl
   have q7 := BoundCore.v_B s 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
   have q8 := Nat.le_trans (Nat.le_of_lt q6) (BoundCore.R_of_eq false _ _ q7)
   exact @Nat.le_trans _ (BoundCore.v s { n := 0, b := 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 2 }) _ q5 q8)

private theorem worker_emits :
    ((workerCodec A).prod E.localCodec).Emits (w s) E.rowCodec.src (s.B (10^260)) E.perWorker := by
  apply (E.check_emits.tag (u := E.tag)
    ((E.key_easy.prod (E.any_tile Sigma.fst)).mono (s.B_pos _))).congr
  intro r u
  unfold perWorker
  split <;> simp_all

private theorem charge_emits :
    E.coordCodec.Emits (w s) E.rowCodec.src (budget s) E.output.charge :=
  (E.post_emits.sumElim (E.tax_emits.sumElim (E.key_emits.sumElim E.worker_emits))).mono
    (by (set_option backward.isDefEq.respectTransparency false in
         have q1 := BoundCore.R_add s true 1 (s.B (10 ^ 260))
           ({ n := 0, b := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) 1 1
           (@BoundCore.R_trans _ _ _ _ (@BoundCore.R_of_eq _ _ _ (@BoundCore.v_lit s 1)) (@Nat.le_of_lt _ _ (@BoundCore.lt_of_dom s _ _ rfl))) (@BoundCore.R_of_eq _ _ _
           (@BoundCore.v_B s 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
         have q2 := BoundCore.lt_of_dom s
           ({ n := 0, b := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 2 })
           ({ n := 0, b := 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) rfl
         have q3 := BoundCore.R_trans _ _
           (BoundCore.v s { n := 0, b := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 2 }) _ q1
           (Nat.le_of_lt q2)
         let q4 := 1 + s.B (10 ^ 260)
         have q5 := BoundCore.R_add s true (s.B (10 ^ 300)) q4
           ({ n := 0, b := 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) 1 1
           (@BoundCore.R_of_eq _ _ _ (@BoundCore.v_B s 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) q3
         have q6 := BoundCore.R_add s true (s.B (10 ^ 250)) (s.B (10 ^ 300) + q4)
           ({ n := 0, b := 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) 1 2
           (@BoundCore.R_trans _ _ _ _ (@BoundCore.R_of_eq _ _ _
           (@BoundCore.v_B s 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
           (@Nat.le_of_lt _ _ (@BoundCore.lt_of_dom s _ _ rfl))) q5
         have q7 := BoundCore.lt_of_dom s
           ({ n := 0, b := 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 3 })
           ({ n := 0, b := 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) rfl
         have q8 := BoundCore.v_B s 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
         have q9 := Nat.le_trans (Nat.le_of_lt q7) (BoundCore.R_of_eq false _ _ q8)
         exact @Nat.le_trans _ (BoundCore.v s { n := 0, b := 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 3 }) _ q6 q9))

/-! ### Exterior charges -/

private theorem once_emits {X : Type} [Finite X] {c : Codec X} (f : X → ℤ)
    (hf : ∀ x, (f x).natAbs ≤ 2 ^ s.B (10^200))
    (hc : Nat.card X ≤ s.B 2) :
    c.Emits (w s) (Soup.inputCodec s).src (s.B (10^220)) (fun p => once s f p.1) := by
  let := Fintype.ofFinite X
  have h : c.Emits (w s) (Soup.inputCodec s).src (s.B (10^200)) (fun _ => f) :=
    .dense (fun _ => .const _) (fun _ => hf) (by rw [← Nat.card_eq_fintype_card]; (set_option backward.isDefEq.respectTransparency false in
                                                                                   have q1 := BoundCore.R_trans true (Nat.card X) (s.B 2) (BoundCore.v s { n := 0, b := 2, t := 0, c := 1 }) hc (BoundCore.R_of_eq true _ _ (BoundCore.v_B s 2))
                                                                                   have q2 := BoundCore.lt_of_dom s ({ n := 0, b := 2, t := 0, c := 1 })
                                                                                     ({ n := 0, b := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) rfl
                                                                                   have q3 := BoundCore.v_B s 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                                                                                   have q4 := Nat.le_trans (Nat.le_of_lt q2) (BoundCore.R_of_eq false _ _ q3)
                                                                                   exact Nat.le_trans q1 q4))
  refine (Emits.ite ((Easy.id (k := 0) _).fst.eq_const _) h (Emits.zero (k := 0))).mono ?_
  rw [len_word, Nat.card_fin]; (set_option backward.isDefEq.respectTransparency false in
                                have q1 := BoundCore.R_of_eq true _ _ (BoundCore.v_B s 1000000)
                                have q2 := BoundCore.R_add s true 0 2 ({ n := 0, b := 0, t := 0, c := 0 }) 0 2 (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 0)) (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 2))
                                have q3 := BoundCore.R_mul _ _ _ _ _ ({ n := 0, b := 0, t := 0, c := 2 }) q1 q2
                                have q4 := BoundCore.lt_of_dom s ({ n := 0, b := 1000000, t := 0, c := 2 })
                                  ({ n := 0, b := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) rfl
                                have q5 := BoundCore.R_trans _ _ (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 2 }) _ q3 (Nat.le_of_lt q4)
                                have q6 := BoundCore.R_add s true (Scale.L s * (0 + 2)) (s.B (10 ^ 200))
                                  ({ n := 0, b := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) 1 1 q5
                                  (@BoundCore.R_of_eq _ _ _ (@BoundCore.v_B s 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
                                have q7 := BoundCore.le_of_zeros s ({ n := 0, b := 0, t := 0, c := 0 })
                                  ({ n := 0, b := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 0 })
                                have q8 := BoundCore.R_trans _ _ _
                                  (BoundCore.v s { n := 0, b := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 0 })
                                  (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 0)) q7
                                have q9 := BoundCore.R_add _ _ _ _
                                  ({ n := 0, b := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 2 }) _ _ q6 q8
                                have q10 := BoundCore.lt_of_dom s ({ n := 0, b := 0, t := 0, c := 1 })
                                  ({ n := 0, b := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) rfl
                                have q11 := BoundCore.R_trans _ _ _ _ (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 1)) (Nat.le_of_lt q10)
                                have q12 := BoundCore.lt_of_dom s
                                  ({ n := 0, b := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 3 })
                                  ({ n := 0, b := 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) rfl
                                have q13 := BoundCore.v_B s 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                                have q14 := Nat.le_trans (Nat.le_of_lt q12) (BoundCore.R_of_eq false _ _ q13)
                                exact @Nat.le_trans _ (BoundCore.v s { n := 0, b := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 3 }) _
                                  (BoundCore.R_add _ _ _ _ _ _ _ q9 q11) q14)

private theorem ext_emits :
    E.coordCodec.Emits (w s) (Soup.inputCodec s).src (budget s)
      (fun p => E.output.extCharge p.1 p.2) := by
  have hp (x) : (A.offsets x).natAbs ≤ 2 ^ s.B (10^200) := by
    rcases x with (_ | (_ | _))
    · rw [Starter.offsets, extra, Int.natAbs_neg, Int.natAbs_natCast]
      (set_option backward.isDefEq.respectTransparency false in
       have q1 := BoundCore.L_B s 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000
       let q2 := s.B (peak + 10 ^ 20)
       have q3 := BoundCore.R_of_eq true q2 (Nat.pow 2
         (BoundCore.v s { n := 0, b := 0, t := 1, c := 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000 })) q1
       have q4 := BoundCore.lt_of_dom s
         ({ n := 0, b := 0, t := 1, c := 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000 })
         ({ n := 0, b := 1000000, t := 0, c := 1 }) rfl
       have q5 := BoundCore.R_trans _ _ _ _ q3 (Nat.le_of_lt (BoundCore.two_lt q4))
       have q6 := BoundCore.L_mul s true (Scale.N s) q2 ({ n := 0, b := 1000000, t := 0, c := 1 }) 1 1 (BoundCore.R_of_eq true _ _ (BoundCore.L_N s)) q5
       have q7 := BoundCore.R_trans true A.cap (Scale.N s * q2) (Nat.pow 2 (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 2 })) (Soup.SmallA.cap (@Starter.small s A)) q6
       have q8 := BoundCore.lt_of_dom s ({ n := 0, b := 1000000, t := 0, c := 2 })
         ({ n := 0, b := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) rfl
       have q9 := BoundCore.L_pow s false 2 (s.B (10 ^ 200)) ({ n := 0, b := 0, t := 0, c := 1 })
         ({ n := 0, b := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 })
         (BoundCore.L_lit_lo s 2 1 rfl) (@BoundCore.R_of_eq _ _ _
         (@BoundCore.v_B s 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
       have q10 := Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt q8)) q9
       exact Nat.le_trans q7 q10)
    · rw [Starter.offsets, extra, Int.natAbs_neg, Int.natAbs_natCast]
      (set_option backward.isDefEq.respectTransparency false in
       have q1 := BoundCore.L_pow _ _ _ _ _ _ (BoundCore.R_of_eq true _ _ (BoundCore.L_N s)) (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 2))
       have q2 := BoundCore.lt_of_dom s ({ n := 0, b := 1000000, t := 0, c := 2 })
         ({ n := 0, b := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) rfl
       have q3 := BoundCore.L_pow s false 2 (s.B (10 ^ 200)) ({ n := 0, b := 0, t := 0, c := 1 })
         ({ n := 0, b := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 })
         (BoundCore.L_lit_lo s 2 1 rfl) (@BoundCore.R_of_eq _ _ _
         (@BoundCore.v_B s 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
       have q4 := Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt q2)) q3
       exact @Nat.le_trans _ (Nat.pow 2 (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 2 })) _ q1 q4)
    · exact Nat.zero_le _
  have hd (d) : (E.offset d).natAbs ≤ 2 ^ s.B (10^200) := by
    rw [offset, Int.natAbs_neg]
    cases d with
    | none =>
      rw [Option.elim_none, Int.natAbs_natCast]; (set_option backward.isDefEq.respectTransparency false in
                                                  have q1 := BoundCore.lt_of_dom s ({ n := 0, b := 0, t := 0, c := 2 }) ({ n := 0, b := 1000000, t := 0, c := 1 }) rfl
                                                  have q2 := BoundCore.R_trans true 3 (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 })) (Nat.pow 2 (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }))
                                                    (BoundCore.L_lit_hi s 3 2 rfl) (Nat.le_of_lt (BoundCore.two_lt q1))
                                                  have q3 := BoundCore.L_B s 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                                                  let q4 := s.B (peak - gap)
                                                  have q5 := BoundCore.lt_of_dom s
                                                    ({ n := 0, b := 0, t := 1, c := 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 })
                                                    ({ n := 0, b := 1000000, t := 0, c := 1 }) rfl
                                                  have q6 := BoundCore.R_trans _ _ _ _ (BoundCore.R_of_eq true q4 _ q3) (Nat.le_of_lt (BoundCore.two_lt q5))
                                                  have q7 := BoundCore.L_mul s true (Scale.N s) q4 ({ n := 0, b := 1000000, t := 0, c := 1 }) 1 1 (BoundCore.R_of_eq true _ _ (BoundCore.L_N s)) q6
                                                  have q8 := BoundCore.L_mul s true 3 (Scale.N s * q4) ({ n := 0, b := 1000000, t := 0, c := 1 }) 1 2 q2 q7
                                                  have q9 := BoundCore.lt_of_dom s ({ n := 0, b := 1000000, t := 0, c := 3 })
                                                    ({ n := 0, b := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) rfl
                                                  have q10 := BoundCore.L_pow s false 2 (s.B (10 ^ 200)) ({ n := 0, b := 0, t := 0, c := 1 })
                                                    ({ n := 0, b := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 })
                                                    (BoundCore.L_lit_lo s 2 1 rfl) (@BoundCore.R_of_eq _ _ _
                                                    (@BoundCore.v_B s 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
                                                  have q11 := Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt q9)) q10
                                                  exact @Nat.le_trans (quota s) (Nat.pow 2 (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 3 })) _ q8 q11)
    | some d =>
      have h : (E.gate.limit d).natAbs ≤ s.D := by
        rw [← Int.ofNat_le, Int.natCast_natAbs]; exact E.C.limit d
      exact h.trans (by (set_option backward.isDefEq.respectTransparency false in
                         have q1 := BoundCore.L_pow _ _ _ _ _ _ (BoundCore.R_of_eq true _ _ (BoundCore.L_N s)) (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 2))
                         have q2 := BoundCore.lt_of_dom s ({ n := 0, b := 1000000, t := 0, c := 2 })
                           ({ n := 0, b := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) rfl
                         have q3 := BoundCore.L_pow s false 2 (s.B (10 ^ 200)) ({ n := 0, b := 0, t := 0, c := 1 })
                           ({ n := 0, b := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 })
                           (BoundCore.L_lit_lo s 2 1 rfl) (@BoundCore.R_of_eq _ _ _
                           (@BoundCore.v_B s 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
                         have q4 := Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt q2)) q3
                         exact @Nat.le_trans _ (Nat.pow 2 (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 2 })) _ q1 q4))
  have hc : Nat.card Extra ≤ s.B 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_bool]
    (set_option backward.isDefEq.respectTransparency false in
     have q1 := BoundCore.R_add s true 2 1 ({ n := 0, b := 0, t := 0, c := 2 }) 2 1 (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 2)) (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 1))
     have q2 := BoundCore.lt_of_dom s ({ n := 0, b := 0, t := 0, c := 3 }) ({ n := 0, b := 2, t := 0, c := 1 }) rfl
     have q3 := Nat.le_trans (Nat.le_of_lt q2) (BoundCore.R_of_eq false _ _ (BoundCore.v_B s 2))
     exact @Nat.le_trans _ (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) _ q1 q3)
  exact (((A.data.ext_emits.widen widen).sumElim (once_emits _ hp hc)).sumElim
    ((once_emits _ hd E.small_card).sumElim (Emits.zero (k := 0)))).mono
    (by (set_option backward.isDefEq.respectTransparency false in
         have q1 := BoundCore.R_add s true (fuel s) (s.B (10 ^ 220))
           ({ n := 0, b := 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) 1 1
           (@BoundCore.R_trans _ _ _ _ (@BoundCore.R_of_eq _ _ _
           (@BoundCore.v_B s 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
           (@Nat.le_of_lt _ _ (@BoundCore.lt_of_dom s _ _ rfl))) (@BoundCore.R_of_eq _ _ _
           (@BoundCore.v_B s 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
         have q2 := BoundCore.v_B s 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
         have q3 := BoundCore.le_of_zeros s ({ n := 0, b := 0, t := 0, c := 0 })
           ({ n := 0, b := 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 0 })
         have q4 := BoundCore.R_trans _ _ _
           (BoundCore.v s { n := 0, b := 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 0 })
           (BoundCore.R_of_eq true _ _ (BoundCore.v_lit s 0)) q3
         have q5 := BoundCore.R_add s true (s.B (10 ^ 220)) 0
           ({ n := 0, b := 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) 1 0
           (BoundCore.R_of_eq true _ _ q2) q4
         have q6 := BoundCore.R_add _ _ _ _
           ({ n := 0, b := 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 2 }) _ _ q1 q5
         have q7 := BoundCore.lt_of_dom s
           ({ n := 0, b := 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 3 })
           ({ n := 0, b := 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) rfl
         have q8 := BoundCore.v_B s 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
         have q9 := Nat.le_trans (Nat.le_of_lt q7) (BoundCore.R_of_eq false _ _ q8)
         exact @Nat.le_trans _ (BoundCore.v s { n := 0, b := 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 3 }) _ q6 q9))

theorem fast : E.output.FastB := by
  obtain ⟨he, hs⟩ := E.mix_fast E.gate.τ (a := 1) (by decide)
  exact ⟨{
    row := E.rowCodec
    key := A.data.key
    coord := E.coordCodec
    row_fast := E.row_fast
    key_fast := (A.data.key_fast.widen widen).mono (by (set_option backward.isDefEq.respectTransparency false in
                                                        have q1 := BoundCore.v_B s 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                                                        have q2 := BoundCore.lt_of_dom s
                                                          ({ n := 0, b := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 })
                                                          ({ n := 0, b := 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) rfl
                                                        have q3 := BoundCore.v_B s 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                                                        have q4 := Nat.le_trans (Nat.le_of_lt q2) (BoundCore.R_of_eq false _ _ q3)
                                                        exact Nat.le_trans (BoundCore.R_of_eq true _ _ q1) q4))
    coord_fast := E.coord_fast
    key_easy := E.key_easy
    threshold_easy := E.threshold_easy
    weight_easy := (E.any_amount E.score).mono (s.B_pos _)
    exp_small r := (hs r).trans (by (set_option backward.isDefEq.respectTransparency false in
                                     have q1 := BoundCore.lt_of_dom s
                                       ({ n := 0, b := 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 })
                                       ({ n := 0, b := 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) rfl
                                     have q2 := BoundCore.L_pow s false 2 (s.B (10 ^ 600)) ({ n := 0, b := 0, t := 0, c := 1 })
                                       ({ n := 0, b := 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 })
                                       (BoundCore.L_lit_lo s 2 1 rfl) (@BoundCore.R_of_eq _ _ _
                                       (@BoundCore.v_B s 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
                                     have q3 := Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt q1)) q2
                                     have q4 := BoundCore.L_pow s true 2 (s.B (10 ^ 270)) ({ n := 0, b := 0, t := 0, c := 1 })
                                       ({ n := 0, b := 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 })
                                       (BoundCore.L_lit_hi s 2 1 rfl) (@BoundCore.R_of_eq _ _ _
                                       (@BoundCore.v_B s 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
                                     exact @Nat.le_trans _ (Nat.pow 2
                                       (BoundCore.v s { n := 0, b := 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 })) _ q4 q3))
    exp_easy := he.mono (by (set_option backward.isDefEq.respectTransparency false in
                             have q1 := BoundCore.v_B s 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                             have q2 := BoundCore.lt_of_dom s
                               ({ n := 0, b := 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 })
                               ({ n := 0, b := 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, t := 0, c := 1 }) rfl
                             have q3 := BoundCore.v_B s 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                             have q4 := Nat.le_trans (Nat.le_of_lt q2) (BoundCore.R_of_eq false _ _ q3)
                             exact Nat.le_trans (BoundCore.R_of_eq true _ _ q1) q4))
    charge_emits := E.charge_emits
    ext_emits := E.ext_emits
  }⟩

end Stage

/-- Second cut completed. -/
theorem stepFlavor : CompressionImpliesPhaseB := by
  intro h
  obtain ⟨T, hT⟩ := Stage.obtain_stage h
  refine ⟨T, ?_⟩
  rintro s hs A small ⟨f⟩
  obtain ⟨E⟩ := hT s hs ⟨A, small, f⟩
  refine ⟨E.output, E.small, E.fast, fun x => ?_⟩
  rw [E.value_eq]
  exact E.value_near x

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut

theorem assemblyStep :
    CompressionImpliesPhaseB := stepFlavor

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
