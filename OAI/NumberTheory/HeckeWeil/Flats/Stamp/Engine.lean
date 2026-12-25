-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.HeckeWeil.Flats.Stamp.Train

/-!
# Packaging a run for the compiler
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Stamp

open scoped Classical

section

variable {M : Market} {D : Type} {r : Request M.S D}

namespace Block

/-- Header encoding. -/
def encode (B : Block M r) : B.J ↪ Bits B.len :=
  (Function.Embedding.nonempty_of_card_le (by
    rw [bits_card]; exact Nat.le_pow_clog (by decide) _)).some

variable {B : Block M r} {N L H : ℕ}

lemma Good.nonempty [Fintype D] (g : B.Good N L H) : Nonempty B.J := by
  by_contra! h
  have := g.total (fun _ _ _ => false)
  simp [ask] at this

variable (B) (h : Nonempty B.J)

/-- Interpret header (arbitrary on invalid). -/
def dec (h : Nonempty B.J) (b : Bits B.len) : B.J := letI := h; Function.invFun B.encode b

lemma dec_enc (j) : B.dec h (B.encode j) = j :=
  letI := h; Function.leftInverse_invFun B.encode.injective j

/-- Read leaf, zeroing its contribution if invalid. -/
def read (h : Nonempty B.J) (b : Bits B.len) : Leaf M r :=
  let l := B.leaf (B.dec h b)
  {l with toTerm := l.mul (if b ∈ Set.range B.encode then 1 else 0)}

lemma read_sum (x) (f : ℕ → ℕ → ℚ) :
    (∑ b, (B.read h b).ticket x * f (B.read h b).lo (B.read h b).hi) =
      ∑ j, (B.leaf j).ticket x * f (B.leaf j).lo (B.leaf j).hi := by
  symm
  refine Fintype.sum_of_injective B.encode B.encode.injective _ _ ?_ ?_
  · intro b hb; simp [Leaf.ticket, read, Term.core_mul, hb]
  · simp [Leaf.ticket, read, Term.core_mul, dec_enc]

end Block

end

/-- Parameters fixed before actual request and width bounds. -/
structure Job where
  M : Market
  D : Type
  [finite : Fintype D]
  N : ℕ
  pos : 0 < N
  L : ℕ
  H : ℕ
  s : ℕ

attribute [instance] Job.finite

/-- Shipping instance including a working train. -/
structure Engine extends Job where
  r : Request M.S D
  w : ℕ
  b : ℕ
  wide : N * r.mass ≤ w
  big : s * r.mass ≤ b
  T : Train M r
  runs : T.Runs N L H s

namespace Engine

variable (E : Engine)

/-- Aggregated key. -/
abbrev Code := Key E.M.A E.w E.b

/-- Demand pins. -/
abbrev Input := Pins E.r.width

/-- Padded bits for every supply edge. -/
abbrev BusMap := E.M.A → Bits E.w

/-- Block header length. -/
def len (i : E.T.I) := (E.T.block i).len

/-- Whole header (blockwise). -/
abbrev Tag := ∀ i, Bits (E.len i)

/-- Read leaf. -/
def leaf (i) (t : Bits (E.len i)) :=
  (E.T.block i).read (E.runs.good i).nonempty t

/-- Its index (possibly invalid header). -/
def label (i) (t : Bits (E.len i)) :=
  (E.T.block i).dec (E.runs.good i).nonempty t

lemma mass : E.r.mass ≤ E.w :=
  (Nat.le_mul_of_pos_left _ E.pos).trans E.wide

lemma size : Nat.card E.T.I ≤ E.w := by
  rw [Nat.card_eq_fintype_card]; exact E.runs.length.trans E.mass

lemma short (i) : E.len i ≤ E.s := by
  unfold len Block.len
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := E.T.block i
   let q3 := Fintype.card q2.J
   let q4 := Nat.clog 2 q3
   have q5 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
   let q6 := Oom.L (Nat.card q2.J)
   have q7 := Oom.fuse_right _ _ _ _ _ _ q5 q6 (Int.ofNat 1) (Int.negSucc 0) rfl
   let q8 := Oom.L q3
   have q9 := Oom.fuse_left _ _ _ _ _ _ q7 q8 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q10 := Oom.L q4
   have q11 := Oom.fuse_cancel _ _ _ _ _ _ q9 q10 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q12 := Oom.fuse_both _ _ _ _ _ _ q11 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q13 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
   have q14 := Oom.fuse_cancel _ _ _ _ _ _ q13 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q15 := Oom.fuse_cancel _ _ _ _ _ _ q14 q8 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q16 := Oom.fuse_both _ _ _ _ _ _ q15 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q17 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@Oom.fcard q2.J q2.finite))
   have q18 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q8 (Oom.dot (Int.ofNat 1) q6 Oom.dotZ))) q17
   have q19 := Oom.fuse_pos _ _ _ _ _ _ q16 rfl rfl rfl true _ Oom.miss_zero q18
   have q20 := Oom.fuse_neg _ _ _ _ _ _ q12 rfl rfl rfl false false q19
   have q21 := Oom.fuse_left _ _ _ _ _ _ q13 q6 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q22 := Oom.L E.s
   have q23 := Oom.fuse_right _ _ _ _ _ _ q21 q22 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q24 := Oom.fuse_cancel _ _ _ _ _ _ q23 q10 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q25 := Oom.fuse_both _ _ _ _ _ _ q24 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q28 := fun (q26 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q22 (Oom.dot (Int.negSucc 0) q8 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Block.Fits.card (Train.Runs.fits (runs E) i)) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q8 q22 _ _ rfl) q26)
   have q29 := Oom.fuse_right _ _ _ _ _ _ q5 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q30 := Oom.fuse_left _ _ _ _ _ _ q29 q8 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q31 := Oom.fuse_cancel _ _ _ _ _ _ q30 q22 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q32 := Oom.fuse_both _ _ _ _ _ _ q31 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q34 := Oom.eq_le _ _ (Oom.eq_bwd _ _ (@Oom.fcard q2.J q2.finite))
   have q36 := fun (q33 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q8 (Oom.dot (Int.negSucc 0) q6 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ q34 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q6 q8 _ _ rfl) q33)
   have q37 := Oom.fuse_cancel _ _ _ _ _ _ q13 q6 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q38 := Oom.fuse_cancel _ _ _ _ _ _ q37 q8 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q39 := Oom.fuse_both _ _ _ _ _ _ q38 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q40 := Oom.fuse_pos _ _ _ _ _ _ q39 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q36)
   have q41 := Oom.fuse_neg _ _ _ _ _ _ q32 rfl rfl rfl false false q40
   have q42 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q28 q41)
   have q43 := Oom.fuse_cancel _ _ _ _ _ _ q37 q22 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q44 := Oom.fuse_both _ _ _ _ _ _ q43 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q45 := Oom.fuse_pos _ _ _ _ _ _ q44 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q42
   have q51 := fun (q1 : Nat.lt E.s q4) => have q48 := (fun (q46 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q10 (Oom.dot (Int.negSucc 0) q22 Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q1)
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q22 q10 _ _ rfl) q46) :); have q49 := (Oom.fuse_pos _ _ _ _ _ _ q25 rfl rfl rfl false _ q45 (Oom.FM.Forward.toHolds _ _ q48) :);
     (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q10 (Oom.dot (Int.ofNat 1) q8 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.C.self q3)) q20 q49 :)
   exact Nat.le_of_not_gt q51)

/-- Block metadata without header stock. -/
def info (i) (t : Bits (E.len i)) : Key E.M.A E.s E.s where
  width a := ⟨(E.leaf i t).width a, Nat.lt_succ_of_le ((le_qty _ _).trans
    ((E.runs.fits i).width (E.label i t)))⟩
  exponent := ⟨(E.leaf i t).exponent, (E.runs.fits i).exponent (E.label i t)⟩
  lo := ⟨(E.leaf i t).lo, Nat.lt_succ_of_le ((E.runs.fits i).lo (E.label i t))⟩
  hi := ⟨(E.leaf i t).hi, Nat.lt_succ_of_le ((E.runs.fits i).hi (E.label i t))⟩

/-- Total header length. -/
def headLen := ∑ i, E.len i

/-- Header supply. -/
def head := E.M.publicLen E.headLen

/-- Remaining widths. -/
def payload (t : E.Tag) (a : E.M.A) : ℕ :=
  ∑ i, ((E.info i (t i)).width a).val

lemma packed (t : E.Tag) : E.head + E.payload t =
    ∑ i, (E.T.block i).packed (E.label i (t i)) := by
  simp only [head, headLen, Market.public_sum, Block.packed, Finset.sum_add_distrib]
  rw [add_comm]
  ext; simp only [Pi.add_apply, payload, Finset.sum_apply]; rfl

lemma packed_qty (t) : qty (E.head + E.payload t) ≤ E.N * E.r.mass := by
  rw [E.packed, qty_sum]
  exact (Finset.sum_le_sum fun i _ => (E.runs.good i).width _).trans
    (by rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left _ E.T.mass)

lemma packed_le (t a) : E.head a + E.payload t a ≤ E.w :=
  (le_qty (E.head + E.payload t) a).trans ((E.packed_qty t).trans E.wide)

lemma head_le (a) : E.head a ≤ E.w :=
  (Nat.le_add_right ..).trans (E.packed_le (fun _ _ => false) a)

lemma sum_le {f : E.T.I → ℕ} (h : ∀ i, f i ≤ E.s) : ∑ i, f i ≤ E.b :=
  (Finset.sum_le_sum fun i _ => h i).trans (by
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [mul_comm]
    exact (Nat.mul_le_mul_left _ E.runs.length).trans E.big)

/-- Metadata of a tag. -/
def code (t : E.Tag) : E.Code where
  width a := ⟨E.head a + E.payload t a, Nat.lt_succ_of_le (E.packed_le t a)⟩
  exponent := ⟨∑ i, (E.info i (t i)).exponent.val,
    (Cost.sum_abs ..).trans (E.sum_le (fun _ => Signed.bound _))⟩
  lo := ⟨∑ i, (E.info i (t i)).lo.val, Nat.lt_succ_of_le
    (E.sum_le (fun _ => Fin.is_le _))⟩
  hi := ⟨∑ i, (E.info i (t i)).hi.val, Nat.lt_succ_of_le
    (E.sum_le (fun _ => Fin.is_le _))⟩

/-- Validity: metadata meets budgets and has room for header. -/
def valid (k : E.Code) : Prop :=
  (∀ a, E.head a ≤ (k.width a).val) ∧
  ∑ a, (k.width a).val ≤ E.N * E.r.mass ∧
  marked E.M k ≤ E.r.mark ∧
  charges E.M k ≤ E.T.reserve + E.N * (k.lo.val + (k.hi.val : ℝ))

lemma valid_code (t : E.Tag) : E.valid (E.code t) := by
  refine ⟨fun _ => Nat.le_add_right .., E.packed_qty t, ?_, ?_⟩
  · change E.M.markHom (E.head + E.payload t) ≤ _
    rw [E.packed, map_sum]
    exact (Finset.sum_le_sum fun i _ => (E.runs.good i).mark _).trans E.T.mark
  · change E.M.charge (E.head + E.payload t) ≤ _
    rw [E.packed, map_sum]
    simp only [Train.reserve, code, Nat.cast_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (E.runs.good i).charge _

end Engine

end OAI.NumberTheory.HeckeWeil.Flats.Stamp
