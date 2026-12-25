-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Auction
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Survey

set_option autoImplicit false
@[expose] public section
noncomputable section

open Finset

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

open scoped Circuit Classical

namespace Turn

variable {c : Scale} {f : Format c} (t : Turn f)

/-- Stamp capacity and digit count. -/
def cap (c : Scale) := c.p ^ ⌜2040⌝

/-- Precision for cut, budgeting for incoming exponent. -/
def goal (c : Scale) (limit : ℕ) := aim c + (aim c + limit)

/-- Ticket type for a box. -/
abbrev Ticket := Key t.g (cap c)

/-- Digit plane index. -/
abbrev Digit (c : Scale) := Fin (cap c)

/-- Ticket vector. -/
abbrev Tickets := t.Box → t.Ticket

/-- Digit plane per cell. -/
abbrev Digits := t.Cell → Digit c

/-- Assumptions sufficient for one layer: honest stamp with cut parameters, sound geometry
with potential limit `limit` before and `next` after, accepting counter budget `budget`
per counter type. -/
structure Protocol where
  before : Weight
  after : Weight
  limit : ℕ
  next : ℕ
  budget : ℕ
  N : ℕ
  L : ℕ
  H : ℕ
  tax : ℕ
  seller : Seller t.g t.k f.D f.J (cap c)
  honest : Honest N L H tax seller
  modest : N ≤ t.τ
  small : tax ≤ c.p
  bar : limit ≤ c.E * c.p
  cheap : budget ≤ c.E * c.p
  low : goal c limit + risk N limit ≤ L * (budget + 1)
  high : goal c limit + L * risk N limit ≤ H * (budget + 1)
  valid (r : Fabric f.D f.B t.Z) :
    r.Good → (t.stencil.pattern r).Valid r.graph
  bound (r : Fabric f.D f.B t.Z) (fees : t.Box → Fee t.g)
    (r' : Fabric t.D t.Cells t.Y) : r.Good → r.Mixed → r.potential before ≤ limit →
    let p := t.stencil.pattern r
    (∀ b, Fair N tax (p.layout b.1) (p.ask r b) (fees b)) →
    (∑ b, (fees b).counter) ≤ 2 * budget →
    p.Outcome r fees r' → r'.potential after ≤ next


variable {t : Turn f}

/-- Valid input point. -/
structure Point (P : t.Protocol) (s : Stock f) where
  a : Header f
  b : f.File
  ok : s.Valid P.before P.limit a b

namespace Point

variable {t : Turn f} {P : t.Protocol} {s : Stock f} (x : Point P s)

/-- Input fabric. -/
def r := (s.row x.a x.b).web

/-- Intended survey lap statistics. -/
def tell (z : f.B × t.Y) := t.record fun i k => x.r.w (z.1, (t.mix i).get (z.2, k))

/-- Canonical survey report. -/
def summary := fill c x.tell

/-- Chosen mixer. -/
def i := t.vote x.summary

/-- Packed row. -/
def row : t.Packed := (s.row x.a x.b).pack (t.mix x.i).get

/-- Intended pattern from survey. -/
def net := t.pattern x.a x.summary

set_option maxHeartbeats 4000000 in
/-- Survey sums fit. -/
lemma summary_eq (b d) :
    (x.summary b d).val = ∑ y, x.tell (b, y) d := by
  apply fill_eq
  have h z d : x.r.w z d ≤ f.loadCap :=
    (x.r.load_one z d).trans (x.ok.load z)
  have g (j : t.Index) (y : t.Y) :=
    score_bound (fun k => x.r.w (b, (t.mix j).get (y, k))) f.loadCap (fun _ => x.ok.load _)
  cases d <;> simp only [tell, record] <;> (first
                                            | (set_option backward.isDefEq.respectTransparency false in
                                               rename_i qi1
                                               have q2 := @Nat.instNeZeroSucc 1
                                               have q3 := @record._proof_2 c f t
                                               let q4 := ∑ y, ∑ x_1, (r x).w (b, DFunLike.coe (mix t 0).get (y, x_1)) qi1
                                               have q5 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                               let q6 := Oom.V c.M
                                               have q7 := Oom.fuse_right _ _ _ _ _ _ q5 q6 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               let q8 := Oom.V c.dp
                                               have q9 := Oom.fuse_right _ _ _ _ _ _ q7 q8 (Int.ofNat 2) (Int.negSucc 1) rfl
                                               let q10 := Oom.V c.dJ
                                               have q11 := Oom.fuse_right _ _ _ _ _ _ q9 q10 (Int.ofNat 10) (Int.negSucc 9) rfl
                                               let q12 := peak fun y => ∑ x_1, (r x).w (b, DFunLike.coe (mix t 0).get (y, x_1)) qi1
                                               let q13 := Oom.L (Nat.card (Vec t.h × Vec (lo c)) * q12)
                                               have q14 := Oom.fuse_left _ _ _ _ _ _ q11 q13 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               let q15 := Oom.L q4
                                               have q16 := Oom.fuse_cancel _ _ _ _ _ _ q14 q15 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q17 := Oom.fuse_both _ _ _ _ _ _ q16 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q18 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                               have q19 := Oom.fuse_cancel _ _ _ _ _ _ q18 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q20 := Oom.fuse_cancel _ _ _ _ _ _ q19 q8 (Int.negSucc 1) (Int.ofNat 2) rfl
                                               have q21 := Oom.fuse_cancel _ _ _ _ _ _ q20 q10 (Int.negSucc 9) (Int.ofNat 10) rfl
                                               have q22 := Oom.fuse_cancel _ _ _ _ _ _ q21 q13 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q23 := Oom.fuse_both _ _ _ _ _ _ q22 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               let q25 := Oom.L q12
                                               let q26 := Oom.L (Nat.card (Vec t.h × Vec (lo c)))
                                               have q29 := fun (q24 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q13 (Oom.dot (Int.ofNat 1) q25 (Oom.dot (Int.ofNat 1) q26 Oom.dotZ))))) (q27 : Oom.Miss false
                                                 (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q13 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ q12 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q13 _ _ _
                                                 (@Oom.Order.step _ _ q26 q25 _ _ rfl) rfl) q24) q27
                                               have q30 := Oom.fuse_left _ _ _ _ _ _ q11 q26 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q31 := Oom.fuse_left _ _ _ _ _ _ q30 q25 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                               have q32 := Oom.fuse_cancel _ _ _ _ _ _ q31 q13 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q33 := Oom.fuse_both _ _ _ _ _ _ q32 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q34 := Oom.fuse_both _ _ _ _ _ _ q19 q8 (Int.negSucc 1) (Int.ofNat 2002) (Int.ofNat 2000) rfl
                                               have q35 := Oom.fuse_left _ _ _ _ _ _ q34 q10 (Int.negSucc 9) (Int.negSucc 9) rfl
                                               have q36 := Oom.fuse_left _ _ _ _ _ _ q35 q26 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                               have q37 := Oom.fuse_cancel _ _ _ _ _ _ q36 q25 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q38 := Oom.fuse_both _ _ _ _ _ _ q37 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q39 := Oom.fuse_cancel _ _ _ _ _ _ q18 q8 (Int.ofNat 2000) (Int.negSucc 1999) rfl
                                               have q40 := Oom.fuse_cancel _ _ _ _ _ _ q39 q10 (Int.negSucc 9) (Int.ofNat 10) rfl
                                               have q41 := Oom.fuse_cancel _ _ _ _ _ _ q40 q26 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q42 := Oom.fuse_both _ _ _ _ _ _ q41 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q43 := Oom.fuse_right _ _ _ _ _ _ q5 q8 (Int.negSucc 1999) (Int.ofNat 2000) rfl
                                               have q44 := Oom.fuse_right _ _ _ _ _ _ q43 q10 (Int.ofNat 10) (Int.negSucc 9) rfl
                                               let q45 := Oom.L (Nat.card (Vec t.h) * Nat.card (Vec (lo c)))
                                               have q46 := Oom.fuse_left _ _ _ _ _ _ q44 q45 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q47 := Oom.fuse_cancel _ _ _ _ _ _ q46 q26 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q48 := Oom.fuse_both _ _ _ _ _ _ q47 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               let q50 := Oom.L (Nat.card (Vec (lo c)))
                                               let q51 := Oom.L (Nat.card (Vec t.h))
                                               have q54 := fun (q49 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q45 (Oom.dot (Int.ofNat 1) q50 (Oom.dot (Int.ofNat 1) q51 Oom.dotZ))))) (q52 : Oom.Miss false
                                                 (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q45 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q45 _ _ _
                                                 (@Oom.Order.step _ _ q51 q50 _ _ rfl) rfl) q49) q52
                                               have q55 := Oom.fuse_left _ _ _ _ _ _ q44 q51 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q56 := Oom.fuse_left _ _ _ _ _ _ q55 q50 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                               have q57 := Oom.fuse_cancel _ _ _ _ _ _ q56 q45 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q58 := Oom.fuse_both _ _ _ _ _ _ q57 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q59 := Oom.fuse_both _ _ _ _ _ _ q18 q8 (Int.ofNat 2000) (Int.negSucc 2019) (Int.negSucc 19) rfl
                                               have q60 := Oom.fuse_cancel _ _ _ _ _ _ q59 q10 (Int.negSucc 9) (Int.ofNat 10) rfl
                                               have q61 := Oom.fuse_left _ _ _ _ _ _ q60 q51 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q62 := Oom.fuse_cancel _ _ _ _ _ _ q61 q50 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q63 := Oom.fuse_both _ _ _ _ _ _ q62 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q64 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (card_vector t.h))
                                               have q65 := Oom.fuse_right _ _ _ _ _ _ q5 q8 (Int.ofNat 20) (Int.negSucc 19) rfl
                                               let q66 := Oom.L (2 ^ t.h)
                                               have q67 := Oom.fuse_left _ _ _ _ _ _ q65 q66 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q68 := Oom.fuse_cancel _ _ _ _ _ _ q67 q51 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q69 := Oom.fuse_both _ _ _ _ _ _ q68 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q70 := Oom.Laws.V_le _ _ (Oom.eq_le (hi c) _ (@Eq.refl ℕ (20 * c.dp)))
                                               have q71 := Oom.fuse_cancel _ _ _ _ _ _ q18 q8 (Int.negSucc 19) (Int.ofNat 20) rfl
                                               let q72 := Oom.V (20 * c.dp)
                                               have q73 := Oom.fuse_cancel _ _ _ _ _ _ q71 q72 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q74 := Oom.fuse_both _ _ _ _ _ _ q73 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q75 := Oom.Laws.V_mul_l_up _ _ _ (@Eq.refl ℕ (20 * c.dp)) _ (@Eq.refl ℕ 20)
                                               have q76 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q72 (Oom.dot (Int.ofNat 20) q8 Oom.dotZ))) q75
                                               have q77 := Oom.fuse_pos _ _ _ _ _ _ q74 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q76
                                               have q78 := Oom.fuse_left _ _ _ _ _ _ q65 q72 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               let q79 := Oom.V (hi c)
                                               have q80 := Oom.fuse_cancel _ _ _ _ _ _ q78 q79 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q81 := Oom.fuse_both _ _ _ _ _ _ q80 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q82 := Oom.fuse_neg _ _ _ _ _ _ q81 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q77
                                               have q83 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q79 (Oom.dot (Int.ofNat 1) q72 Oom.dotZ)))) _ q70 q82
                                               have q84 := Oom.fuse_cancel _ _ _ _ _ _ q71 q79 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q85 := Oom.fuse_both _ _ _ _ _ _ q84 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q86 := Oom.fuse_pos _ _ _ _ _ _ q85 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q83)
                                               have q87 := Oom.fuse_left _ _ _ _ _ _ q65 q79 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q88 := Oom.fuse_cancel _ _ _ _ _ _ q87 (Oom.V f.n) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q89 := Oom.fuse_both _ _ _ _ _ _ q88 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q90 := Oom.fuse_neg _ _ _ _ _ _ q89 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q86
                                               have q91 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V f.n) (Oom.dot (Int.ofNat 1) q79 Oom.dotZ)))) _ (Oom.Laws.V_le _ _
                                                 (@Format.high c f)) q90
                                               have q92 := Oom.fuse_cancel _ _ _ _ _ _ q71 (Oom.V f.n) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q93 := Oom.fuse_both _ _ _ _ _ _ q92 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q94 := Oom.fuse_pos _ _ _ _ _ _ q93 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q91)
                                               have q95 := Oom.fuse_left _ _ _ _ _ _ q65 (Oom.V f.n) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q96 := Oom.fuse_cancel _ _ _ _ _ _ q95 (Oom.V t.h) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q97 := Oom.fuse_both _ _ _ _ _ _ q96 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q98 := Oom.fuse_neg _ _ _ _ _ _ q97 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q94
                                               have q99 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V t.h) (Oom.dot (Int.ofNat 1) (Oom.V f.n) Oom.dotZ)))) _ (Oom.Laws.V_le _ _
                                                 (@high c f t)) q98
                                               have q100 := Oom.fuse_cancel _ _ _ _ _ _ q71 (Oom.V t.h) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q101 := Oom.fuse_both _ _ _ _ _ _ q100 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q102 := Oom.fuse_pos _ _ _ _ _ _ q101 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q99)
                                               have q103 := Oom.fuse_left _ _ _ _ _ _ q65 (Oom.V t.h) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q104 := Oom.fuse_cancel _ _ _ _ _ _ q103 q66 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q105 := Oom.fuse_both _ _ _ _ _ _ q104 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q106 := Oom.fuse_neg _ _ _ _ _ _ q105 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q102
                                               have q107 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q66 (Oom.dot (Int.ofNat 1) (Oom.V t.h) Oom.dotZ)))) _ (Oom.Laws.L_powTwo_up _ _
                                                 (@Eq.refl ℕ (2 ^ t.h))) q106
                                               have q108 := Oom.fuse_cancel _ _ _ _ _ _ q71 q66 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q109 := Oom.fuse_both _ _ _ _ _ _ q108 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q110 := Oom.fuse_pos _ _ _ _ _ _ q109 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q107)
                                               have q111 := Oom.fuse_neg _ _ _ _ _ _ q69 rfl rfl rfl false false q110
                                               have q112 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q51 (Oom.dot (Int.ofNat 1) q66 Oom.dotZ)))) _ q64 q111
                                               have q113 := Oom.fuse_cancel _ _ _ _ _ _ q71 q51 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q114 := Oom.fuse_both _ _ _ _ _ _ q113 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q115 := Oom.fuse_pos _ _ _ _ _ _ q114 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q112)
                                               have q116 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (card_vector (lo c)))
                                               have q117 := Oom.fuse_right _ _ _ _ _ _ q5 q8 (Int.negSucc 2019) (Int.ofNat 2020) rfl
                                               have q118 := Oom.fuse_right _ _ _ _ _ _ q117 q10 (Int.ofNat 10) (Int.negSucc 9) rfl
                                               let q119 := Oom.L (2 ^ lo c)
                                               have q120 := Oom.fuse_left _ _ _ _ _ _ q118 q119 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q121 := Oom.fuse_cancel _ _ _ _ _ _ q120 q50 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q122 := Oom.fuse_both _ _ _ _ _ _ q121 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q123 := Oom.fuse_cancel _ _ _ _ _ _ q18 q8 (Int.ofNat 2020) (Int.negSucc 2019) rfl
                                               have q124 := Oom.fuse_cancel _ _ _ _ _ _ q123 q10 (Int.negSucc 9) (Int.ofNat 10) rfl
                                               have q125 := Oom.fuse_cancel _ _ _ _ _ _ q124 q119 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q126 := Oom.fuse_both _ _ _ _ _ _ q125 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               let q128 := Oom.V (c.dH - hi c - block c)
                                               let q129 := Oom.V (block c)
                                               let q130 := Oom.V (c.dH - hi c)
                                               have q133 := fun (q127 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q128 (Oom.dot (Int.negSucc 0) q129 (Oom.dot (Int.ofNat 1) q130 Oom.dotZ)))))
                                                 (q131 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q128 Oom.dotZ))) => Oom.Laws.V_sub_up _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q128 _ _ _
                                                 (@Oom.Order.step _ _ q130 q129 _ _ rfl) rfl) q127) q131
                                               have q134 := Oom.fuse_left _ _ _ _ _ _ q118 q130 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q135 := Oom.fuse_left _ _ _ _ _ _ q134 q129 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q136 := Oom.fuse_cancel _ _ _ _ _ _ q135 q128 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q137 := Oom.fuse_both _ _ _ _ _ _ q136 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q138 := Oom.fuse_both _ _ _ _ _ _ q18 q8 (Int.ofNat 2020) (Int.negSucc 1999) (Int.ofNat 20) rfl
                                               have q139 := Oom.fuse_left _ _ _ _ _ _ q138 q10 (Int.negSucc 9) (Int.negSucc 9) rfl
                                               have q140 := Oom.fuse_left _ _ _ _ _ _ q139 q130 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q141 := Oom.fuse_cancel _ _ _ _ _ _ q140 q129 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q142 := Oom.fuse_both _ _ _ _ _ _ q141 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q143 := Oom.fuse_cancel _ _ _ _ _ _ q18 q8 (Int.ofNat 20) (Int.negSucc 19) rfl
                                               have q144 := Oom.fuse_cancel _ _ _ _ _ _ q143 q10 (Int.negSucc 9) (Int.ofNat 10) rfl
                                               have q145 := Oom.fuse_cancel _ _ _ _ _ _ q144 q130 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q146 := Oom.fuse_both _ _ _ _ _ _ q145 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               let q148 := Oom.V c.dH
                                               have q151 := fun (q147 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q130 (Oom.dot (Int.negSucc 0) q79 (Oom.dot (Int.ofNat 1) q148 Oom.dotZ)))))
                                                 (q149 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q130 Oom.dotZ))) => Oom.Laws.V_sub_up _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q130 _ _ _
                                                 (@Oom.Order.step _ _ q148 q79 _ _ rfl) rfl) q147) q149
                                               have q152 := Oom.fuse_right _ _ _ _ _ _ q5 q8 (Int.negSucc 19) (Int.ofNat 20) rfl
                                               have q153 := Oom.fuse_right _ _ _ _ _ _ q152 q10 (Int.ofNat 10) (Int.negSucc 9) rfl
                                               have q154 := Oom.fuse_left _ _ _ _ _ _ q153 q148 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q155 := Oom.fuse_left _ _ _ _ _ _ q154 q79 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q156 := Oom.fuse_cancel _ _ _ _ _ _ q155 q130 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q157 := Oom.fuse_both _ _ _ _ _ _ q156 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q158 := Oom.fuse_left _ _ _ _ _ _ q143 q10 (Int.negSucc 9) (Int.negSucc 9) rfl
                                               have q159 := Oom.fuse_left _ _ _ _ _ _ q158 q148 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q160 := Oom.fuse_cancel _ _ _ _ _ _ q159 q79 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q161 := Oom.fuse_both _ _ _ _ _ _ q160 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q162 := Oom.Laws.V_le _ _ (Oom.eq_le _ _ (Scale.dH_eq c))
                                               have q163 := Oom.fuse_right _ _ _ _ _ _ q5 q10 (Int.ofNat 10) (Int.negSucc 9) rfl
                                               let q164 := Oom.V (10 * c.dJ)
                                               have q165 := Oom.fuse_left _ _ _ _ _ _ q163 q164 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q166 := Oom.fuse_cancel _ _ _ _ _ _ q165 q148 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q167 := Oom.fuse_both _ _ _ _ _ _ q166 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q168 := Oom.fuse_cancel _ _ _ _ _ _ q18 q10 (Int.negSucc 9) (Int.ofNat 10) rfl
                                               have q169 := Oom.fuse_cancel _ _ _ _ _ _ q168 q164 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q170 := Oom.fuse_both _ _ _ _ _ _ q169 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q171 := Oom.Laws.V_mul_l_up _ _ _ (@Eq.refl ℕ (10 * c.dJ)) _ (@Eq.refl ℕ 10)
                                               have q172 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q164 (Oom.dot (Int.ofNat 10) q10 Oom.dotZ))) q171
                                               have q173 := Oom.fuse_pos _ _ _ _ _ _ q170 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q172
                                               have q174 := Oom.fuse_neg _ _ _ _ _ _ q167 rfl rfl rfl false false q173
                                               have q175 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q148 (Oom.dot (Int.ofNat 1) q164 Oom.dotZ)))) _ q162 q174
                                               have q176 := Oom.fuse_cancel _ _ _ _ _ _ q168 q148 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q177 := Oom.fuse_both _ _ _ _ _ _ q176 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q178 := Oom.fuse_pos _ _ _ _ _ _ q177 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q175)
                                               have q181 := fun (q179 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q79 (Oom.dot (Int.negSucc 0) q72 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Oom.eq_le _ (hi c) (@Eq.refl ℕ
                                                 (20 * c.dp))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q72 q79 _ _ rfl) q179)
                                               have q182 := Oom.fuse_left _ _ _ _ _ _ q152 q72 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q183 := Oom.fuse_cancel _ _ _ _ _ _ q182 q79 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q184 := Oom.fuse_both _ _ _ _ _ _ q183 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q185 := Oom.fuse_cancel _ _ _ _ _ _ q143 q72 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q186 := Oom.fuse_both _ _ _ _ _ _ q185 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q187 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ (20 * c.dp)) _ (@Eq.refl ℕ 20)
                                               have q188 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q72 (Oom.dot (Int.negSucc 19) q8 Oom.dotZ))) q187
                                               have q189 := Oom.fuse_pos _ _ _ _ _ _ q186 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q188
                                               have q190 := Oom.fuse_neg _ _ _ _ _ _ q184 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q189
                                               have q191 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q181 q190)
                                               have q192 := Oom.fuse_pos _ _ _ _ _ _ q161 rfl rfl rfl true _ q178 q191
                                               have q193 := Oom.fuse_neg _ _ _ _ _ _ q157 rfl rfl rfl false false q192
                                               have q194 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 10)
                                               have q195 := Oom.fuse_right _ _ _ _ _ _ q194 q8 (Int.negSucc 19) (Int.ofNat 2) rfl
                                               have q196 := Oom.fuse_right _ _ _ _ _ _ q195 q10 (Int.ofNat 10) (Int.negSucc 0) rfl
                                               have q197 := Oom.fuse_cancel _ _ _ _ _ _ q196 q130 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q198 := Oom.fuse_both _ _ _ _ _ _ q197 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q199 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 999999999999999998)
                                               have q200 := Oom.fuse_both _ _ _ _ _ _ q199 q8 (Int.ofNat 2) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                               have q201 := Oom.fuse_cancel _ _ _ _ _ _ q200 q10 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q202 := Oom.fuse_both _ _ _ _ _ _ q201 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q203 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                               have q204 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                               have q205 := Oom.fuse_right _ _ _ _ _ _ q203 q6 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q204
                                               have q206 := Oom.fuse_cancel _ _ _ _ _ _ q205 q8 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q207 := Oom.fuse_both _ _ _ _ _ _ q206 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q208 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000)
                                               have q209 := Oom.fuse_cancel _ _ _ _ _ _ q208 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q210 := Oom.fuse_both _ _ _ _ _ _ q209 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                               have q213 := fun (q211 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q6 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                 (Scale.M_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q6 _ _ rfl) q211)
                                               have q214 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                                               have q215 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q214)
                                               have q216 := Oom.fuse_cancel _ _ _ _ _ _ q18 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q217 := Oom.fuse_both _ _ _ _ _ _ q216 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                               have q218 := Oom.fuse_pos _ _ _ _ _ _ q217 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q215
                                               have q219 := Oom.fuse_left _ _ _ _ _ _ q5 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q220 := Oom.fuse_cancel _ _ _ _ _ _ q219 q6 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q221 := Oom.fuse_both _ _ _ _ _ _ q220 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
                                               have q222 := Oom.fuse_neg _ _ _ _ _ _ q221 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q218
                                               have q223 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q213 q222)
                                               have q224 := Oom.fuse_pos _ _ _ _ _ _ q210 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q223
                                               let q226 := Oom.V (shield 1000000000000000000 * c.S)
                                               have q228 := fun (q225 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q8 (Oom.dot (Int.negSucc 0) q226 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dp_lower c)
                                                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q226 q8 _ _ rfl) q225)
                                               have q229 := Oom.fuse_right _ _ _ _ _ _ q5 q6 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                 (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) rfl
                                               have q230 := Oom.fuse_left _ _ _ _ _ _ q229 q226 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q231 := Oom.fuse_cancel _ _ _ _ _ _ q230 q8 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q232 := Oom.fuse_both _ _ _ _ _ _ q231 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q233 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                                               have q234 := Oom.fuse_right _ _ _ _ _ _ q233 q6 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                 (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) rfl
                                               have q235 := Oom.fuse_left _ _ _ _ _ _ q234 (Oom.V c.S) (Int.negSucc 999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
                                               have q236 := Oom.fuse_cancel _ _ _ _ _ _ q235 q226 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q237 := Oom.fuse_both _ _ _ _ _ _ q236 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               let q239 := Oom.V (shield 1000000000000000000 * c.dS)
                                               have q241 := fun (q238 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.S) (Oom.dot (Int.negSucc 0) q239 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.S_lower c)
                                                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q239 _ _ _ rfl) q238)
                                               have q242 := Oom.fuse_right _ _ _ _ _ _ q5 q6 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                 (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) rfl
                                               have q243 := Oom.fuse_left _ _ _ _ _ _ q242 q239 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q244 := Oom.fuse_cancel _ _ _ _ _ _ q243 (Oom.V c.S) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q245 := Oom.fuse_both _ _ _ _ _ _ q244 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q246 := Oom.fuse_right _ _ _ _ _ _ q233 q6 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                 (Int.ofNat 1000000000000000000000000000000000000000000000000000000) rfl
                                               have q247 := Oom.fuse_left _ _ _ _ _ _ q246 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
                                               have q248 := Oom.fuse_cancel _ _ _ _ _ _ q247 q239 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q249 := Oom.fuse_both _ _ _ _ _ _ q248 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               let q251 := Oom.V (shield 1000000000000000000 * c.R)
                                               have q253 := fun (q250 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) q251 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dS_lower c)
                                                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q251 _ _ _ rfl) q250)
                                               have q254 := Oom.fuse_right _ _ _ _ _ _ q5 q6 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) rfl
                                               have q255 := Oom.fuse_left _ _ _ _ _ _ q254 q251 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q256 := Oom.fuse_cancel _ _ _ _ _ _ q255 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q257 := Oom.fuse_both _ _ _ _ _ _ q256 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q258 := Oom.fuse_right _ _ _ _ _ _ q233 q6 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                                               have q259 := Oom.fuse_left _ _ _ _ _ _ q258 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
                                               have q260 := Oom.fuse_cancel _ _ _ _ _ _ q259 q251 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q261 := Oom.fuse_both _ _ _ _ _ _ q260 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               let q263 := Oom.V (shield 1000000000000000000 * c.R0)
                                               have q265 := fun (q262 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) q263 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R_lower c)
                                                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q263 _ _ _ rfl) q262)
                                               have q266 := Oom.fuse_right _ _ _ _ _ _ q5 q6 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                                               have q267 := Oom.fuse_left _ _ _ _ _ _ q266 q263 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q268 := Oom.fuse_cancel _ _ _ _ _ _ q267 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q269 := Oom.fuse_both _ _ _ _ _ _ q268 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q270 := Oom.fuse_right _ _ _ _ _ _ q233 q6 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                               have q271 := Oom.fuse_left _ _ _ _ _ _ q270 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                               have q272 := Oom.fuse_cancel _ _ _ _ _ _ q271 q263 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q273 := Oom.fuse_both _ _ _ _ _ _ q272 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               let q275 := Oom.V (shield 1000000000000000000 * c.M)
                                               have q277 := fun (q274 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) q275 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R0_lower c)
                                                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q275 _ _ _ rfl) q274)
                                               have q278 := Oom.fuse_right _ _ _ _ _ _ q5 q6 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                               have q279 := Oom.fuse_left _ _ _ _ _ _ q278 q275 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q280 := Oom.fuse_cancel _ _ _ _ _ _ q279 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q281 := Oom.fuse_both _ _ _ _ _ _ q280 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q282 := Oom.fuse_cancel _ _ _ _ _ _ q18 q6 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                               have q283 := Oom.fuse_cancel _ _ _ _ _ _ q282 q275 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q284 := Oom.fuse_both _ _ _ _ _ _ q283 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q285 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q275 (Oom.dot (Int.negSucc 999999999999999999) q6 Oom.dotZ)))
                                                 (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                               have q286 := Oom.fuse_pos _ _ _ _ _ _ q284 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q285
                                               have q287 := Oom.fuse_neg _ _ _ _ _ _ q281 rfl rfl rfl false false q286
                                               have q288 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q277 q287)
                                               have q289 := Oom.fuse_cancel _ _ _ _ _ _ q282 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q290 := Oom.fuse_both _ _ _ _ _ _ q289 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q291 := Oom.fuse_pos _ _ _ _ _ _ q290 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q288
                                               have q292 := Oom.fuse_neg _ _ _ _ _ _ q273 rfl rfl rfl false false q291
                                               have q293 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q263 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R0) Oom.dotZ)))) _
                                                 (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q292
                                               have q294 := Oom.fuse_cancel _ _ _ _ _ _ q18 q6 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
                                               have q295 := Oom.fuse_cancel _ _ _ _ _ _ q294 q263 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q296 := Oom.fuse_both _ _ _ _ _ _ q295 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q297 := Oom.fuse_pos _ _ _ _ _ _ q296 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q293)
                                               have q298 := Oom.fuse_neg _ _ _ _ _ _ q269 rfl rfl rfl false false q297
                                               have q299 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q265 q298)
                                               have q300 := Oom.fuse_cancel _ _ _ _ _ _ q294 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q301 := Oom.fuse_both _ _ _ _ _ _ q300 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q302 := Oom.fuse_pos _ _ _ _ _ _ q301 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q299
                                               have q303 := Oom.fuse_neg _ _ _ _ _ _ q261 rfl rfl rfl false false q302
                                               have q304 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q251 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R) Oom.dotZ)))) _
                                                 (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q303
                                               have q305 := Oom.fuse_cancel _ _ _ _ _ _ q18 q6 (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                                               have q306 := Oom.fuse_cancel _ _ _ _ _ _ q305 q251 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q307 := Oom.fuse_both _ _ _ _ _ _ q306 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q308 := Oom.fuse_pos _ _ _ _ _ _ q307 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q304)
                                               have q309 := Oom.fuse_neg _ _ _ _ _ _ q257 rfl rfl rfl false false q308
                                               have q310 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q253 q309)
                                               have q311 := Oom.fuse_cancel _ _ _ _ _ _ q305 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q312 := Oom.fuse_both _ _ _ _ _ _ q311 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q313 := Oom.fuse_pos _ _ _ _ _ _ q312 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q310
                                               have q314 := Oom.fuse_neg _ _ _ _ _ _ q249 rfl rfl rfl false false q313
                                               have q315 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q239 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dS) Oom.dotZ)))) _
                                                 (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q314
                                               have q316 := Oom.fuse_cancel _ _ _ _ _ _ q18 q6 (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                                 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                                               have q317 := Oom.fuse_cancel _ _ _ _ _ _ q316 q239 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q318 := Oom.fuse_both _ _ _ _ _ _ q317 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q319 := Oom.fuse_pos _ _ _ _ _ _ q318 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q315)
                                               have q320 := Oom.fuse_neg _ _ _ _ _ _ q245 rfl rfl rfl false false q319
                                               have q321 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q241 q320)
                                               have q322 := Oom.fuse_cancel _ _ _ _ _ _ q316 (Oom.V c.S) (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q323 := Oom.fuse_both _ _ _ _ _ _ q322 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q324 := Oom.fuse_pos _ _ _ _ _ _ q323 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q321
                                               have q325 := Oom.fuse_neg _ _ _ _ _ _ q237 rfl rfl rfl false false q324
                                               have q326 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q226 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.S) Oom.dotZ)))) _
                                                 (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q325
                                               have q327 := Oom.fuse_cancel _ _ _ _ _ _ q18 q6 (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                                               have q328 := Oom.fuse_cancel _ _ _ _ _ _ q327 q226 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q329 := Oom.fuse_both _ _ _ _ _ _ q328 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q330 := Oom.fuse_pos _ _ _ _ _ _ q329 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q326)
                                               have q331 := Oom.fuse_neg _ _ _ _ _ _ q232 rfl rfl rfl false false q330
                                               have q332 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q228 q331)
                                               have q333 := Oom.fuse_pos _ _ _ _ _ _ q207 rfl rfl rfl true _ q224 q332
                                               let q335 := Oom.V (shield 1000000000000000000 * c.dp)
                                               have q337 := fun (q334 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q10 (Oom.dot (Int.negSucc 0) q335 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dJ_lower c)
                                                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q335 q10 _ _ rfl) q334)
                                               have q338 := Oom.fuse_right _ _ _ _ _ _ q5 q8 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                               have q339 := Oom.fuse_left _ _ _ _ _ _ q338 q335 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q340 := Oom.fuse_cancel _ _ _ _ _ _ q339 q10 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q341 := Oom.fuse_both _ _ _ _ _ _ q340 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q342 := Oom.fuse_cancel _ _ _ _ _ _ q18 q8 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                               have q343 := Oom.fuse_cancel _ _ _ _ _ _ q342 q335 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q344 := Oom.fuse_both _ _ _ _ _ _ q343 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q345 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q335 (Oom.dot (Int.negSucc 999999999999999999) q8 Oom.dotZ)))
                                                 (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                               have q346 := Oom.fuse_pos _ _ _ _ _ _ q344 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q345
                                               have q347 := Oom.fuse_neg _ _ _ _ _ _ q341 rfl rfl rfl false false q346
                                               have q348 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q337 q347)
                                               have q349 := Oom.fuse_pos _ _ _ _ _ _ q202 rfl rfl rfl true _ q333 q348
                                               have q350 := Oom.fuse_neg _ _ _ _ _ _ q198 rfl rfl rfl false false q349
                                               have q351 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q151 q193 q350)
                                               have q352 := Oom.fuse_pos _ _ _ _ _ _ q146 rfl rfl rfl true _ Oom.miss_zero q351
                                               let q354 := Oom.V (shield 2000 * c.dp)
                                               have q355 := Oom.eq_le _ (block c) (@Eq.refl ℕ (shield 2000 * c.dp))
                                               have q357 := fun (q353 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q129 (Oom.dot (Int.negSucc 0) q354 Oom.dotZ)))) => Oom.Laws.V_le _ _ q355
                                                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q354 q129 _ _ rfl) q353)
                                               have q358 := Oom.fuse_cancel _ _ _ _ _ _ q39 q354 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q359 := Oom.fuse_both _ _ _ _ _ _ q358 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q360 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ (shield 2000 * c.dp)) _ (shield_eq 2000)
                                               have q361 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q354 (Oom.dot (Int.negSucc 1999) q8 Oom.dotZ))) q360
                                               have q362 := Oom.fuse_pos _ _ _ _ _ _ q359 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q361
                                               have q363 := Oom.fuse_left _ _ _ _ _ _ q43 q354 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q364 := Oom.fuse_cancel _ _ _ _ _ _ q363 q129 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q365 := Oom.fuse_both _ _ _ _ _ _ q364 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q366 := Oom.fuse_neg _ _ _ _ _ _ q365 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q362
                                               have q367 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q357 q366)
                                               have q368 := Oom.fuse_pos _ _ _ _ _ _ q142 rfl rfl rfl true _ q352 q367
                                               have q369 := Oom.fuse_neg _ _ _ _ _ _ q137 rfl rfl rfl false false q368
                                               have q370 := Oom.fuse_right _ _ _ _ _ _ q194 q8 (Int.negSucc 2019) (Int.ofNat 202) rfl
                                               have q371 := Oom.fuse_right _ _ _ _ _ _ q370 q10 (Int.ofNat 10) (Int.negSucc 0) rfl
                                               have q372 := Oom.fuse_cancel _ _ _ _ _ _ q371 q128 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q373 := Oom.fuse_both _ _ _ _ _ _ q372 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q374 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 999999999999999798)
                                               have q375 := Oom.fuse_both _ _ _ _ _ _ q374 q8 (Int.ofNat 202) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                               have q376 := Oom.fuse_cancel _ _ _ _ _ _ q375 q10 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q377 := Oom.fuse_both _ _ _ _ _ _ q376 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q378 := Oom.fuse_pos _ _ _ _ _ _ q377 rfl rfl rfl true _ q333 q348
                                               have q379 := Oom.fuse_neg _ _ _ _ _ _ q373 rfl rfl rfl false false q378
                                               have q380 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q133 q369 q379)
                                               have q381 := Oom.fuse_cancel _ _ _ _ _ _ q124 q128 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q382 := Oom.fuse_both _ _ _ _ _ _ q381 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q383 := Oom.fuse_pos _ _ _ _ _ _ q382 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q380
                                               have q384 := Oom.fuse_left _ _ _ _ _ _ q118 q128 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q385 := Oom.fuse_cancel _ _ _ _ _ _ q384 (Oom.V (lo c)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q386 := Oom.fuse_both _ _ _ _ _ _ q385 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q387 := Oom.fuse_neg _ _ _ _ _ _ q386 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q383
                                               have q388 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (lo c)) (Oom.dot (Int.ofNat 1) q128 Oom.dotZ)))) _ (@Oom.Laws.V_le _ _
                                                 (@Oom.eq_le _ _ rfl)) q387
                                               have q389 := Oom.fuse_cancel _ _ _ _ _ _ q124 (Oom.V (lo c)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q390 := Oom.fuse_both _ _ _ _ _ _ q389 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q391 := Oom.fuse_pos _ _ _ _ _ _ q390 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q388)
                                               have q392 := Oom.fuse_left _ _ _ _ _ _ q118 (Oom.V (lo c)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q393 := Oom.fuse_cancel _ _ _ _ _ _ q392 q119 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q394 := Oom.fuse_both _ _ _ _ _ _ q393 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q395 := Oom.fuse_neg _ _ _ _ _ _ q394 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q391
                                               have q396 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q119 (Oom.dot (Int.ofNat 1) (Oom.V (lo c)) Oom.dotZ)))) _ (Oom.Laws.L_powTwo_up _ _
                                                 (@Eq.refl ℕ (2 ^ lo c))) q395
                                               have q397 := Oom.fuse_pos _ _ _ _ _ _ q126 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q396)
                                               have q398 := Oom.fuse_neg _ _ _ _ _ _ q122 rfl rfl rfl false false q397
                                               have q399 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q50 (Oom.dot (Int.ofNat 1) q119 Oom.dotZ)))) _ q116 q398
                                               have q400 := Oom.fuse_pos _ _ _ _ _ _ q63 rfl rfl rfl true _ q115 (Oom.FM.Forward.toHolds _ _ q399)
                                               have q401 := Oom.fuse_neg _ _ _ _ _ _ q58 rfl rfl rfl false false q400
                                               have q402 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10) (Int.ofNat 1)
                                               have q403 := Oom.fuse_both _ _ _ _ _ _ q402 q8 (Int.ofNat 2000) (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999997999) rfl
                                               have q404 := Oom.fuse_cancel _ _ _ _ _ _ q403 q10 (Int.negSucc 9) (Int.ofNat 1) rfl
                                               have q405 := Oom.fuse_both _ _ _ _ _ _ q404 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q406 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9999999999999998000) (Int.ofNat 1)
                                               have q407 := Oom.fuse_right _ _ _ _ _ _ q406 q6 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                 (Int.negSucc 9999999999999997999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                                               have q408 := Oom.fuse_cancel _ _ _ _ _ _ q407 q8 (Int.negSucc 9999999999999997999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q409 := Oom.fuse_both _ _ _ _ _ _ q408 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q410 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9999999999999998000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                 (Int.ofNat 9999999999999998000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                               have q411 := Oom.fuse_cancel _ _ _ _ _ _ q410 q6 (Int.negSucc 9999999999999997999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1)
                                                 (@Eq.refl ℤ (Int.ofNat 0))
                                               have q412 := @Eq.refl ℤ (Int.negSucc 9999999999999998000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                               have q413 := Oom.fuse_both _ _ _ _ _ _ q411 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q412
                                               have q414 := Oom.fuse_pos _ _ _ _ _ _ q413 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q223
                                               have q415 := Oom.fuse_pos _ _ _ _ _ _ q409 rfl rfl rfl true _ q414 q332
                                               have q416 := Oom.fuse_pos _ _ _ _ _ _ q405 rfl rfl rfl true _ q415 q348
                                               have q417 := Oom.fuse_cancel _ _ _ _ _ _ q44 q45 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q418 := Oom.fuse_both _ _ _ _ _ _ q417 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q419 := Oom.fuse_neg _ _ _ _ _ _ q418 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q416
                                               have q420 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q54 q401 q419)
                                               have q421 := Oom.fuse_cancel _ _ _ _ _ _ q40 q45 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q422 := Oom.fuse_both _ _ _ _ _ _ q421 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q423 := Oom.fuse_pos _ _ _ _ _ _ q422 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q420
                                               have q424 := Oom.fuse_neg _ _ _ _ _ _ q48 rfl rfl rfl false false q423
                                               have q425 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q26 (Oom.dot (Int.ofNat 1) q45 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _
                                                 (@Nat.card_prod _ _))) q424
                                               have q426 := Oom.fuse_pos _ _ _ _ _ _ q42 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q425)
                                               let q428 := Nat.card (Vec t.k)
                                               have q434 := fun (q427 : Vec t.h × Vec (lo c)) => have q432 := (fun (q429 : Vec t.k) => have q430 := (h (b, DFunLike.coe (mix t 0).get (q427, q429)) qi1 :); (Nat.le_trans q430 (Nat.le_refl
                                                 (Format.loadCap f)) :) :); have q433 := (Oom.Push.mul _ _ _ _ (Nat.le_refl q428) (peak_le q432) :); (Nat.le_trans (@Oom.sum_bound _ _ _) q433 :)
                                               have q435 := Oom.fuse_right _ _ _ _ _ _ q7 q8 (Int.ofNat 2002) (Int.negSucc 2001) rfl
                                               let q436 := Oom.L (q428 * Format.loadCap f)
                                               have q437 := Oom.fuse_left _ _ _ _ _ _ q435 q436 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q438 := Oom.fuse_cancel _ _ _ _ _ _ q437 q25 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q439 := Oom.fuse_both _ _ _ _ _ _ q438 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               let q441 := Oom.L (Format.loadCap f)
                                               let q442 := Oom.L q428
                                               have q444 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (q428 * Format.loadCap f))
                                               have q446 := fun (q440 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q436 (Oom.dot (Int.ofNat 1) q441 (Oom.dot (Int.ofNat 1) q442 Oom.dotZ)))))
                                                 (q443 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q436 Oom.dotZ))) => And.left q444 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q436 _ _ _
                                                 (@Oom.Order.step _ _ q442 q441 _ _ rfl) rfl) q440) q443
                                               have q447 := Oom.fuse_left _ _ _ _ _ _ q435 q442 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q448 := Oom.fuse_left _ _ _ _ _ _ q447 q441 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                               have q449 := Oom.fuse_cancel _ _ _ _ _ _ q448 q436 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q450 := Oom.fuse_both _ _ _ _ _ _ q449 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q451 := Oom.fuse_left _ _ _ _ _ _ q18 q6 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q452 := Oom.fuse_cancel _ _ _ _ _ _ q451 q8 (Int.negSucc 2001) (Int.ofNat 2002) rfl
                                               have q453 := Oom.fuse_left _ _ _ _ _ _ q452 q442 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q454 := Oom.fuse_cancel _ _ _ _ _ _ q453 q441 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q455 := Oom.fuse_both _ _ _ _ _ _ q454 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q456 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (card_vector t.k))
                                               let q457 := Oom.L (2 ^ c.M)
                                               have q458 := Oom.fuse_left _ _ _ _ _ _ q7 q457 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q459 := Oom.fuse_cancel _ _ _ _ _ _ q458 (Oom.L c.M) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q460 := Oom.fuse_both _ _ _ _ _ _ q459 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q461 := Oom.fuse_cancel _ _ _ _ _ _ q19 q457 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q462 := Oom.fuse_both _ _ _ _ _ _ q461 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q463 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q457 (Oom.dot (Int.ofNat 1) q6 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.M)))
                                               have q464 := Oom.fuse_pos _ _ _ _ _ _ q462 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q463
                                               have q465 := Oom.fuse_neg _ _ _ _ _ _ q460 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q464
                                               have q466 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.M) (Oom.dot (Int.ofNat 1) q457 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
                                                 (Scale.M_upper c)) q465
                                               have q467 := Oom.fuse_cancel _ _ _ _ _ _ q19 (Oom.L c.M) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q468 := Oom.fuse_both _ _ _ _ _ _ q467 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q469 := Oom.fuse_pos _ _ _ _ _ _ q468 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q466)
                                               have q470 := Oom.fuse_left _ _ _ _ _ _ q7 (Oom.L c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q471 := Oom.fuse_cancel _ _ _ _ _ _ q470 (Oom.L t.τ) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q472 := Oom.fuse_both _ _ _ _ _ _ q471 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q473 := Oom.fuse_neg _ _ _ _ _ _ q472 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q469
                                               have q474 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L t.τ) (Oom.dot (Int.ofNat 1) (Oom.L c.M) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
                                                 (@small c f t)) q473
                                               have q475 := Oom.fuse_cancel _ _ _ _ _ _ q19 (Oom.L t.τ) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q476 := Oom.fuse_both _ _ _ _ _ _ q475 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q477 := Oom.fuse_pos _ _ _ _ _ _ q476 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q474)
                                               have q478 := Oom.fuse_left _ _ _ _ _ _ q7 (Oom.L t.τ) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               let q479 := Oom.L (2 ^ t.k)
                                               have q480 := Oom.fuse_cancel _ _ _ _ _ _ q478 q479 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q481 := Oom.fuse_both _ _ _ _ _ _ q480 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q482 := Oom.fuse_neg _ _ _ _ _ _ q481 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q477
                                               have q483 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q479 (Oom.dot (Int.ofNat 1) (Oom.L t.τ) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
                                                 (@pack c f t)) q482
                                               have q484 := Oom.fuse_cancel _ _ _ _ _ _ q19 q479 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q485 := Oom.fuse_both _ _ _ _ _ _ q484 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q486 := Oom.fuse_pos _ _ _ _ _ _ q485 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q483)
                                               have q487 := Oom.fuse_left _ _ _ _ _ _ q7 q479 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q488 := Oom.fuse_cancel _ _ _ _ _ _ q487 q442 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q489 := Oom.fuse_both _ _ _ _ _ _ q488 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q490 := Oom.fuse_neg _ _ _ _ _ _ q489 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q486
                                               have q491 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q442 (Oom.dot (Int.ofNat 1) q479 Oom.dotZ)))) _ q456 q490
                                               have q492 := Oom.fuse_cancel _ _ _ _ _ _ q19 q442 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q493 := Oom.fuse_both _ _ _ _ _ _ q492 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q494 := Oom.fuse_pos _ _ _ _ _ _ q493 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q491)
                                               have q495 := Oom.fuse_right _ _ _ _ _ _ q5 q8 (Int.ofNat 2002) (Int.negSucc 2001) rfl
                                               let q496 := c.p ^ shield 2001
                                               let q497 := Oom.L (f.progress * q496)
                                               have q498 := Oom.fuse_left _ _ _ _ _ _ q495 q497 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q499 := Oom.fuse_cancel _ _ _ _ _ _ q498 q441 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q500 := Oom.fuse_both _ _ _ _ _ _ q499 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               let q502 := Oom.L q496
                                               let q503 := Oom.L f.progress
                                               have q506 := fun (q501 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q497 (Oom.dot (Int.ofNat 1) q502 (Oom.dot (Int.ofNat 1) q503 Oom.dotZ)))))
                                                 (q504 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q497 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ q496 _ rfl) (@Oom.Order.restore _ _ _ _
                                                 (@Oom.Order.ins _ q497 _ _ _ (@Oom.Order.step _ _ q503 q502 _ _ rfl) rfl) q501) q504
                                               have q507 := Oom.fuse_left _ _ _ _ _ _ q495 q503 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q508 := Oom.fuse_left _ _ _ _ _ _ q507 q502 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q509 := Oom.fuse_cancel _ _ _ _ _ _ q508 q497 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q510 := Oom.fuse_both _ _ _ _ _ _ q509 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q511 := Oom.fuse_both _ _ _ _ _ _ q18 q8 (Int.negSucc 2001) (Int.ofNat 2001) (Int.negSucc 0) rfl
                                               have q512 := Oom.fuse_left _ _ _ _ _ _ q511 q503 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q513 := Oom.fuse_cancel _ _ _ _ _ _ q512 q502 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q514 := Oom.fuse_both _ _ _ _ _ _ q513 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q515 := Oom.fuse_right _ _ _ _ _ _ q5 q8 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               let q516 := Oom.L c.p
                                               have q517 := Oom.fuse_left _ _ _ _ _ _ q515 q516 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q518 := Oom.fuse_cancel _ _ _ _ _ _ q517 q503 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q519 := Oom.fuse_both _ _ _ _ _ _ q518 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q520 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.p_eq c))
                                               have q521 := Oom.fuse_cancel _ _ _ _ _ _ q18 q8 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               let q522 := Oom.L (2 ^ c.dp)
                                               have q523 := Oom.fuse_cancel _ _ _ _ _ _ q521 q522 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q524 := Oom.fuse_both _ _ _ _ _ _ q523 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q525 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q522 (Oom.dot (Int.ofNat 1) q8 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dp)))
                                               have q526 := Oom.fuse_pos _ _ _ _ _ _ q524 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q525
                                               have q527 := Oom.fuse_left _ _ _ _ _ _ q515 q522 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q528 := Oom.fuse_cancel _ _ _ _ _ _ q527 q516 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q529 := Oom.fuse_both _ _ _ _ _ _ q528 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q530 := Oom.fuse_neg _ _ _ _ _ _ q529 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q526
                                               have q531 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q516 (Oom.dot (Int.ofNat 1) q522 Oom.dotZ)))) _ q520 q530
                                               have q532 := Oom.fuse_cancel _ _ _ _ _ _ q521 q516 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q533 := Oom.fuse_both _ _ _ _ _ _ q532 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q534 := Oom.fuse_pos _ _ _ _ _ _ q533 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q531)
                                               have q535 := Oom.fuse_neg _ _ _ _ _ _ q519 rfl rfl rfl false false q534
                                               have q536 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q503 (Oom.dot (Int.ofNat 1) q516 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
                                                 (@Format.early c f)) q535
                                               have q537 := Oom.fuse_cancel _ _ _ _ _ _ q521 q503 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q538 := Oom.fuse_both _ _ _ _ _ _ q537 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q539 := Oom.fuse_pos _ _ _ _ _ _ q538 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q536)
                                               have q540 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ q496) _ (shield_eq 2001) (@Eq.refl Bool true)
                                               have q541 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2001)
                                               have q542 := Oom.fuse_right _ _ _ _ _ _ q541 q8 (Int.ofNat 2001) (Int.negSucc 0) rfl
                                               have q543 := Oom.fuse_left _ _ _ _ _ _ q542 q516 (Int.ofNat 2001) (Int.ofNat 1) rfl
                                               have q544 := Oom.fuse_cancel _ _ _ _ _ _ q543 q502 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q545 := Oom.fuse_both _ _ _ _ _ _ q544 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q546 := Oom.fuse_neg _ _ _ _ _ _ q545 rfl rfl rfl false false q534
                                               have q547 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2001) (Int.ofNat 1)
                                               have q548 := Oom.fuse_right _ _ _ _ _ _ q547 q6 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                 (Int.negSucc 2000999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                                               have q549 := Oom.fuse_cancel _ _ _ _ _ _ q548 q8 (Int.negSucc 2000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q550 := Oom.fuse_both _ _ _ _ _ _ q549 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q551 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                 (Int.ofNat 2001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                               have q552 := Oom.fuse_cancel _ _ _ _ _ _ q551 q6 (Int.negSucc 2000999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ
                                                 (Int.ofNat 0))
                                               have q553 := @Eq.refl ℤ (Int.negSucc 2001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                               have q554 := Oom.fuse_both _ _ _ _ _ _ q552 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q553
                                               have q555 := Oom.fuse_pos _ _ _ _ _ _ q554 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q223
                                               have q556 := Oom.fuse_pos _ _ _ _ _ _ q550 rfl rfl rfl true _ q555 q332
                                               have q557 := Oom.fuse_right _ _ _ _ _ _ q5 q8 (Int.ofNat 2001) (Int.negSucc 2000) rfl
                                               have q558 := Oom.fuse_cancel _ _ _ _ _ _ q557 q502 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q559 := Oom.fuse_both _ _ _ _ _ _ q558 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                               have q560 := Oom.fuse_neg _ _ _ _ _ _ q559 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q556
                                               have q561 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q502 (Oom.dot (Int.ofNat 2001) q516 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                 (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q502 Oom.dotZ))) _ q540 q546 q560
                                               have q562 := Oom.fuse_pos _ _ _ _ _ _ q514 rfl rfl rfl true _ q539 (Oom.FM.Forward.toHolds _ _ q561)
                                               have q563 := Oom.fuse_neg _ _ _ _ _ _ q510 rfl rfl rfl false false q562
                                               have q564 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2002) (Int.ofNat 1)
                                               have q565 := Oom.fuse_right _ _ _ _ _ _ q564 q6 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                 (Int.negSucc 2001999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                                               have q566 := Oom.fuse_cancel _ _ _ _ _ _ q565 q8 (Int.negSucc 2001) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q567 := Oom.fuse_both _ _ _ _ _ _ q566 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q568 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                 (Int.ofNat 2002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                               have q569 := Oom.fuse_cancel _ _ _ _ _ _ q568 q6 (Int.negSucc 2001999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ
                                                 (Int.ofNat 0))
                                               have q570 := @Eq.refl ℤ (Int.negSucc 2002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                               have q571 := Oom.fuse_both _ _ _ _ _ _ q569 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q570
                                               have q572 := Oom.fuse_pos _ _ _ _ _ _ q571 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q223
                                               have q573 := Oom.fuse_pos _ _ _ _ _ _ q567 rfl rfl rfl true _ q572 q332
                                               have q574 := Oom.fuse_cancel _ _ _ _ _ _ q495 q497 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q575 := Oom.fuse_both _ _ _ _ _ _ q574 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                               have q576 := Oom.fuse_neg _ _ _ _ _ _ q575 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q573
                                               have q577 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q506 q563 q576)
                                               have q578 := Oom.fuse_cancel _ _ _ _ _ _ q18 q8 (Int.negSucc 2001) (Int.ofNat 2002) rfl
                                               have q579 := Oom.fuse_cancel _ _ _ _ _ _ q578 q497 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q580 := Oom.fuse_both _ _ _ _ _ _ q579 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q581 := Oom.fuse_pos _ _ _ _ _ _ q580 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q577
                                               have q582 := Oom.fuse_neg _ _ _ _ _ _ q500 rfl rfl rfl false false q581
                                               have q583 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q441 (Oom.dot (Int.ofNat 1) q497 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _
                                                 (@Oom.eq_le _ _ rfl)) q582
                                               have q584 := Oom.fuse_pos _ _ _ _ _ _ q455 rfl rfl rfl true _ q494 (Oom.FM.Forward.toHolds _ _ q583)
                                               have q585 := Oom.fuse_neg _ _ _ _ _ _ q450 rfl rfl rfl false false q584
                                               have q586 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                 (Int.ofNat 2002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000001)
                                               have q587 := Oom.fuse_cancel _ _ _ _ _ _ q586 q6 (Int.negSucc 2002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ
                                                 (Int.ofNat 0))
                                               have q588 := @Eq.refl ℤ (Int.negSucc 2002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000)
                                               have q589 := Oom.fuse_both _ _ _ _ _ _ q587 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q588
                                               have q590 := Oom.fuse_pos _ _ _ _ _ _ q589 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q223
                                               have q591 := Oom.fuse_both _ _ _ _ _ _ q564 q6 (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                 (Int.negSucc 2002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) rfl
                                               have q592 := Oom.fuse_cancel _ _ _ _ _ _ q591 q8 (Int.negSucc 2001) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q593 := Oom.fuse_both _ _ _ _ _ _ q592 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q594 := Oom.fuse_pos _ _ _ _ _ _ q593 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q590 q332
                                               have q595 := Oom.fuse_cancel _ _ _ _ _ _ q435 q436 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q596 := Oom.fuse_both _ _ _ _ _ _ q595 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q597 := Oom.fuse_neg _ _ _ _ _ _ q596 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q594
                                               have q598 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q446 q585 q597)
                                               have q599 := Oom.fuse_cancel _ _ _ _ _ _ q19 q8 (Int.negSucc 2001) (Int.ofNat 2002) rfl
                                               have q600 := Oom.fuse_cancel _ _ _ _ _ _ q599 q436 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q601 := Oom.fuse_both _ _ _ _ _ _ q600 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q602 := Oom.fuse_pos _ _ _ _ _ _ q601 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q598
                                               have q603 := Oom.fuse_neg _ _ _ _ _ _ q439 rfl rfl rfl false false q602
                                               have q604 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q25 (Oom.dot (Int.ofNat 1) q436 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
                                                 (peak_le q434)) q603
                                               have q605 := Oom.fuse_pos _ _ _ _ _ _ q38 rfl rfl rfl true _ q426 (Oom.FM.Forward.toHolds _ _ q604)
                                               have q606 := Oom.fuse_neg _ _ _ _ _ _ q33 rfl rfl rfl false false q605
                                               have q607 := Oom.fuse_left _ _ _ _ _ _ q402 q6 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q608 := Oom.fuse_both _ _ _ _ _ _ q607 q8 (Int.negSucc 1) (Int.negSucc 999999999999999999) (Int.negSucc 10000000000000000001) rfl
                                               have q609 := Oom.fuse_cancel _ _ _ _ _ _ q608 q10 (Int.negSucc 9) (Int.ofNat 1) rfl
                                               have q610 := Oom.fuse_both _ _ _ _ _ _ q609 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q611 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000002) (Int.ofNat 1)
                                               have q612 := Oom.fuse_both _ _ _ _ _ _ q611 q6 (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                 (Int.negSucc 10000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) rfl
                                               have q613 := Oom.fuse_cancel _ _ _ _ _ _ q612 q8 (Int.negSucc 10000000000000000001) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q614 := Oom.fuse_both _ _ _ _ _ _ q613 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q615 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                 (Int.ofNat 10000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000001)
                                               have q616 := Oom.fuse_cancel _ _ _ _ _ _ q615 q6 (Int.negSucc 10000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                                                 (@Eq.refl ℤ (Int.ofNat 0))
                                               have q617 := @Eq.refl ℤ (Int.negSucc 10000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000)
                                               have q618 := Oom.fuse_both _ _ _ _ _ _ q616 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q617
                                               have q619 := Oom.fuse_pos _ _ _ _ _ _ q618 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q223
                                               have q620 := Oom.fuse_pos _ _ _ _ _ _ q614 rfl rfl rfl true _ q619 q332
                                               have q621 := Oom.fuse_pos _ _ _ _ _ _ q610 rfl rfl rfl true _ q620 q348
                                               have q622 := Oom.fuse_cancel _ _ _ _ _ _ q11 q13 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q623 := Oom.fuse_both _ _ _ _ _ _ q622 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q624 := Oom.fuse_neg _ _ _ _ _ _ q623 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q621
                                               have q625 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q29 q606 q624)
                                               have q626 := Oom.fuse_pos _ _ _ _ _ _ q23 rfl rfl rfl true _ Oom.miss_zero q625
                                               have q627 := Oom.fuse_neg _ _ _ _ _ _ q17 rfl rfl rfl false false q626
                                               have q628 := Oom.fuse_left _ _ _ _ _ _ q18 q6 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q629 := Oom.fuse_left _ _ _ _ _ _ q628 q8 (Int.ofNat 2) (Int.ofNat 2) rfl
                                               have q630 := Oom.fuse_both _ _ _ _ _ _ q629 q10 (Int.ofNat 10) (Int.negSucc 79) (Int.negSucc 69) rfl
                                               have q631 := Oom.fuse_cancel _ _ _ _ _ _ q630 q15 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q632 := Oom.fuse_both _ _ _ _ _ _ q631 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q633 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 70) (Int.ofNat 1)
                                               have q634 := Oom.fuse_left _ _ _ _ _ _ q633 q6 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q635 := Oom.fuse_both _ _ _ _ _ _ q634 q8 (Int.ofNat 2) (Int.negSucc 999999999999999999) (Int.negSucc 69999999999999999997) rfl
                                               have q636 := Oom.fuse_cancel _ _ _ _ _ _ q635 q10 (Int.negSucc 69) (Int.ofNat 1) rfl
                                               have q637 := Oom.fuse_both _ _ _ _ _ _ q636 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q638 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 69999999999999999998)
                                                 (Int.ofNat 69999999999999999997999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                               have q639 := @Eq.refl ℤ (Int.negSucc 69999999999999999997999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998)
                                               have q640 := Oom.fuse_both _ _ _ _ _ _ q638 q6 (Int.ofNat 1) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q639
                                               have q641 := Oom.fuse_cancel _ _ _ _ _ _ q640 q8 (Int.negSucc 69999999999999999997) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q642 := Oom.fuse_both _ _ _ _ _ _ q641 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q643 := Oom.fuse_pos _ _ _ _ _ _ q642 rfl rfl rfl false _ (@Oom.fuse_pos _ _ _ _ _ _ q210 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (@Oom.miss_neg _ _
                                                 (@Eq.refl Bool true)) q223) q332
                                               have q644 := Oom.fuse_pos _ _ _ _ _ _ q637 rfl rfl rfl false _ q643 q348
                                               have q648 := Oom.fuse_right _ _ _ _ _ _ q5 q10 (Int.negSucc 79) (Int.ofNat 80) rfl
                                               have q649 := Oom.fuse_left _ _ _ _ _ _ q648 (Oom.L (rad c)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q650 := Oom.fuse_cancel _ _ _ _ _ _ q649 q15 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q651 := Oom.fuse_both _ _ _ _ _ _ q650 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               let q653 := Oom.L (c.H ^ 8)
                                               have q655 := fun (q652 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (rad c)) (Oom.dot (Int.negSucc 0) q653 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _
                                                 (rad c) (@Eq.refl ℕ (c.H ^ 8))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q653 _ _ _ rfl) q652)
                                               have q656 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.H ^ 8)) _ (@Eq.refl ℕ 8) (@Eq.refl Bool true)
                                               have q657 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 8)
                                               have q658 := Oom.fuse_right _ _ _ _ _ _ q657 q10 (Int.negSucc 79) (Int.ofNat 10) rfl
                                               have q659 := Oom.fuse_left _ _ _ _ _ _ q658 (Oom.L c.H) (Int.negSucc 7) (Int.negSucc 0) rfl
                                               have q660 := Oom.fuse_cancel _ _ _ _ _ _ q659 q653 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q661 := Oom.fuse_both _ _ _ _ _ _ q660 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               let q663 := Oom.L (2 ^ c.dH)
                                               have q665 := fun (q662 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.H) (Oom.dot (Int.negSucc 0) q663 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                                                 (Oom.eq_bwd _ _ (Scale.H_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q663 _ _ _ rfl) q662)
                                               have q666 := Oom.fuse_right _ _ _ _ _ _ q5 q10 (Int.negSucc 9) (Int.ofNat 10) rfl
                                               have q667 := Oom.fuse_left _ _ _ _ _ _ q666 q663 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q668 := Oom.fuse_cancel _ _ _ _ _ _ q667 (Oom.L c.H) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q669 := Oom.fuse_both _ _ _ _ _ _ q668 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q672 := fun (q670 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q148 (Oom.dot (Int.negSucc 0) q164 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Oom.eq_le _ _
                                                 (Oom.eq_bwd _ _ (Scale.dH_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q164 q148 _ _ rfl) q670)
                                               have q673 := Oom.fuse_cancel _ _ _ _ _ _ q18 q10 (Int.ofNat 10) (Int.negSucc 9) rfl
                                               have q674 := Oom.fuse_cancel _ _ _ _ _ _ q673 q164 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q675 := Oom.fuse_both _ _ _ _ _ _ q674 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q676 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ (10 * c.dJ)) _ (@Eq.refl ℕ 10)
                                               have q677 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q164 (Oom.dot (Int.negSucc 9) q10 Oom.dotZ))) q676
                                               have q678 := Oom.fuse_pos _ _ _ _ _ _ q675 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q677
                                               have q679 := Oom.fuse_left _ _ _ _ _ _ q666 q164 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q680 := Oom.fuse_cancel _ _ _ _ _ _ q679 q148 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q681 := Oom.fuse_both _ _ _ _ _ _ q680 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q682 := Oom.fuse_neg _ _ _ _ _ _ q681 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q678
                                               have q683 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q672 q682)
                                               have q684 := Oom.fuse_cancel _ _ _ _ _ _ q673 q148 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q685 := Oom.fuse_both _ _ _ _ _ _ q684 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q686 := Oom.fuse_pos _ _ _ _ _ _ q685 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q683
                                               have q687 := Oom.fuse_left _ _ _ _ _ _ q666 q148 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q688 := Oom.fuse_cancel _ _ _ _ _ _ q687 q663 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q689 := Oom.fuse_both _ _ _ _ _ _ q688 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q690 := Oom.fuse_neg _ _ _ _ _ _ q689 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q686
                                               have q691 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q663 (Oom.dot (Int.negSucc 0) q148 Oom.dotZ)))) _ (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ
                                                 (2 ^ c.dH))) q690
                                               have q692 := Oom.fuse_cancel _ _ _ _ _ _ q673 q663 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q693 := Oom.fuse_both _ _ _ _ _ _ q692 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q694 := Oom.fuse_pos _ _ _ _ _ _ q693 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q691)
                                               have q695 := Oom.fuse_neg _ _ _ _ _ _ q669 rfl rfl rfl false false q694
                                               have q696 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q665 q695)
                                               have q697 := Oom.fuse_cancel _ _ _ _ _ _ q673 (Oom.L c.H) (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q698 := Oom.fuse_both _ _ _ _ _ _ q697 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q699 := Oom.fuse_pos _ _ _ _ _ _ q698 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q696
                                               have q700 := Oom.fuse_neg _ _ _ _ _ _ q661 rfl rfl rfl false false q699
                                               have q701 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q653 (Oom.dot (Int.negSucc 7) (Oom.L c.H) Oom.dotZ)))) _ q656 q700
                                               have q702 := Oom.fuse_cancel _ _ _ _ _ _ q18 q10 (Int.ofNat 80) (Int.negSucc 79) rfl
                                               have q703 := Oom.fuse_cancel _ _ _ _ _ _ q702 q653 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q704 := Oom.fuse_both _ _ _ _ _ _ q703 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q705 := Oom.fuse_pos _ _ _ _ _ _ q704 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q701)
                                               have q706 := Oom.fuse_left _ _ _ _ _ _ q648 q653 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q707 := Oom.fuse_cancel _ _ _ _ _ _ q706 (Oom.L (rad c)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q708 := Oom.fuse_both _ _ _ _ _ _ q707 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q709 := Oom.fuse_neg _ _ _ _ _ _ q708 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q705
                                               have q710 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q655 q709)
                                               have q711 := Oom.fuse_cancel _ _ _ _ _ _ q702 (Oom.L (rad c)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q712 := Oom.fuse_both _ _ _ _ _ _ q711 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q713 := Oom.fuse_pos _ _ _ _ _ _ q712 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q710
                                               have q714 := Oom.fuse_neg _ _ _ _ _ _ q651 rfl rfl rfl false false q713
                                               have q718 := fun (q1 : Nat.le (rad c) q4) => have q647 := (fun (q645 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q15 (Oom.dot (Int.negSucc 0) (Oom.L
                                                 (rad c)) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ q1 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q15 _ _ rfl) q645) :); have q715 := (Oom.FM.Forward.toHolds _ _
                                                 (Oom.FM.Forward.lift1 _ _ q647 q714) :); have q716 := (Oom.fuse_pos _ _ _ _ _ _ q632 rfl rfl rfl false _ q644 q715 :);
                                                 (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q15 (Oom.dot (Int.ofNat 1) q13 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q4 _
                                                    (@Oom.sum_bound _ _ _)) q627 q716 :)
                                               exact Nat.lt_of_not_ge q718)
                                            | (set_option backward.isDefEq.respectTransparency false in
                                               rename_i qi1
                                               have q2 := @Nat.instNeZeroSucc 1
                                               let q3 := ∑ y, score fun k => (r x).w (b, DFunLike.coe (mix t qi1).get (y, k))
                                               have q4 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                               let q5 := Oom.V c.M
                                               have q6 := Oom.fuse_right _ _ _ _ _ _ q4 q5 (Int.ofNat 5) (Int.negSucc 4) rfl
                                               let q7 := Oom.V c.dp
                                               have q8 := Oom.fuse_right _ _ _ _ _ _ q6 q7 (Int.ofNat 2004) (Int.negSucc 2003) rfl
                                               let q9 := Oom.V c.dJ
                                               have q10 := Oom.fuse_right _ _ _ _ _ _ q8 q9 (Int.ofNat 10) (Int.negSucc 9) rfl
                                               let q11 := peak fun y => score fun k => (r x).w (b, DFunLike.coe (mix t qi1).get (y, k))
                                               let q12 := Oom.L (Nat.card (Vec t.h × Vec (lo c)) * q11)
                                               have q13 := Oom.fuse_left _ _ _ _ _ _ q10 q12 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               let q14 := Oom.L q3
                                               have q15 := Oom.fuse_cancel _ _ _ _ _ _ q13 q14 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q16 := Oom.fuse_both _ _ _ _ _ _ q15 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) rfl
                                               have q17 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                               have q18 := Oom.fuse_cancel _ _ _ _ _ _ q17 q5 (Int.negSucc 4) (Int.ofNat 5) rfl
                                               have q19 := Oom.fuse_cancel _ _ _ _ _ _ q18 q7 (Int.negSucc 2003) (Int.ofNat 2004) rfl
                                               have q20 := Oom.fuse_cancel _ _ _ _ _ _ q19 q9 (Int.negSucc 9) (Int.ofNat 10) rfl
                                               have q21 := Oom.fuse_cancel _ _ _ _ _ _ q20 q12 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q22 := Oom.fuse_both _ _ _ _ _ _ q21 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
                                               let q24 := Oom.L q11
                                               let q25 := Oom.L (Nat.card (Vec t.h × Vec (lo c)))
                                               have q28 := fun (q23 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q12 (Oom.dot (Int.ofNat 1) q24 (Oom.dot (Int.ofNat 1) q25 Oom.dotZ))))) (q26 : Oom.Miss false
                                                 (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q12 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ q11 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q12 _ _ _
                                                 (@Oom.Order.step _ _ q25 q24 _ _ rfl) rfl) q23) q26
                                               have q29 := Oom.fuse_left _ _ _ _ _ _ q10 q25 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q30 := Oom.fuse_left _ _ _ _ _ _ q29 q24 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                               have q31 := Oom.fuse_cancel _ _ _ _ _ _ q30 q12 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q32 := Oom.fuse_both _ _ _ _ _ _ q31 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                               have q33 := Oom.fuse_both _ _ _ _ _ _ q18 q7 (Int.negSucc 2003) (Int.ofNat 4004) (Int.ofNat 2000) rfl
                                               have q34 := Oom.fuse_left _ _ _ _ _ _ q33 q9 (Int.negSucc 9) (Int.negSucc 9) rfl
                                               have q35 := Oom.fuse_left _ _ _ _ _ _ q34 q25 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                               have q36 := Oom.fuse_cancel _ _ _ _ _ _ q35 q24 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q37 := Oom.fuse_both _ _ _ _ _ _ q36 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
                                               have q38 := Oom.fuse_cancel _ _ _ _ _ _ q17 q7 (Int.ofNat 2000) (Int.negSucc 1999) rfl
                                               have q39 := Oom.fuse_cancel _ _ _ _ _ _ q38 q9 (Int.negSucc 9) (Int.ofNat 10) rfl
                                               have q40 := Oom.fuse_cancel _ _ _ _ _ _ q39 q25 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q41 := Oom.fuse_both _ _ _ _ _ _ q40 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q42 := Oom.fuse_right _ _ _ _ _ _ q4 q7 (Int.negSucc 1999) (Int.ofNat 2000) rfl
                                               have q43 := Oom.fuse_right _ _ _ _ _ _ q42 q9 (Int.ofNat 10) (Int.negSucc 9) rfl
                                               let q44 := Oom.L (Nat.card (Vec t.h) * Nat.card (Vec (lo c)))
                                               have q45 := Oom.fuse_left _ _ _ _ _ _ q43 q44 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q46 := Oom.fuse_cancel _ _ _ _ _ _ q45 q25 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q47 := Oom.fuse_both _ _ _ _ _ _ q46 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               let q49 := Oom.L (Nat.card (Vec (lo c)))
                                               let q50 := Oom.L (Nat.card (Vec t.h))
                                               have q53 := fun (q48 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q44 (Oom.dot (Int.ofNat 1) q49 (Oom.dot (Int.ofNat 1) q50 Oom.dotZ))))) (q51 : Oom.Miss false
                                                 (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q44 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q44 _ _ _
                                                 (@Oom.Order.step _ _ q50 q49 _ _ rfl) rfl) q48) q51
                                               have q54 := Oom.fuse_left _ _ _ _ _ _ q43 q50 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q55 := Oom.fuse_left _ _ _ _ _ _ q54 q49 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                               have q56 := Oom.fuse_cancel _ _ _ _ _ _ q55 q44 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q57 := Oom.fuse_both _ _ _ _ _ _ q56 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q58 := Oom.fuse_both _ _ _ _ _ _ q17 q7 (Int.ofNat 2000) (Int.negSucc 2019) (Int.negSucc 19) rfl
                                               have q59 := Oom.fuse_cancel _ _ _ _ _ _ q58 q9 (Int.negSucc 9) (Int.ofNat 10) rfl
                                               have q60 := Oom.fuse_left _ _ _ _ _ _ q59 q50 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q61 := Oom.fuse_cancel _ _ _ _ _ _ q60 q49 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q62 := Oom.fuse_both _ _ _ _ _ _ q61 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q63 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (card_vector t.h))
                                               have q64 := Oom.fuse_right _ _ _ _ _ _ q4 q7 (Int.ofNat 20) (Int.negSucc 19) rfl
                                               let q65 := Oom.L (2 ^ t.h)
                                               have q66 := Oom.fuse_left _ _ _ _ _ _ q64 q65 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q67 := Oom.fuse_cancel _ _ _ _ _ _ q66 q50 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q68 := Oom.fuse_both _ _ _ _ _ _ q67 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q69 := Oom.Laws.V_le _ _ (Oom.eq_le (hi c) _ (@Eq.refl ℕ (20 * c.dp)))
                                               have q70 := Oom.fuse_cancel _ _ _ _ _ _ q17 q7 (Int.negSucc 19) (Int.ofNat 20) rfl
                                               let q71 := Oom.V (20 * c.dp)
                                               have q72 := Oom.fuse_cancel _ _ _ _ _ _ q70 q71 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q73 := Oom.fuse_both _ _ _ _ _ _ q72 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q74 := Oom.Laws.V_mul_l_up _ _ _ (@Eq.refl ℕ (20 * c.dp)) _ (@Eq.refl ℕ 20)
                                               have q75 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q71 (Oom.dot (Int.ofNat 20) q7 Oom.dotZ))) q74
                                               have q76 := Oom.fuse_pos _ _ _ _ _ _ q73 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q75
                                               have q77 := Oom.fuse_left _ _ _ _ _ _ q64 q71 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               let q78 := Oom.V (hi c)
                                               have q79 := Oom.fuse_cancel _ _ _ _ _ _ q77 q78 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q80 := Oom.fuse_both _ _ _ _ _ _ q79 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q81 := Oom.fuse_neg _ _ _ _ _ _ q80 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q76
                                               have q82 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q78 (Oom.dot (Int.ofNat 1) q71 Oom.dotZ)))) _ q69 q81
                                               have q83 := Oom.fuse_cancel _ _ _ _ _ _ q70 q78 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q84 := Oom.fuse_both _ _ _ _ _ _ q83 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q85 := Oom.fuse_pos _ _ _ _ _ _ q84 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q82)
                                               have q86 := Oom.fuse_left _ _ _ _ _ _ q64 q78 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q87 := Oom.fuse_cancel _ _ _ _ _ _ q86 (Oom.V f.n) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q88 := Oom.fuse_both _ _ _ _ _ _ q87 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q89 := Oom.fuse_neg _ _ _ _ _ _ q88 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q85
                                               have q90 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V f.n) (Oom.dot (Int.ofNat 1) q78 Oom.dotZ)))) _ (Oom.Laws.V_le _ _
                                                 (@Format.high c f)) q89
                                               have q91 := Oom.fuse_cancel _ _ _ _ _ _ q70 (Oom.V f.n) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q92 := Oom.fuse_both _ _ _ _ _ _ q91 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q93 := Oom.fuse_pos _ _ _ _ _ _ q92 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q90)
                                               have q94 := Oom.fuse_left _ _ _ _ _ _ q64 (Oom.V f.n) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q95 := Oom.fuse_cancel _ _ _ _ _ _ q94 (Oom.V t.h) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q96 := Oom.fuse_both _ _ _ _ _ _ q95 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q97 := Oom.fuse_neg _ _ _ _ _ _ q96 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q93
                                               have q98 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V t.h) (Oom.dot (Int.ofNat 1) (Oom.V f.n) Oom.dotZ)))) _ (Oom.Laws.V_le _ _
                                                 (@high c f t)) q97
                                               have q99 := Oom.fuse_cancel _ _ _ _ _ _ q70 (Oom.V t.h) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q100 := Oom.fuse_both _ _ _ _ _ _ q99 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q101 := Oom.fuse_pos _ _ _ _ _ _ q100 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q98)
                                               have q102 := Oom.fuse_left _ _ _ _ _ _ q64 (Oom.V t.h) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q103 := Oom.fuse_cancel _ _ _ _ _ _ q102 q65 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q104 := Oom.fuse_both _ _ _ _ _ _ q103 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q105 := Oom.fuse_neg _ _ _ _ _ _ q104 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q101
                                               have q106 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q65 (Oom.dot (Int.ofNat 1) (Oom.V t.h) Oom.dotZ)))) _ (Oom.Laws.L_powTwo_up _ _
                                                 (@Eq.refl ℕ (2 ^ t.h))) q105
                                               have q107 := Oom.fuse_cancel _ _ _ _ _ _ q70 q65 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q108 := Oom.fuse_both _ _ _ _ _ _ q107 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q109 := Oom.fuse_pos _ _ _ _ _ _ q108 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q106)
                                               have q110 := Oom.fuse_neg _ _ _ _ _ _ q68 rfl rfl rfl false false q109
                                               have q111 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q50 (Oom.dot (Int.ofNat 1) q65 Oom.dotZ)))) _ q63 q110
                                               have q112 := Oom.fuse_cancel _ _ _ _ _ _ q70 q50 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q113 := Oom.fuse_both _ _ _ _ _ _ q112 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q114 := Oom.fuse_pos _ _ _ _ _ _ q113 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q111)
                                               have q115 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (card_vector (lo c)))
                                               have q116 := Oom.fuse_right _ _ _ _ _ _ q4 q7 (Int.negSucc 2019) (Int.ofNat 2020) rfl
                                               have q117 := Oom.fuse_right _ _ _ _ _ _ q116 q9 (Int.ofNat 10) (Int.negSucc 9) rfl
                                               let q118 := Oom.L (2 ^ lo c)
                                               have q119 := Oom.fuse_left _ _ _ _ _ _ q117 q118 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q120 := Oom.fuse_cancel _ _ _ _ _ _ q119 q49 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q121 := Oom.fuse_both _ _ _ _ _ _ q120 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q122 := Oom.fuse_cancel _ _ _ _ _ _ q17 q7 (Int.ofNat 2020) (Int.negSucc 2019) rfl
                                               have q123 := Oom.fuse_cancel _ _ _ _ _ _ q122 q9 (Int.negSucc 9) (Int.ofNat 10) rfl
                                               have q124 := Oom.fuse_cancel _ _ _ _ _ _ q123 q118 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q125 := Oom.fuse_both _ _ _ _ _ _ q124 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               let q127 := Oom.V (c.dH - hi c - block c)
                                               let q128 := Oom.V (block c)
                                               let q129 := Oom.V (c.dH - hi c)
                                               have q132 := fun (q126 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q127 (Oom.dot (Int.negSucc 0) q128 (Oom.dot (Int.ofNat 1) q129 Oom.dotZ)))))
                                                 (q130 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q127 Oom.dotZ))) => Oom.Laws.V_sub_up _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q127 _ _ _
                                                 (@Oom.Order.step _ _ q129 q128 _ _ rfl) rfl) q126) q130
                                               have q133 := Oom.fuse_left _ _ _ _ _ _ q117 q129 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q134 := Oom.fuse_left _ _ _ _ _ _ q133 q128 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q135 := Oom.fuse_cancel _ _ _ _ _ _ q134 q127 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q136 := Oom.fuse_both _ _ _ _ _ _ q135 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q137 := Oom.fuse_both _ _ _ _ _ _ q17 q7 (Int.ofNat 2020) (Int.negSucc 1999) (Int.ofNat 20) rfl
                                               have q138 := Oom.fuse_left _ _ _ _ _ _ q137 q9 (Int.negSucc 9) (Int.negSucc 9) rfl
                                               have q139 := Oom.fuse_left _ _ _ _ _ _ q138 q129 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q140 := Oom.fuse_cancel _ _ _ _ _ _ q139 q128 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q141 := Oom.fuse_both _ _ _ _ _ _ q140 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q142 := Oom.fuse_cancel _ _ _ _ _ _ q17 q7 (Int.ofNat 20) (Int.negSucc 19) rfl
                                               have q143 := Oom.fuse_cancel _ _ _ _ _ _ q142 q9 (Int.negSucc 9) (Int.ofNat 10) rfl
                                               have q144 := Oom.fuse_cancel _ _ _ _ _ _ q143 q129 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q145 := Oom.fuse_both _ _ _ _ _ _ q144 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               let q147 := Oom.V c.dH
                                               have q150 := fun (q146 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q129 (Oom.dot (Int.negSucc 0) q78 (Oom.dot (Int.ofNat 1) q147 Oom.dotZ)))))
                                                 (q148 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q129 Oom.dotZ))) => Oom.Laws.V_sub_up _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q129 _ _ _
                                                 (@Oom.Order.step _ _ q147 q78 _ _ rfl) rfl) q146) q148
                                               have q151 := Oom.fuse_right _ _ _ _ _ _ q4 q7 (Int.negSucc 19) (Int.ofNat 20) rfl
                                               have q152 := Oom.fuse_right _ _ _ _ _ _ q151 q9 (Int.ofNat 10) (Int.negSucc 9) rfl
                                               have q153 := Oom.fuse_left _ _ _ _ _ _ q152 q147 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q154 := Oom.fuse_left _ _ _ _ _ _ q153 q78 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q155 := Oom.fuse_cancel _ _ _ _ _ _ q154 q129 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q156 := Oom.fuse_both _ _ _ _ _ _ q155 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q157 := Oom.fuse_left _ _ _ _ _ _ q142 q9 (Int.negSucc 9) (Int.negSucc 9) rfl
                                               have q158 := Oom.fuse_left _ _ _ _ _ _ q157 q147 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q159 := Oom.fuse_cancel _ _ _ _ _ _ q158 q78 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q160 := Oom.fuse_both _ _ _ _ _ _ q159 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q161 := Oom.Laws.V_le _ _ (Oom.eq_le _ _ (Scale.dH_eq c))
                                               have q162 := Oom.fuse_right _ _ _ _ _ _ q4 q9 (Int.ofNat 10) (Int.negSucc 9) rfl
                                               let q163 := Oom.V (10 * c.dJ)
                                               have q164 := Oom.fuse_left _ _ _ _ _ _ q162 q163 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q165 := Oom.fuse_cancel _ _ _ _ _ _ q164 q147 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q166 := Oom.fuse_both _ _ _ _ _ _ q165 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q167 := Oom.fuse_cancel _ _ _ _ _ _ q17 q9 (Int.negSucc 9) (Int.ofNat 10) rfl
                                               have q168 := Oom.fuse_cancel _ _ _ _ _ _ q167 q163 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q169 := Oom.fuse_both _ _ _ _ _ _ q168 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q170 := Oom.Laws.V_mul_l_up _ _ _ (@Eq.refl ℕ (10 * c.dJ)) _ (@Eq.refl ℕ 10)
                                               have q171 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q163 (Oom.dot (Int.ofNat 10) q9 Oom.dotZ))) q170
                                               have q172 := Oom.fuse_pos _ _ _ _ _ _ q169 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q171
                                               have q173 := Oom.fuse_neg _ _ _ _ _ _ q166 rfl rfl rfl false false q172
                                               have q174 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q147 (Oom.dot (Int.ofNat 1) q163 Oom.dotZ)))) _ q161 q173
                                               have q175 := Oom.fuse_cancel _ _ _ _ _ _ q167 q147 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q176 := Oom.fuse_both _ _ _ _ _ _ q175 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q177 := Oom.fuse_pos _ _ _ _ _ _ q176 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q174)
                                               have q180 := fun (q178 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q78 (Oom.dot (Int.negSucc 0) q71 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Oom.eq_le _ (hi c) (@Eq.refl ℕ
                                                 (20 * c.dp))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q71 q78 _ _ rfl) q178)
                                               have q181 := Oom.fuse_left _ _ _ _ _ _ q151 q71 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q182 := Oom.fuse_cancel _ _ _ _ _ _ q181 q78 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q183 := Oom.fuse_both _ _ _ _ _ _ q182 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q184 := Oom.fuse_cancel _ _ _ _ _ _ q142 q71 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q185 := Oom.fuse_both _ _ _ _ _ _ q184 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q186 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ (20 * c.dp)) _ (@Eq.refl ℕ 20)
                                               have q187 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q71 (Oom.dot (Int.negSucc 19) q7 Oom.dotZ))) q186
                                               have q188 := Oom.fuse_pos _ _ _ _ _ _ q185 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q187
                                               have q189 := Oom.fuse_neg _ _ _ _ _ _ q183 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q188
                                               have q190 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q180 q189)
                                               have q191 := Oom.fuse_pos _ _ _ _ _ _ q160 rfl rfl rfl true _ q177 q190
                                               have q192 := Oom.fuse_neg _ _ _ _ _ _ q156 rfl rfl rfl false false q191
                                               have q193 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 10)
                                               have q194 := Oom.fuse_right _ _ _ _ _ _ q193 q7 (Int.negSucc 19) (Int.ofNat 2) rfl
                                               have q195 := Oom.fuse_right _ _ _ _ _ _ q194 q9 (Int.ofNat 10) (Int.negSucc 0) rfl
                                               have q196 := Oom.fuse_cancel _ _ _ _ _ _ q195 q129 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q197 := Oom.fuse_both _ _ _ _ _ _ q196 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q198 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 999999999999999998)
                                               have q199 := Oom.fuse_both _ _ _ _ _ _ q198 q7 (Int.ofNat 2) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                               have q200 := Oom.fuse_cancel _ _ _ _ _ _ q199 q9 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q201 := Oom.fuse_both _ _ _ _ _ _ q200 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q202 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                               have q203 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                               have q204 := Oom.fuse_right _ _ _ _ _ _ q202 q5 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q203
                                               have q205 := Oom.fuse_cancel _ _ _ _ _ _ q204 q7 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q206 := Oom.fuse_both _ _ _ _ _ _ q205 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q207 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000)
                                               have q208 := Oom.fuse_cancel _ _ _ _ _ _ q207 q5 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q209 := Oom.fuse_both _ _ _ _ _ _ q208 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                               have q212 := fun (q210 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q5 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                 (Scale.M_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q5 _ _ rfl) q210)
                                               have q213 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                                               have q214 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q213)
                                               have q215 := Oom.fuse_cancel _ _ _ _ _ _ q17 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q216 := Oom.fuse_both _ _ _ _ _ _ q215 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                               have q217 := Oom.fuse_pos _ _ _ _ _ _ q216 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q214
                                               have q218 := Oom.fuse_left _ _ _ _ _ _ q4 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q219 := Oom.fuse_cancel _ _ _ _ _ _ q218 q5 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q220 := Oom.fuse_both _ _ _ _ _ _ q219 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
                                               have q221 := Oom.fuse_neg _ _ _ _ _ _ q220 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q217
                                               have q222 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q212 q221)
                                               have q223 := Oom.fuse_pos _ _ _ _ _ _ q209 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q222
                                               let q225 := Oom.V (shield 1000000000000000000 * c.S)
                                               have q227 := fun (q224 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q7 (Oom.dot (Int.negSucc 0) q225 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dp_lower c)
                                                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q225 q7 _ _ rfl) q224)
                                               have q228 := Oom.fuse_right _ _ _ _ _ _ q4 q5 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                 (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) rfl
                                               have q229 := Oom.fuse_left _ _ _ _ _ _ q228 q225 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q230 := Oom.fuse_cancel _ _ _ _ _ _ q229 q7 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q231 := Oom.fuse_both _ _ _ _ _ _ q230 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q232 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                                               have q233 := Oom.fuse_right _ _ _ _ _ _ q232 q5 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                 (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) rfl
                                               have q234 := Oom.fuse_left _ _ _ _ _ _ q233 (Oom.V c.S) (Int.negSucc 999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
                                               have q235 := Oom.fuse_cancel _ _ _ _ _ _ q234 q225 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q236 := Oom.fuse_both _ _ _ _ _ _ q235 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               let q238 := Oom.V (shield 1000000000000000000 * c.dS)
                                               have q240 := fun (q237 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.S) (Oom.dot (Int.negSucc 0) q238 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.S_lower c)
                                                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q238 _ _ _ rfl) q237)
                                               have q241 := Oom.fuse_right _ _ _ _ _ _ q4 q5 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                 (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) rfl
                                               have q242 := Oom.fuse_left _ _ _ _ _ _ q241 q238 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q243 := Oom.fuse_cancel _ _ _ _ _ _ q242 (Oom.V c.S) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q244 := Oom.fuse_both _ _ _ _ _ _ q243 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q245 := Oom.fuse_right _ _ _ _ _ _ q232 q5 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                 (Int.ofNat 1000000000000000000000000000000000000000000000000000000) rfl
                                               have q246 := Oom.fuse_left _ _ _ _ _ _ q245 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
                                               have q247 := Oom.fuse_cancel _ _ _ _ _ _ q246 q238 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q248 := Oom.fuse_both _ _ _ _ _ _ q247 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               let q250 := Oom.V (shield 1000000000000000000 * c.R)
                                               have q252 := fun (q249 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) q250 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dS_lower c)
                                                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q250 _ _ _ rfl) q249)
                                               have q253 := Oom.fuse_right _ _ _ _ _ _ q4 q5 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) rfl
                                               have q254 := Oom.fuse_left _ _ _ _ _ _ q253 q250 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q255 := Oom.fuse_cancel _ _ _ _ _ _ q254 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q256 := Oom.fuse_both _ _ _ _ _ _ q255 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q257 := Oom.fuse_right _ _ _ _ _ _ q232 q5 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                                               have q258 := Oom.fuse_left _ _ _ _ _ _ q257 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
                                               have q259 := Oom.fuse_cancel _ _ _ _ _ _ q258 q250 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q260 := Oom.fuse_both _ _ _ _ _ _ q259 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               let q262 := Oom.V (shield 1000000000000000000 * c.R0)
                                               have q264 := fun (q261 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) q262 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R_lower c)
                                                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q262 _ _ _ rfl) q261)
                                               have q265 := Oom.fuse_right _ _ _ _ _ _ q4 q5 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                                               have q266 := Oom.fuse_left _ _ _ _ _ _ q265 q262 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q267 := Oom.fuse_cancel _ _ _ _ _ _ q266 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q268 := Oom.fuse_both _ _ _ _ _ _ q267 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q269 := Oom.fuse_right _ _ _ _ _ _ q232 q5 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                               have q270 := Oom.fuse_left _ _ _ _ _ _ q269 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                               have q271 := Oom.fuse_cancel _ _ _ _ _ _ q270 q262 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q272 := Oom.fuse_both _ _ _ _ _ _ q271 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               let q274 := Oom.V (shield 1000000000000000000 * c.M)
                                               have q276 := fun (q273 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) q274 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R0_lower c)
                                                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q274 _ _ _ rfl) q273)
                                               have q277 := Oom.fuse_right _ _ _ _ _ _ q4 q5 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                               have q278 := Oom.fuse_left _ _ _ _ _ _ q277 q274 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q279 := Oom.fuse_cancel _ _ _ _ _ _ q278 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q280 := Oom.fuse_both _ _ _ _ _ _ q279 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q281 := Oom.fuse_cancel _ _ _ _ _ _ q17 q5 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                               have q282 := Oom.fuse_cancel _ _ _ _ _ _ q281 q274 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q283 := Oom.fuse_both _ _ _ _ _ _ q282 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q284 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q274 (Oom.dot (Int.negSucc 999999999999999999) q5 Oom.dotZ)))
                                                 (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                               have q285 := Oom.fuse_pos _ _ _ _ _ _ q283 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q284
                                               have q286 := Oom.fuse_neg _ _ _ _ _ _ q280 rfl rfl rfl false false q285
                                               have q287 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q276 q286)
                                               have q288 := Oom.fuse_cancel _ _ _ _ _ _ q281 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q289 := Oom.fuse_both _ _ _ _ _ _ q288 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q290 := Oom.fuse_pos _ _ _ _ _ _ q289 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q287
                                               have q291 := Oom.fuse_neg _ _ _ _ _ _ q272 rfl rfl rfl false false q290
                                               have q292 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q262 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R0) Oom.dotZ)))) _
                                                 (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q291
                                               have q293 := Oom.fuse_cancel _ _ _ _ _ _ q17 q5 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
                                               have q294 := Oom.fuse_cancel _ _ _ _ _ _ q293 q262 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q295 := Oom.fuse_both _ _ _ _ _ _ q294 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q296 := Oom.fuse_pos _ _ _ _ _ _ q295 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q292)
                                               have q297 := Oom.fuse_neg _ _ _ _ _ _ q268 rfl rfl rfl false false q296
                                               have q298 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q264 q297)
                                               have q299 := Oom.fuse_cancel _ _ _ _ _ _ q293 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q300 := Oom.fuse_both _ _ _ _ _ _ q299 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q301 := Oom.fuse_pos _ _ _ _ _ _ q300 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q298
                                               have q302 := Oom.fuse_neg _ _ _ _ _ _ q260 rfl rfl rfl false false q301
                                               have q303 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q250 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R) Oom.dotZ)))) _
                                                 (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q302
                                               have q304 := Oom.fuse_cancel _ _ _ _ _ _ q17 q5 (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                                               have q305 := Oom.fuse_cancel _ _ _ _ _ _ q304 q250 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q306 := Oom.fuse_both _ _ _ _ _ _ q305 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q307 := Oom.fuse_pos _ _ _ _ _ _ q306 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q303)
                                               have q308 := Oom.fuse_neg _ _ _ _ _ _ q256 rfl rfl rfl false false q307
                                               have q309 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q252 q308)
                                               have q310 := Oom.fuse_cancel _ _ _ _ _ _ q304 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q311 := Oom.fuse_both _ _ _ _ _ _ q310 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q312 := Oom.fuse_pos _ _ _ _ _ _ q311 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q309
                                               have q313 := Oom.fuse_neg _ _ _ _ _ _ q248 rfl rfl rfl false false q312
                                               have q314 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q238 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dS) Oom.dotZ)))) _
                                                 (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q313
                                               have q315 := Oom.fuse_cancel _ _ _ _ _ _ q17 q5 (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                                 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                                               have q316 := Oom.fuse_cancel _ _ _ _ _ _ q315 q238 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q317 := Oom.fuse_both _ _ _ _ _ _ q316 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q318 := Oom.fuse_pos _ _ _ _ _ _ q317 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q314)
                                               have q319 := Oom.fuse_neg _ _ _ _ _ _ q244 rfl rfl rfl false false q318
                                               have q320 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q240 q319)
                                               have q321 := Oom.fuse_cancel _ _ _ _ _ _ q315 (Oom.V c.S) (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q322 := Oom.fuse_both _ _ _ _ _ _ q321 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q323 := Oom.fuse_pos _ _ _ _ _ _ q322 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q320
                                               have q324 := Oom.fuse_neg _ _ _ _ _ _ q236 rfl rfl rfl false false q323
                                               have q325 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q225 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.S) Oom.dotZ)))) _
                                                 (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q324
                                               have q326 := Oom.fuse_cancel _ _ _ _ _ _ q17 q5 (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                                               have q327 := Oom.fuse_cancel _ _ _ _ _ _ q326 q225 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q328 := Oom.fuse_both _ _ _ _ _ _ q327 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q329 := Oom.fuse_pos _ _ _ _ _ _ q328 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q325)
                                               have q330 := Oom.fuse_neg _ _ _ _ _ _ q231 rfl rfl rfl false false q329
                                               have q331 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q227 q330)
                                               have q332 := Oom.fuse_pos _ _ _ _ _ _ q206 rfl rfl rfl true _ q223 q331
                                               let q334 := Oom.V (shield 1000000000000000000 * c.dp)
                                               have q336 := fun (q333 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q9 (Oom.dot (Int.negSucc 0) q334 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dJ_lower c)
                                                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q334 q9 _ _ rfl) q333)
                                               have q337 := Oom.fuse_right _ _ _ _ _ _ q4 q7 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                               have q338 := Oom.fuse_left _ _ _ _ _ _ q337 q334 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q339 := Oom.fuse_cancel _ _ _ _ _ _ q338 q9 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q340 := Oom.fuse_both _ _ _ _ _ _ q339 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q341 := Oom.fuse_cancel _ _ _ _ _ _ q17 q7 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                               have q342 := Oom.fuse_cancel _ _ _ _ _ _ q341 q334 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q343 := Oom.fuse_both _ _ _ _ _ _ q342 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q344 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q334 (Oom.dot (Int.negSucc 999999999999999999) q7 Oom.dotZ)))
                                                 (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                               have q345 := Oom.fuse_pos _ _ _ _ _ _ q343 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q344
                                               have q346 := Oom.fuse_neg _ _ _ _ _ _ q340 rfl rfl rfl false false q345
                                               have q347 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q336 q346)
                                               have q348 := Oom.fuse_pos _ _ _ _ _ _ q201 rfl rfl rfl true _ q332 q347
                                               have q349 := Oom.fuse_neg _ _ _ _ _ _ q197 rfl rfl rfl false false q348
                                               have q350 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q150 q192 q349)
                                               have q351 := Oom.fuse_pos _ _ _ _ _ _ q145 rfl rfl rfl true _ Oom.miss_zero q350
                                               let q353 := Oom.V (shield 2000 * c.dp)
                                               have q354 := Oom.eq_le _ (block c) (@Eq.refl ℕ (shield 2000 * c.dp))
                                               have q356 := fun (q352 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q128 (Oom.dot (Int.negSucc 0) q353 Oom.dotZ)))) => Oom.Laws.V_le _ _ q354
                                                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q353 q128 _ _ rfl) q352)
                                               have q357 := Oom.fuse_cancel _ _ _ _ _ _ q38 q353 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q358 := Oom.fuse_both _ _ _ _ _ _ q357 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q359 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ (shield 2000 * c.dp)) _ (shield_eq 2000)
                                               have q360 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q353 (Oom.dot (Int.negSucc 1999) q7 Oom.dotZ))) q359
                                               have q361 := Oom.fuse_pos _ _ _ _ _ _ q358 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q360
                                               have q362 := Oom.fuse_left _ _ _ _ _ _ q42 q353 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q363 := Oom.fuse_cancel _ _ _ _ _ _ q362 q128 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q364 := Oom.fuse_both _ _ _ _ _ _ q363 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q365 := Oom.fuse_neg _ _ _ _ _ _ q364 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q361
                                               have q366 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q356 q365)
                                               have q367 := Oom.fuse_pos _ _ _ _ _ _ q141 rfl rfl rfl true _ q351 q366
                                               have q368 := Oom.fuse_neg _ _ _ _ _ _ q136 rfl rfl rfl false false q367
                                               have q369 := Oom.fuse_right _ _ _ _ _ _ q193 q7 (Int.negSucc 2019) (Int.ofNat 202) rfl
                                               have q370 := Oom.fuse_right _ _ _ _ _ _ q369 q9 (Int.ofNat 10) (Int.negSucc 0) rfl
                                               have q371 := Oom.fuse_cancel _ _ _ _ _ _ q370 q127 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q372 := Oom.fuse_both _ _ _ _ _ _ q371 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q373 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 999999999999999798)
                                               have q374 := Oom.fuse_both _ _ _ _ _ _ q373 q7 (Int.ofNat 202) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                               have q375 := Oom.fuse_cancel _ _ _ _ _ _ q374 q9 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q376 := Oom.fuse_both _ _ _ _ _ _ q375 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q377 := Oom.fuse_pos _ _ _ _ _ _ q376 rfl rfl rfl true _ q332 q347
                                               have q378 := Oom.fuse_neg _ _ _ _ _ _ q372 rfl rfl rfl false false q377
                                               have q379 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q132 q368 q378)
                                               have q380 := Oom.fuse_cancel _ _ _ _ _ _ q123 q127 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q381 := Oom.fuse_both _ _ _ _ _ _ q380 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q382 := Oom.fuse_pos _ _ _ _ _ _ q381 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q379
                                               have q383 := Oom.fuse_left _ _ _ _ _ _ q117 q127 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q384 := Oom.fuse_cancel _ _ _ _ _ _ q383 (Oom.V (lo c)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q385 := Oom.fuse_both _ _ _ _ _ _ q384 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q386 := Oom.fuse_neg _ _ _ _ _ _ q385 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q382
                                               have q387 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (lo c)) (Oom.dot (Int.ofNat 1) q127 Oom.dotZ)))) _ (@Oom.Laws.V_le _ _
                                                 (@Oom.eq_le _ _ rfl)) q386
                                               have q388 := Oom.fuse_cancel _ _ _ _ _ _ q123 (Oom.V (lo c)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q389 := Oom.fuse_both _ _ _ _ _ _ q388 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q390 := Oom.fuse_pos _ _ _ _ _ _ q389 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q387)
                                               have q391 := Oom.fuse_left _ _ _ _ _ _ q117 (Oom.V (lo c)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q392 := Oom.fuse_cancel _ _ _ _ _ _ q391 q118 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q393 := Oom.fuse_both _ _ _ _ _ _ q392 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q394 := Oom.fuse_neg _ _ _ _ _ _ q393 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q390
                                               have q395 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q118 (Oom.dot (Int.ofNat 1) (Oom.V (lo c)) Oom.dotZ)))) _ (Oom.Laws.L_powTwo_up _ _
                                                 (@Eq.refl ℕ (2 ^ lo c))) q394
                                               have q396 := Oom.fuse_pos _ _ _ _ _ _ q125 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q395)
                                               have q397 := Oom.fuse_neg _ _ _ _ _ _ q121 rfl rfl rfl false false q396
                                               have q398 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q49 (Oom.dot (Int.ofNat 1) q118 Oom.dotZ)))) _ q115 q397
                                               have q399 := Oom.fuse_pos _ _ _ _ _ _ q62 rfl rfl rfl true _ q114 (Oom.FM.Forward.toHolds _ _ q398)
                                               have q400 := Oom.fuse_neg _ _ _ _ _ _ q57 rfl rfl rfl false false q399
                                               have q401 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10) (Int.ofNat 1)
                                               have q402 := Oom.fuse_both _ _ _ _ _ _ q401 q7 (Int.ofNat 2000) (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999997999) rfl
                                               have q403 := Oom.fuse_cancel _ _ _ _ _ _ q402 q9 (Int.negSucc 9) (Int.ofNat 1) rfl
                                               have q404 := Oom.fuse_both _ _ _ _ _ _ q403 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q405 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9999999999999998000) (Int.ofNat 1)
                                               have q406 := Oom.fuse_right _ _ _ _ _ _ q405 q5 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                 (Int.negSucc 9999999999999997999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                                               have q407 := Oom.fuse_cancel _ _ _ _ _ _ q406 q7 (Int.negSucc 9999999999999997999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q408 := Oom.fuse_both _ _ _ _ _ _ q407 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q409 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9999999999999998000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                 (Int.ofNat 9999999999999998000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                               have q410 := Oom.fuse_cancel _ _ _ _ _ _ q409 q5 (Int.negSucc 9999999999999997999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1)
                                                 (@Eq.refl ℤ (Int.ofNat 0))
                                               have q411 := @Eq.refl ℤ (Int.negSucc 9999999999999998000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                               have q412 := Oom.fuse_both _ _ _ _ _ _ q410 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q411
                                               have q413 := Oom.fuse_pos _ _ _ _ _ _ q412 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q222
                                               have q414 := Oom.fuse_pos _ _ _ _ _ _ q408 rfl rfl rfl true _ q413 q331
                                               have q415 := Oom.fuse_pos _ _ _ _ _ _ q404 rfl rfl rfl true _ q414 q347
                                               have q416 := Oom.fuse_cancel _ _ _ _ _ _ q43 q44 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q417 := Oom.fuse_both _ _ _ _ _ _ q416 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q418 := Oom.fuse_neg _ _ _ _ _ _ q417 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q415
                                               have q419 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q53 q400 q418)
                                               have q420 := Oom.fuse_cancel _ _ _ _ _ _ q39 q44 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q421 := Oom.fuse_both _ _ _ _ _ _ q420 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q422 := Oom.fuse_pos _ _ _ _ _ _ q421 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q419
                                               have q423 := Oom.fuse_neg _ _ _ _ _ _ q47 rfl rfl rfl false false q422
                                               have q424 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q25 (Oom.dot (Int.ofNat 1) q44 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _
                                                 (@Nat.card_prod _ _))) q423
                                               have q425 := Oom.fuse_pos _ _ _ _ _ _ q41 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q424)
                                               have q427 := fun (q426 : Vec t.h × Vec (lo c)) => Nat.le_trans (g qi1 q426) (@Nat.le_refl _)
                                               have q428 := Oom.fuse_right _ _ _ _ _ _ q6 q7 (Int.ofNat 4004) (Int.negSucc 4003) rfl
                                               let q429 := Fintype.card (Option (f.D.ty × Bool))
                                               let q430 := 2 ^ t.k
                                               let q431 := Format.loadCap f
                                               let q432 := (q430 * q431) ^ 2
                                               let q433 := q430 * q432
                                               let q434 := (t.k + 1) * q433
                                               let q435 := Oom.L (q429 * q434)
                                               have q436 := Oom.fuse_left _ _ _ _ _ _ q428 q435 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q437 := Oom.fuse_cancel _ _ _ _ _ _ q436 q24 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q438 := Oom.fuse_both _ _ _ _ _ _ q437 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                               let q440 := Oom.L q434
                                               let q441 := Oom.L q429
                                               have q444 := fun (q439 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q435 (Oom.dot (Int.ofNat 1) q440 (Oom.dot (Int.ofNat 1) q441 Oom.dotZ)))))
                                                 (q442 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q435 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q429 q434 _ rfl) (@Oom.Order.restore _ _ _ _
                                                 (@Oom.Order.ins _ q435 _ _ _ (@Oom.Order.step _ _ q441 q440 _ _ rfl) rfl) q439) q442
                                               have q445 := Oom.fuse_left _ _ _ _ _ _ q428 q441 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q446 := Oom.fuse_left _ _ _ _ _ _ q445 q440 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                               have q447 := Oom.fuse_cancel _ _ _ _ _ _ q446 q435 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q448 := Oom.fuse_both _ _ _ _ _ _ q447 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                               have q449 := Oom.fuse_both _ _ _ _ _ _ q17 q5 (Int.negSucc 4) (Int.ofNat 4) (Int.negSucc 0) rfl
                                               have q450 := Oom.fuse_cancel _ _ _ _ _ _ q449 q7 (Int.negSucc 4003) (Int.ofNat 4004) rfl
                                               have q451 := Oom.fuse_left _ _ _ _ _ _ q450 q441 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q452 := Oom.fuse_cancel _ _ _ _ _ _ q451 q440 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q453 := Oom.fuse_both _ _ _ _ _ _ q452 Oom.dotU (Int.negSucc 2) (Int.ofNat 1) (Int.negSucc 1) rfl
                                               have q454 := @Oom.fcard (Option (f.D.ty × Bool)) instFintypeOption
                                               have q455 := Oom.fuse_right _ _ _ _ _ _ q4 q5 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               let q456 := Oom.L (Nat.card (Option (f.D.ty × Bool)))
                                               have q457 := Oom.fuse_left _ _ _ _ _ _ q455 q456 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q458 := Oom.fuse_cancel _ _ _ _ _ _ q457 q441 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q459 := Oom.fuse_both _ _ _ _ _ _ q458 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                               have q460 := @Finite.instProd _ _ (@Finite.of_fintype f.D.ty f.D.fin) Bool.instFinite
                                               have q461 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@Finite.card_option _ q460))
                                               let q462 := Nat.card (f.D.ty × Bool)
                                               have q463 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q462 + 1)))
                                               have q464 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_prod f.D.ty Bool))
                                               let q466 := Oom.L (Nat.card f.D.ty * Nat.card Bool)
                                               let q467 := Oom.L (Nat.card f.D.ty)
                                               have q469 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (Nat.card f.D.ty * Nat.card Bool))
                                               have q471 := fun (q465 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q466 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card Bool)) (Oom.dot (Int.ofNat 1) q467 Oom.dotZ)))))
                                                 (q468 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q466 Oom.dotZ))) => And.left q469 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q466 _ _ _
                                                 (@Oom.Order.step _ _ q467 _ _ _ rfl) rfl) q465) q468
                                               have q472 := Oom.fuse_left _ _ _ _ _ _ q455 q467 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q473 := Oom.fuse_left _ _ _ _ _ _ q472 (Oom.L (Nat.card Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q474 := Oom.fuse_cancel _ _ _ _ _ _ q473 q466 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q475 := Oom.fuse_both _ _ _ _ _ _ q474 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q476 := Oom.fuse_left _ _ _ _ _ _ q17 q5 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q477 := Oom.fuse_left _ _ _ _ _ _ q476 q467 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q478 := Oom.fuse_cancel _ _ _ _ _ _ q477 (Oom.L (Nat.card Bool)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q479 := Oom.fuse_both _ _ _ _ _ _ q478 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q480 := Oom.fuse_cancel _ _ _ _ _ _ q17 q5 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               let q481 := Oom.L (2 ^ c.M)
                                               have q482 := Oom.fuse_cancel _ _ _ _ _ _ q480 q481 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q483 := Oom.fuse_both _ _ _ _ _ _ q482 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q484 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q481 (Oom.dot (Int.ofNat 1) q5 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.M)))
                                               have q485 := Oom.fuse_pos _ _ _ _ _ _ q483 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q484
                                               have q486 := Oom.fuse_left _ _ _ _ _ _ q455 q481 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               let q487 := Oom.L c.M
                                               have q488 := Oom.fuse_cancel _ _ _ _ _ _ q486 q487 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q489 := Oom.fuse_both _ _ _ _ _ _ q488 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q490 := Oom.fuse_neg _ _ _ _ _ _ q489 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q485
                                               have q491 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q487 (Oom.dot (Int.ofNat 1) q481 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
                                                 (Scale.M_upper c)) q490
                                               have q492 := Oom.fuse_cancel _ _ _ _ _ _ q480 q487 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q493 := Oom.fuse_both _ _ _ _ _ _ q492 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q494 := Oom.fuse_pos _ _ _ _ _ _ q493 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q491)
                                               have q495 := Oom.fuse_left _ _ _ _ _ _ q455 q487 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q496 := Oom.fuse_cancel _ _ _ _ _ _ q495 q467 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q497 := Oom.fuse_both _ _ _ _ _ _ q496 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q498 := Oom.fuse_neg _ _ _ _ _ _ q497 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q494
                                               have q499 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q467 (Oom.dot (Int.ofNat 1) q487 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
                                                 (@Format.dirs c f)) q498
                                               have q500 := Oom.fuse_cancel _ _ _ _ _ _ q480 q467 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q501 := Oom.fuse_both _ _ _ _ _ _ q500 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q502 := Oom.fuse_pos _ _ _ _ _ _ q501 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q499)
                                               have q503 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ Oom.card_bool)
                                               have q504 := Oom.fuse_left _ _ _ _ _ _ q4 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q505 := Oom.fuse_cancel _ _ _ _ _ _ q504 (Oom.L (Nat.card Bool)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q506 := Oom.fuse_both _ _ _ _ _ _ q505 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q507 := Oom.fuse_cancel _ _ _ _ _ _ q17 (Oom.L 2) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q508 := Oom.fuse_both _ _ _ _ _ _ q507 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                               have q509 := Oom.fuse_pos _ _ _ _ _ _ q508 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 2 rfl 1 (@Eq.refl Bool true)))
                                               have q510 := Oom.fuse_neg _ _ _ _ _ _ q506 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q509
                                               have q511 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card Bool)) (Oom.dot (Int.ofNat 1) (Oom.L 2) Oom.dotZ)))) _ q503 q510
                                               have q512 := Oom.fuse_pos _ _ _ _ _ _ q479 rfl rfl rfl true _ q502 (Oom.FM.Forward.toHolds _ _ q511)
                                               have q513 := Oom.fuse_neg _ _ _ _ _ _ q475 rfl rfl rfl false false q512
                                               have q514 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000002)
                                               have q515 := Oom.fuse_cancel _ _ _ _ _ _ q514 q5 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q516 := Oom.fuse_both _ _ _ _ _ _ q515 Oom.dotU (Int.negSucc 1) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                               have q517 := Oom.fuse_pos _ _ _ _ _ _ q516 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q222
                                               have q518 := Oom.fuse_cancel _ _ _ _ _ _ q455 q466 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q519 := Oom.fuse_both _ _ _ _ _ _ q518 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 1) rfl
                                               have q520 := Oom.fuse_neg _ _ _ _ _ _ q519 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q517
                                               have q521 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q471 q513 q520)
                                               have q522 := Oom.fuse_cancel _ _ _ _ _ _ q480 q466 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q523 := Oom.fuse_both _ _ _ _ _ _ q522 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                               have q524 := Oom.fuse_pos _ _ _ _ _ _ q523 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q521
                                               have q525 := Oom.fuse_left _ _ _ _ _ _ q455 q466 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               let q526 := Oom.L q462
                                               have q527 := Oom.fuse_cancel _ _ _ _ _ _ q525 q526 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q528 := Oom.fuse_both _ _ _ _ _ _ q527 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q529 := Oom.fuse_neg _ _ _ _ _ _ q528 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q524
                                               have q530 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q526 (Oom.dot (Int.ofNat 1) q466 Oom.dotZ)))) _ q464 q529
                                               have q531 := Oom.fuse_cancel _ _ _ _ _ _ q480 q526 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q532 := Oom.fuse_both _ _ _ _ _ _ q531 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                               have q533 := Oom.fuse_pos _ _ _ _ _ _ q532 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q530)
                                               have q534 := Oom.fuse_left _ _ _ _ _ _ q455 q526 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               let q535 := Oom.L (q462 + 1)
                                               have q536 := Oom.fuse_cancel _ _ _ _ _ _ q534 q535 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q537 := Oom.fuse_both _ _ _ _ _ _ q536 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q538 := Oom.fuse_neg _ _ _ _ _ _ q537 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q533
                                               have q539 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000001)
                                               have q540 := Oom.fuse_cancel _ _ _ _ _ _ q539 q5 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q541 := Oom.fuse_both _ _ _ _ _ _ q540 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                               have q542 := Oom.fuse_pos _ _ _ _ _ _ q541 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q222
                                               have q543 := Oom.fuse_cancel _ _ _ _ _ _ q476 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q544 := Oom.fuse_both _ _ _ _ _ _ q543 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                               have q545 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true)
                                               have q546 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) q545
                                               have q547 := Oom.fuse_pos _ _ _ _ _ _ q544 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q542 q546
                                               have q548 := Oom.fuse_left _ _ _ _ _ _ q455 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q549 := Oom.fuse_cancel _ _ _ _ _ _ q548 q535 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q550 := Oom.fuse_both _ _ _ _ _ _ q549 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q551 := Oom.fuse_neg _ _ _ _ _ _ q550 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q547
                                               have q552 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q535 (Oom.dot (Int.ofNat 1) q526 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                 (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q535 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ q463 q538 q551
                                               have q553 := Oom.fuse_cancel _ _ _ _ _ _ q480 q535 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q554 := Oom.fuse_both _ _ _ _ _ _ q553 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                                               have q555 := Oom.fuse_pos _ _ _ _ _ _ q554 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q552)
                                               have q556 := Oom.fuse_left _ _ _ _ _ _ q455 q535 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q557 := Oom.fuse_cancel _ _ _ _ _ _ q556 q456 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q558 := Oom.fuse_both _ _ _ _ _ _ q557 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                               have q559 := Oom.fuse_neg _ _ _ _ _ _ q558 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q555
                                               have q560 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q456 (Oom.dot (Int.ofNat 1) q535 Oom.dotZ)))) _ q461 q559
                                               have q561 := Oom.fuse_cancel _ _ _ _ _ _ q480 q456 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q562 := Oom.fuse_both _ _ _ _ _ _ q561 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                                               have q563 := Oom.fuse_pos _ _ _ _ _ _ q562 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q560)
                                               have q564 := Oom.fuse_neg _ _ _ _ _ _ q459 rfl rfl rfl false false q563
                                               have q565 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q441 (Oom.dot (Int.ofNat 1) q456 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
                                                 (Oom.eq_le _ _ q454)) q564
                                               have q566 := Oom.fuse_cancel _ _ _ _ _ _ q480 q441 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q567 := Oom.fuse_both _ _ _ _ _ _ q566 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                                               have q568 := Oom.fuse_pos _ _ _ _ _ _ q567 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q565)
                                               let q570 := Oom.L q433
                                               let q571 := Oom.L (t.k + 1)
                                               have q574 := fun (q569 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q440 (Oom.dot (Int.ofNat 1) q570 (Oom.dot (Int.ofNat 1) q571 Oom.dotZ)))))
                                                 (q572 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q440 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q434)) (@Oom.Order.restore _ _ _ _
                                                 (@Oom.Order.ins _ q440 _ _ _ (@Oom.Order.step _ _ q571 q570 _ _ rfl) rfl) q569) q572
                                               have q575 := Oom.fuse_right _ _ _ _ _ _ q4 q5 (Int.ofNat 4) (Int.negSucc 3) rfl
                                               have q576 := Oom.fuse_right _ _ _ _ _ _ q575 q7 (Int.ofNat 4004) (Int.negSucc 4003) rfl
                                               have q577 := Oom.fuse_left _ _ _ _ _ _ q576 q571 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q578 := Oom.fuse_left _ _ _ _ _ _ q577 q570 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                               have q579 := Oom.fuse_cancel _ _ _ _ _ _ q578 q440 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q580 := Oom.fuse_both _ _ _ _ _ _ q579 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q581 := Oom.fuse_both _ _ _ _ _ _ q17 q5 (Int.negSucc 3) (Int.ofNat 3) (Int.negSucc 0) rfl
                                               have q582 := Oom.fuse_cancel _ _ _ _ _ _ q581 q7 (Int.negSucc 4003) (Int.ofNat 4004) rfl
                                               have q583 := Oom.fuse_left _ _ _ _ _ _ q582 q571 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q584 := Oom.fuse_cancel _ _ _ _ _ _ q583 q570 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q585 := Oom.fuse_both _ _ _ _ _ _ q584 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                               have q586 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (t.k + 1)))
                                               have q587 := Oom.fuse_cancel _ _ _ _ _ _ q495 (Oom.L t.τ) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q588 := Oom.fuse_both _ _ _ _ _ _ q587 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q589 := Oom.fuse_neg _ _ _ _ _ _ q588 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q494
                                               have q590 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L t.τ) (Oom.dot (Int.ofNat 1) q487 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
                                                 (@small c f t)) q589
                                               have q591 := Oom.fuse_cancel _ _ _ _ _ _ q480 (Oom.L t.τ) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q592 := Oom.fuse_both _ _ _ _ _ _ q591 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q593 := Oom.fuse_pos _ _ _ _ _ _ q592 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q590)
                                               have q594 := Oom.fuse_left _ _ _ _ _ _ q455 (Oom.L t.τ) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q595 := Oom.fuse_cancel _ _ _ _ _ _ q594 (Oom.L t.k) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q596 := Oom.fuse_both _ _ _ _ _ _ q595 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q597 := Oom.fuse_neg _ _ _ _ _ _ q596 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q593
                                               have q598 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L t.k) (Oom.dot (Int.ofNat 1) (Oom.L t.τ) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
                                                 (@k_le c f t)) q597
                                               have q599 := Oom.fuse_cancel _ _ _ _ _ _ q480 (Oom.L t.k) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q600 := Oom.fuse_both _ _ _ _ _ _ q599 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q601 := Oom.fuse_pos _ _ _ _ _ _ q600 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q598)
                                               have q602 := Oom.fuse_left _ _ _ _ _ _ q455 (Oom.L t.k) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q603 := Oom.fuse_cancel _ _ _ _ _ _ q602 q571 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q604 := Oom.fuse_both _ _ _ _ _ _ q603 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q605 := Oom.fuse_neg _ _ _ _ _ _ q604 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q601
                                               have q606 := Oom.fuse_cancel _ _ _ _ _ _ q548 q571 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q607 := Oom.fuse_both _ _ _ _ _ _ q606 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q608 := Oom.fuse_both _ _ _ _ _ _ q543 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q609 := Oom.fuse_pos _ _ _ _ _ _ q608 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q223 q546
                                               have q610 := Oom.fuse_neg _ _ _ _ _ _ q607 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q609
                                               have q611 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q571 (Oom.dot (Int.ofNat 1) (Oom.L t.k) Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                 (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q571 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ q586 q605 q610
                                               have q612 := Oom.fuse_cancel _ _ _ _ _ _ q480 q571 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q613 := Oom.fuse_both _ _ _ _ _ _ q612 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                               have q614 := Oom.fuse_pos _ _ _ _ _ _ q613 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q611)
                                               let q616 := Oom.L q432
                                               let q617 := Oom.L q430
                                               let q618 := Oom.dot (Int.ofNat 1) q617 Oom.dotZ
                                               have q621 := fun (q615 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q570 (Oom.dot (Int.ofNat 1) q616 q618)))) (q619 : Oom.Miss false (Oom.dot
                                                 (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q570 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q433)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q570 _ _ _
                                                 (@Oom.Order.step _ _ q617 q616 _ q618 rfl) rfl) q615) q619
                                               have q622 := Oom.fuse_right _ _ _ _ _ _ q4 q5 (Int.ofNat 3) (Int.negSucc 2) rfl
                                               have q623 := Oom.fuse_right _ _ _ _ _ _ q622 q7 (Int.ofNat 4004) (Int.negSucc 4003) rfl
                                               have q624 := Oom.fuse_left _ _ _ _ _ _ q623 q617 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q625 := Oom.fuse_left _ _ _ _ _ _ q624 q616 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                               have q626 := Oom.fuse_cancel _ _ _ _ _ _ q625 q570 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q627 := Oom.fuse_both _ _ _ _ _ _ q626 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q628 := Oom.fuse_both _ _ _ _ _ _ q17 q5 (Int.negSucc 2) (Int.ofNat 2) (Int.negSucc 0) rfl
                                               have q629 := Oom.fuse_cancel _ _ _ _ _ _ q628 q7 (Int.negSucc 4003) (Int.ofNat 4004) rfl
                                               have q630 := Oom.fuse_left _ _ _ _ _ _ q629 q617 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q631 := Oom.fuse_cancel _ _ _ _ _ _ q630 q616 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q632 := Oom.fuse_both _ _ _ _ _ _ q631 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q633 := Oom.fuse_cancel _ _ _ _ _ _ q594 q617 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q634 := Oom.fuse_both _ _ _ _ _ _ q633 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q635 := Oom.fuse_neg _ _ _ _ _ _ q634 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q593
                                               have q636 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q617 (Oom.dot (Int.ofNat 1) (Oom.L t.τ) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
                                                 (@pack c f t)) q635
                                               have q637 := Oom.fuse_cancel _ _ _ _ _ _ q480 q617 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q638 := Oom.fuse_both _ _ _ _ _ _ q637 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q639 := Oom.fuse_pos _ _ _ _ _ _ q638 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q636)
                                               have q640 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2)
                                               have q641 := Oom.fuse_right _ _ _ _ _ _ q640 q5 (Int.ofNat 2) (Int.negSucc 0) rfl
                                               have q642 := Oom.fuse_right _ _ _ _ _ _ q641 q7 (Int.ofNat 4004) (Int.negSucc 2001) rfl
                                               let q643 := Oom.L (q430 * q431)
                                               have q644 := Oom.fuse_left _ _ _ _ _ _ q642 q643 (Int.ofNat 2) (Int.ofNat 1) rfl
                                               have q645 := Oom.fuse_cancel _ _ _ _ _ _ q644 q616 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q646 := Oom.fuse_both _ _ _ _ _ _ q645 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               let q648 := Oom.L q431
                                               have q651 := fun (q647 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q643 (Oom.dot (Int.ofNat 1) q648 q618)))) (q649 : Oom.Miss false (Oom.dot
                                                 (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q643 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q430 q431 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q643 _ _ _
                                                 (@Oom.Order.step _ _ q617 q648 _ q618 rfl) rfl) q647) q649
                                               have q652 := Oom.fuse_right _ _ _ _ _ _ q455 q7 (Int.ofNat 2002) (Int.negSucc 2001) rfl
                                               have q653 := Oom.fuse_left _ _ _ _ _ _ q652 q617 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q654 := Oom.fuse_left _ _ _ _ _ _ q653 q648 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                               have q655 := Oom.fuse_cancel _ _ _ _ _ _ q654 q643 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q656 := Oom.fuse_both _ _ _ _ _ _ q655 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q657 := Oom.fuse_cancel _ _ _ _ _ _ q476 q7 (Int.negSucc 2001) (Int.ofNat 2002) rfl
                                               have q658 := Oom.fuse_left _ _ _ _ _ _ q657 q617 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q659 := Oom.fuse_cancel _ _ _ _ _ _ q658 q648 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q660 := Oom.fuse_both _ _ _ _ _ _ q659 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q661 := Oom.fuse_right _ _ _ _ _ _ q4 q7 (Int.ofNat 2002) (Int.negSucc 2001) rfl
                                               let q662 := c.p ^ shield 2001
                                               let q663 := Oom.L (f.progress * q662)
                                               have q664 := Oom.fuse_left _ _ _ _ _ _ q661 q663 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q665 := Oom.fuse_cancel _ _ _ _ _ _ q664 q648 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q666 := Oom.fuse_both _ _ _ _ _ _ q665 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               let q668 := Oom.L q662
                                               let q669 := Oom.L f.progress
                                               have q672 := fun (q667 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q663 (Oom.dot (Int.ofNat 1) q668 (Oom.dot (Int.ofNat 1) q669 Oom.dotZ)))))
                                                 (q670 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q663 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ q662 _ rfl) (@Oom.Order.restore _ _ _ _
                                                 (@Oom.Order.ins _ q663 _ _ _ (@Oom.Order.step _ _ q669 q668 _ _ rfl) rfl) q667) q670
                                               have q673 := Oom.fuse_left _ _ _ _ _ _ q661 q669 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q674 := Oom.fuse_left _ _ _ _ _ _ q673 q668 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q675 := Oom.fuse_cancel _ _ _ _ _ _ q674 q663 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q676 := Oom.fuse_both _ _ _ _ _ _ q675 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q677 := Oom.fuse_both _ _ _ _ _ _ q17 q7 (Int.negSucc 2001) (Int.ofNat 2001) (Int.negSucc 0) rfl
                                               have q678 := Oom.fuse_left _ _ _ _ _ _ q677 q669 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q679 := Oom.fuse_cancel _ _ _ _ _ _ q678 q668 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q680 := Oom.fuse_both _ _ _ _ _ _ q679 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q681 := Oom.fuse_right _ _ _ _ _ _ q4 q7 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               let q682 := Oom.L c.p
                                               have q683 := Oom.fuse_left _ _ _ _ _ _ q681 q682 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q684 := Oom.fuse_cancel _ _ _ _ _ _ q683 q669 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q685 := Oom.fuse_both _ _ _ _ _ _ q684 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q686 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.p_eq c))
                                               have q687 := Oom.fuse_cancel _ _ _ _ _ _ q17 q7 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               let q688 := Oom.L (2 ^ c.dp)
                                               have q689 := Oom.fuse_cancel _ _ _ _ _ _ q687 q688 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q690 := Oom.fuse_both _ _ _ _ _ _ q689 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q691 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q688 (Oom.dot (Int.ofNat 1) q7 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dp)))
                                               have q692 := Oom.fuse_pos _ _ _ _ _ _ q690 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q691
                                               have q693 := Oom.fuse_left _ _ _ _ _ _ q681 q688 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q694 := Oom.fuse_cancel _ _ _ _ _ _ q693 q682 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q695 := Oom.fuse_both _ _ _ _ _ _ q694 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q696 := Oom.fuse_neg _ _ _ _ _ _ q695 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q692
                                               have q697 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q682 (Oom.dot (Int.ofNat 1) q688 Oom.dotZ)))) _ q686 q696
                                               have q698 := Oom.fuse_cancel _ _ _ _ _ _ q687 q682 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q699 := Oom.fuse_both _ _ _ _ _ _ q698 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q700 := Oom.fuse_pos _ _ _ _ _ _ q699 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q697)
                                               have q701 := Oom.fuse_neg _ _ _ _ _ _ q685 rfl rfl rfl false false q700
                                               have q702 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q669 (Oom.dot (Int.ofNat 1) q682 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
                                                 (@Format.early c f)) q701
                                               have q703 := Oom.fuse_cancel _ _ _ _ _ _ q687 q669 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q704 := Oom.fuse_both _ _ _ _ _ _ q703 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q705 := Oom.fuse_pos _ _ _ _ _ _ q704 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q702)
                                               have q706 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ q662) _ (shield_eq 2001) (@Eq.refl Bool true)
                                               have q707 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2001)
                                               have q708 := Oom.fuse_right _ _ _ _ _ _ q707 q7 (Int.ofNat 2001) (Int.negSucc 0) rfl
                                               have q709 := Oom.fuse_left _ _ _ _ _ _ q708 q682 (Int.ofNat 2001) (Int.ofNat 1) rfl
                                               have q710 := Oom.fuse_cancel _ _ _ _ _ _ q709 q668 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q711 := Oom.fuse_both _ _ _ _ _ _ q710 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q712 := Oom.fuse_neg _ _ _ _ _ _ q711 rfl rfl rfl false false q700
                                               have q713 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2001) (Int.ofNat 1)
                                               have q714 := Oom.fuse_right _ _ _ _ _ _ q713 q5 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                 (Int.negSucc 2000999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                                               have q715 := Oom.fuse_cancel _ _ _ _ _ _ q714 q7 (Int.negSucc 2000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q716 := Oom.fuse_both _ _ _ _ _ _ q715 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q717 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                 (Int.ofNat 2001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                               have q718 := Oom.fuse_cancel _ _ _ _ _ _ q717 q5 (Int.negSucc 2000999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ
                                                 (Int.ofNat 0))
                                               have q719 := @Eq.refl ℤ (Int.negSucc 2001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                               have q720 := Oom.fuse_both _ _ _ _ _ _ q718 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q719
                                               have q721 := Oom.fuse_pos _ _ _ _ _ _ q720 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q222
                                               have q722 := Oom.fuse_pos _ _ _ _ _ _ q716 rfl rfl rfl true _ q721 q331
                                               have q723 := Oom.fuse_right _ _ _ _ _ _ q4 q7 (Int.ofNat 2001) (Int.negSucc 2000) rfl
                                               have q724 := Oom.fuse_cancel _ _ _ _ _ _ q723 q668 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q725 := Oom.fuse_both _ _ _ _ _ _ q724 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                               have q726 := Oom.fuse_neg _ _ _ _ _ _ q725 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q722
                                               have q727 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q668 (Oom.dot (Int.ofNat 2001) q682 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                 (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q668 Oom.dotZ))) _ q706 q712 q726
                                               have q728 := Oom.fuse_pos _ _ _ _ _ _ q680 rfl rfl rfl true _ q705 (Oom.FM.Forward.toHolds _ _ q727)
                                               have q729 := Oom.fuse_neg _ _ _ _ _ _ q676 rfl rfl rfl false false q728
                                               have q730 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2002) (Int.ofNat 1)
                                               have q731 := Oom.fuse_right _ _ _ _ _ _ q730 q5 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                 (Int.negSucc 2001999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                                               have q732 := Oom.fuse_cancel _ _ _ _ _ _ q731 q7 (Int.negSucc 2001) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q733 := Oom.fuse_both _ _ _ _ _ _ q732 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q734 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                 (Int.ofNat 2002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                               have q735 := Oom.fuse_cancel _ _ _ _ _ _ q734 q5 (Int.negSucc 2001999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ
                                                 (Int.ofNat 0))
                                               have q736 := @Eq.refl ℤ (Int.negSucc 2002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                               have q737 := Oom.fuse_both _ _ _ _ _ _ q735 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q736
                                               have q738 := Oom.fuse_pos _ _ _ _ _ _ q737 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q222
                                               have q739 := Oom.fuse_pos _ _ _ _ _ _ q733 rfl rfl rfl true _ q738 q331
                                               have q740 := Oom.fuse_cancel _ _ _ _ _ _ q661 q663 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q741 := Oom.fuse_both _ _ _ _ _ _ q740 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                               have q742 := Oom.fuse_neg _ _ _ _ _ _ q741 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q739
                                               have q743 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q672 q729 q742)
                                               have q744 := Oom.fuse_cancel _ _ _ _ _ _ q17 q7 (Int.negSucc 2001) (Int.ofNat 2002) rfl
                                               have q745 := Oom.fuse_cancel _ _ _ _ _ _ q744 q663 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q746 := Oom.fuse_both _ _ _ _ _ _ q745 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q747 := Oom.fuse_pos _ _ _ _ _ _ q746 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q743
                                               have q748 := Oom.fuse_neg _ _ _ _ _ _ q666 rfl rfl rfl false false q747
                                               have q749 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q648 (Oom.dot (Int.ofNat 1) q663 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q431 _
                                                 (@Oom.eq_le q431 _ rfl)) q748
                                               have q750 := Oom.fuse_pos _ _ _ _ _ _ q660 rfl rfl rfl true _ q639 (Oom.FM.Forward.toHolds _ _ q749)
                                               have q751 := Oom.fuse_neg _ _ _ _ _ _ q656 rfl rfl rfl false false q750
                                               have q752 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                 (Int.ofNat 2002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000001)
                                               have q753 := Oom.fuse_cancel _ _ _ _ _ _ q752 q5 (Int.negSucc 2002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ
                                                 (Int.ofNat 0))
                                               have q754 := @Eq.refl ℤ (Int.negSucc 2002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000)
                                               have q755 := Oom.fuse_both _ _ _ _ _ _ q753 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q754
                                               have q756 := Oom.fuse_pos _ _ _ _ _ _ q755 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q222
                                               have q757 := Oom.fuse_both _ _ _ _ _ _ q730 q5 (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                 (Int.negSucc 2002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) rfl
                                               have q758 := Oom.fuse_cancel _ _ _ _ _ _ q757 q7 (Int.negSucc 2001) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q759 := Oom.fuse_both _ _ _ _ _ _ q758 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q760 := Oom.fuse_pos _ _ _ _ _ _ q759 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q756 q331
                                               have q761 := Oom.fuse_cancel _ _ _ _ _ _ q652 q643 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q762 := Oom.fuse_both _ _ _ _ _ _ q761 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q763 := Oom.fuse_neg _ _ _ _ _ _ q762 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q760
                                               have q764 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q651 q751 q763)
                                               have q765 := Oom.fuse_cancel _ _ _ _ _ _ q480 q7 (Int.negSucc 2001) (Int.ofNat 2002) rfl
                                               have q766 := Oom.fuse_cancel _ _ _ _ _ _ q765 q643 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q767 := Oom.fuse_both _ _ _ _ _ _ q766 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q768 := Oom.fuse_pos _ _ _ _ _ _ q767 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q764
                                               have q769 := Oom.fuse_neg _ _ _ _ _ _ q646 rfl rfl rfl false false q768
                                               have q770 := Oom.fuse_right _ _ _ _ _ _ q4 q5 (Int.ofNat 2) (Int.negSucc 1) rfl
                                               have q771 := Oom.fuse_right _ _ _ _ _ _ q770 q7 (Int.ofNat 4004) (Int.negSucc 4003) rfl
                                               have q772 := Oom.fuse_cancel _ _ _ _ _ _ q771 q616 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q773 := Oom.fuse_both _ _ _ _ _ _ q772 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q774 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4004) (Int.ofNat 1)
                                               have q775 := Oom.fuse_both _ _ _ _ _ _ q774 q5 (Int.negSucc 1) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                 (Int.negSucc 4004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001) rfl
                                               have q776 := Oom.fuse_cancel _ _ _ _ _ _ q775 q7 (Int.negSucc 4003) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q777 := Oom.fuse_both _ _ _ _ _ _ q776 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q778 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002)
                                                 (Int.ofNat 4004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000001)
                                               have q779 := Oom.fuse_cancel _ _ _ _ _ _ q778 q5 (Int.negSucc 4004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001) (Int.ofNat 1) (@Eq.refl ℤ
                                                 (Int.ofNat 0))
                                               have q780 := @Eq.refl ℤ (Int.negSucc 4004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000)
                                               have q781 := Oom.fuse_both _ _ _ _ _ _ q779 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q780
                                               have q782 := Oom.fuse_pos _ _ _ _ _ _ q781 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q222
                                               have q783 := Oom.fuse_pos _ _ _ _ _ _ q777 rfl rfl rfl true _ q782 q331
                                               have q784 := Oom.fuse_neg _ _ _ _ _ _ q773 rfl rfl rfl false false q783
                                               have q785 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q616 (Oom.dot (Int.ofNat 2) q643 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                 (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q616 Oom.dotZ))) _ (@Oom.Laws.L_powRow_up _ _ q432 rfl 2 rfl (@Eq.refl Bool true)) q769 q784
                                               have q786 := Oom.fuse_pos _ _ _ _ _ _ q632 rfl rfl rfl true _ q639 (Oom.FM.Forward.toHolds _ _ q785)
                                               have q787 := Oom.fuse_neg _ _ _ _ _ _ q627 rfl rfl rfl false false q786
                                               have q788 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003)
                                                 (Int.ofNat 4004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000000000000000001)
                                               have q789 := Oom.fuse_cancel _ _ _ _ _ _ q788 q5 (Int.negSucc 4004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002) (Int.ofNat 1) (@Eq.refl ℤ
                                                 (Int.ofNat 0))
                                               have q790 := @Eq.refl ℤ (Int.negSucc 4004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000000000000000000)
                                               have q791 := Oom.fuse_both _ _ _ _ _ _ q789 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q790
                                               have q792 := Oom.fuse_pos _ _ _ _ _ _ q791 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q222
                                               have q793 := Oom.fuse_both _ _ _ _ _ _ q774 q5 (Int.negSucc 2) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                 (Int.negSucc 4004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002) rfl
                                               have q794 := Oom.fuse_cancel _ _ _ _ _ _ q793 q7 (Int.negSucc 4003) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q795 := Oom.fuse_both _ _ _ _ _ _ q794 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q796 := Oom.fuse_pos _ _ _ _ _ _ q795 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q792 q331
                                               have q797 := Oom.fuse_cancel _ _ _ _ _ _ q623 q570 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q798 := Oom.fuse_both _ _ _ _ _ _ q797 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q799 := Oom.fuse_neg _ _ _ _ _ _ q798 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q796
                                               have q800 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q621 q787 q799)
                                               have q801 := Oom.fuse_pos _ _ _ _ _ _ q585 rfl rfl rfl true _ q614 q800
                                               have q802 := Oom.fuse_neg _ _ _ _ _ _ q580 rfl rfl rfl false false q801
                                               have q803 := Oom.fuse_right _ _ _ _ _ _ q640 q5 (Int.ofNat 4) (Int.negSucc 1) rfl
                                               have q804 := Oom.fuse_right _ _ _ _ _ _ q803 q7 (Int.ofNat 4004) (Int.negSucc 2001) rfl
                                               have q805 := Oom.fuse_cancel _ _ _ _ _ _ q804 q440 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q806 := Oom.fuse_both _ _ _ _ _ _ q805 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 1))
                                               have q807 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002)
                                                 (Int.ofNat 2002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000001)
                                               have q808 := Oom.fuse_cancel _ _ _ _ _ _ q807 q5 (Int.negSucc 2002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001) (Int.ofNat 1) (@Eq.refl ℤ
                                                 (Int.ofNat 0))
                                               have q809 := @Eq.refl ℤ (Int.negSucc 2002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000)
                                               have q810 := Oom.fuse_both _ _ _ _ _ _ q808 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q809
                                               have q811 := Oom.fuse_pos _ _ _ _ _ _ q810 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q222
                                               have q812 := Oom.fuse_both _ _ _ _ _ _ q730 q5 (Int.negSucc 1) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                 (Int.negSucc 2002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001) rfl
                                               have q813 := Oom.fuse_cancel _ _ _ _ _ _ q812 q7 (Int.negSucc 2001) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q814 := Oom.fuse_both _ _ _ _ _ _ q813 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q815 := Oom.fuse_pos _ _ _ _ _ _ q814 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q811 q331
                                               have q816 := Oom.fuse_neg _ _ _ _ _ _ q806 rfl rfl rfl false false q815
                                               have q817 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q574 q802 q816)
                                               have q818 := Oom.fuse_pos _ _ _ _ _ _ q453 rfl rfl rfl true _ q568 q817
                                               have q819 := Oom.fuse_neg _ _ _ _ _ _ q448 rfl rfl rfl false false q818
                                               have q820 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005)
                                                 (Int.ofNat 4004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005000000000000000004)
                                               have q821 := Oom.fuse_cancel _ _ _ _ _ _ q820 q5 (Int.negSucc 4004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004) (Int.ofNat 1) (@Eq.refl ℤ
                                                 (Int.ofNat 0))
                                               have q822 := @Eq.refl ℤ (Int.negSucc 4004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005000000000000000003)
                                               have q823 := Oom.fuse_both _ _ _ _ _ _ q821 Oom.dotU (Int.negSucc 3) (Int.negSucc 999999999999999999) (Int.negSucc 0) q822
                                               have q824 := Oom.fuse_pos _ _ _ _ _ _ q823 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q222
                                               have q825 := Oom.fuse_both _ _ _ _ _ _ q774 q5 (Int.negSucc 4) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                 (Int.negSucc 4004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004) rfl
                                               have q826 := Oom.fuse_cancel _ _ _ _ _ _ q825 q7 (Int.negSucc 4003) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q827 := Oom.fuse_both _ _ _ _ _ _ q826 Oom.dotU (Int.negSucc 3) (Int.ofNat 0) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                                               have q828 := Oom.fuse_pos _ _ _ _ _ _ q827 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q824 q331
                                               have q829 := Oom.fuse_cancel _ _ _ _ _ _ q428 q435 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q830 := Oom.fuse_both _ _ _ _ _ _ q829 Oom.dotU (Int.negSucc 0) (Int.ofNat 3) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                                               have q831 := Oom.fuse_neg _ _ _ _ _ _ q830 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q828
                                               have q832 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q444 q819 q831)
                                               have q833 := Oom.fuse_cancel _ _ _ _ _ _ q18 q7 (Int.negSucc 4003) (Int.ofNat 4004) rfl
                                               have q834 := Oom.fuse_cancel _ _ _ _ _ _ q833 q435 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q835 := Oom.fuse_both _ _ _ _ _ _ q834 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q836 := Oom.fuse_pos _ _ _ _ _ _ q835 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q832
                                               have q837 := Oom.fuse_neg _ _ _ _ _ _ q438 rfl rfl rfl false false q836
                                               have q838 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q24 (Oom.dot (Int.ofNat 1) q435 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
                                                 (peak_le q427)) q837
                                               have q839 := Oom.fuse_pos _ _ _ _ _ _ q37 rfl rfl rfl true _ q425 (Oom.FM.Forward.toHolds _ _ q838)
                                               have q840 := Oom.fuse_neg _ _ _ _ _ _ q32 rfl rfl rfl false false q839
                                               have q841 := Oom.fuse_left _ _ _ _ _ _ q401 q5 (Int.negSucc 4) (Int.negSucc 4) rfl
                                               have q842 := Oom.fuse_both _ _ _ _ _ _ q841 q7 (Int.negSucc 2003) (Int.negSucc 999999999999999999) (Int.negSucc 10000000000000002003) rfl
                                               have q843 := Oom.fuse_cancel _ _ _ _ _ _ q842 q9 (Int.negSucc 9) (Int.ofNat 1) rfl
                                               have q844 := Oom.fuse_both _ _ _ _ _ _ q843 Oom.dotU (Int.negSucc 3) (Int.ofNat 0) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                                               have q845 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000002004) (Int.ofNat 1)
                                               have q846 := Oom.fuse_both _ _ _ _ _ _ q845 q5 (Int.negSucc 4) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                 (Int.negSucc 10000000000000002004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004) rfl
                                               have q847 := Oom.fuse_cancel _ _ _ _ _ _ q846 q7 (Int.negSucc 10000000000000002003) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q848 := Oom.fuse_both _ _ _ _ _ _ q847 Oom.dotU (Int.negSucc 3) (Int.ofNat 0) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                                               have q849 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000002004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005)
                                                 (Int.ofNat 10000000000000002004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005000000000000000004)
                                               have q850 := Oom.fuse_cancel _ _ _ _ _ _ q849 q5 (Int.negSucc 10000000000000002004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004) (Int.ofNat 1)
                                                 (@Eq.refl ℤ (Int.ofNat 0))
                                               have q851 := @Eq.refl ℤ (Int.negSucc 10000000000000002004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005000000000000000003)
                                               have q852 := Oom.fuse_both _ _ _ _ _ _ q850 Oom.dotU (Int.negSucc 3) (Int.negSucc 999999999999999999) (Int.negSucc 0) q851
                                               have q853 := Oom.fuse_pos _ _ _ _ _ _ q852 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q222
                                               have q854 := Oom.fuse_pos _ _ _ _ _ _ q848 rfl rfl rfl true _ q853 q331
                                               have q855 := Oom.fuse_pos _ _ _ _ _ _ q844 rfl rfl rfl true _ q854 q347
                                               have q856 := Oom.fuse_cancel _ _ _ _ _ _ q10 q12 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q857 := Oom.fuse_both _ _ _ _ _ _ q856 Oom.dotU (Int.negSucc 0) (Int.ofNat 3) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                                               have q858 := Oom.fuse_neg _ _ _ _ _ _ q857 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q855
                                               have q859 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q28 q840 q858)
                                               have q860 := Oom.fuse_pos _ _ _ _ _ _ q22 rfl rfl rfl true _ Oom.miss_zero q859
                                               have q861 := Oom.fuse_neg _ _ _ _ _ _ q16 rfl rfl rfl false false q860
                                               have q862 := Oom.fuse_left _ _ _ _ _ _ q17 q5 (Int.ofNat 5) (Int.ofNat 5) rfl
                                               have q863 := Oom.fuse_left _ _ _ _ _ _ q862 q7 (Int.ofNat 2004) (Int.ofNat 2004) rfl
                                               have q864 := Oom.fuse_both _ _ _ _ _ _ q863 q9 (Int.ofNat 10) (Int.negSucc 79) (Int.negSucc 69) rfl
                                               have q865 := Oom.fuse_cancel _ _ _ _ _ _ q864 q14 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q866 := Oom.fuse_both _ _ _ _ _ _ q865 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) rfl
                                               have q867 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 70) (Int.ofNat 1)
                                               have q868 := Oom.fuse_left _ _ _ _ _ _ q867 q5 (Int.ofNat 5) (Int.ofNat 5) rfl
                                               have q869 := Oom.fuse_both _ _ _ _ _ _ q868 q7 (Int.ofNat 2004) (Int.negSucc 999999999999999999) (Int.negSucc 69999999999999997995) rfl
                                               have q870 := Oom.fuse_cancel _ _ _ _ _ _ q869 q9 (Int.negSucc 69) (Int.ofNat 1) rfl
                                               have q871 := Oom.fuse_both _ _ _ _ _ _ q870 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) rfl
                                               have q872 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 69999999999999997996) (Int.ofNat 1)
                                               have q873 := Oom.fuse_both _ _ _ _ _ _ q872 q5 (Int.ofNat 5) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                 (Int.negSucc 69999999999999997995999999999999999999999999999999999999999999999999999999999999999999999999999999999999999994) rfl
                                               have q874 := Oom.fuse_cancel _ _ _ _ _ _ q873 q7 (Int.negSucc 69999999999999997995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q875 := Oom.fuse_both _ _ _ _ _ _ q874 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
                                               have q876 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 69999999999999997995999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995)
                                                 (Int.ofNat 69999999999999997995999999999999999999999999999999999999999999999999999999999999999999999999999999999999999994999999999999999997)
                                               have q877 := Oom.fuse_cancel _ _ _ _ _ _ q876 q5 (Int.negSucc 69999999999999997995999999999999999999999999999999999999999999999999999999999999999999999999999999999999999994) (Int.ofNat 1)
                                                 (@Eq.refl ℤ (Int.ofNat 0))
                                               have q878 := @Eq.refl ℤ (Int.negSucc 69999999999999997995999999999999999999999999999999999999999999999999999999999999999999999999999999999999999994999999999999999996)
                                               have q879 := Oom.fuse_both _ _ _ _ _ _ q877 Oom.dotU (Int.ofNat 3) (Int.negSucc 999999999999999999) (Int.negSucc 0) q878
                                               have q880 := Oom.fuse_pos _ _ _ _ _ _ q879 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q222
                                               have q881 := Oom.fuse_pos _ _ _ _ _ _ q875 rfl rfl rfl false _ q880 q331
                                               have q882 := Oom.fuse_pos _ _ _ _ _ _ q871 rfl rfl rfl false _ q881 q347
                                               have q886 := Oom.fuse_right _ _ _ _ _ _ q4 q9 (Int.negSucc 79) (Int.ofNat 80) rfl
                                               have q887 := Oom.fuse_left _ _ _ _ _ _ q886 (Oom.L (rad c)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q888 := Oom.fuse_cancel _ _ _ _ _ _ q887 q14 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q889 := Oom.fuse_both _ _ _ _ _ _ q888 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               let q891 := Oom.L (c.H ^ 8)
                                               have q893 := fun (q890 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (rad c)) (Oom.dot (Int.negSucc 0) q891 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _
                                                 (rad c) (@Eq.refl ℕ (c.H ^ 8))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q891 _ _ _ rfl) q890)
                                               have q894 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.H ^ 8)) _ (@Eq.refl ℕ 8) (@Eq.refl Bool true)
                                               have q895 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 8)
                                               have q896 := Oom.fuse_right _ _ _ _ _ _ q895 q9 (Int.negSucc 79) (Int.ofNat 10) rfl
                                               have q897 := Oom.fuse_left _ _ _ _ _ _ q896 (Oom.L c.H) (Int.negSucc 7) (Int.negSucc 0) rfl
                                               have q898 := Oom.fuse_cancel _ _ _ _ _ _ q897 q891 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q899 := Oom.fuse_both _ _ _ _ _ _ q898 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               let q901 := Oom.L (2 ^ c.dH)
                                               have q903 := fun (q900 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.H) (Oom.dot (Int.negSucc 0) q901 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                                                 (Oom.eq_bwd _ _ (Scale.H_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q901 _ _ _ rfl) q900)
                                               have q904 := Oom.fuse_right _ _ _ _ _ _ q4 q9 (Int.negSucc 9) (Int.ofNat 10) rfl
                                               have q905 := Oom.fuse_left _ _ _ _ _ _ q904 q901 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q906 := Oom.fuse_cancel _ _ _ _ _ _ q905 (Oom.L c.H) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q907 := Oom.fuse_both _ _ _ _ _ _ q906 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q910 := fun (q908 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q147 (Oom.dot (Int.negSucc 0) q163 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Oom.eq_le _ _
                                                 (Oom.eq_bwd _ _ (Scale.dH_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q163 q147 _ _ rfl) q908)
                                               have q911 := Oom.fuse_cancel _ _ _ _ _ _ q17 q9 (Int.ofNat 10) (Int.negSucc 9) rfl
                                               have q912 := Oom.fuse_cancel _ _ _ _ _ _ q911 q163 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q913 := Oom.fuse_both _ _ _ _ _ _ q912 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q914 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ (10 * c.dJ)) _ (@Eq.refl ℕ 10)
                                               have q915 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q163 (Oom.dot (Int.negSucc 9) q9 Oom.dotZ))) q914
                                               have q916 := Oom.fuse_pos _ _ _ _ _ _ q913 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q915
                                               have q917 := Oom.fuse_left _ _ _ _ _ _ q904 q163 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q918 := Oom.fuse_cancel _ _ _ _ _ _ q917 q147 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q919 := Oom.fuse_both _ _ _ _ _ _ q918 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q920 := Oom.fuse_neg _ _ _ _ _ _ q919 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q916
                                               have q921 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q910 q920)
                                               have q922 := Oom.fuse_cancel _ _ _ _ _ _ q911 q147 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q923 := Oom.fuse_both _ _ _ _ _ _ q922 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q924 := Oom.fuse_pos _ _ _ _ _ _ q923 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q921
                                               have q925 := Oom.fuse_left _ _ _ _ _ _ q904 q147 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q926 := Oom.fuse_cancel _ _ _ _ _ _ q925 q901 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q927 := Oom.fuse_both _ _ _ _ _ _ q926 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q928 := Oom.fuse_neg _ _ _ _ _ _ q927 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q924
                                               have q929 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q901 (Oom.dot (Int.negSucc 0) q147 Oom.dotZ)))) _ (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ
                                                 (2 ^ c.dH))) q928
                                               have q930 := Oom.fuse_cancel _ _ _ _ _ _ q911 q901 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q931 := Oom.fuse_both _ _ _ _ _ _ q930 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q932 := Oom.fuse_pos _ _ _ _ _ _ q931 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q929)
                                               have q933 := Oom.fuse_neg _ _ _ _ _ _ q907 rfl rfl rfl false false q932
                                               have q934 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q903 q933)
                                               have q935 := Oom.fuse_cancel _ _ _ _ _ _ q911 (Oom.L c.H) (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q936 := Oom.fuse_both _ _ _ _ _ _ q935 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q937 := Oom.fuse_pos _ _ _ _ _ _ q936 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q934
                                               have q938 := Oom.fuse_neg _ _ _ _ _ _ q899 rfl rfl rfl false false q937
                                               have q939 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q891 (Oom.dot (Int.negSucc 7) (Oom.L c.H) Oom.dotZ)))) _ q894 q938
                                               have q940 := Oom.fuse_cancel _ _ _ _ _ _ q17 q9 (Int.ofNat 80) (Int.negSucc 79) rfl
                                               have q941 := Oom.fuse_cancel _ _ _ _ _ _ q940 q891 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q942 := Oom.fuse_both _ _ _ _ _ _ q941 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q943 := Oom.fuse_pos _ _ _ _ _ _ q942 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q939)
                                               have q944 := Oom.fuse_left _ _ _ _ _ _ q886 q891 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q945 := Oom.fuse_cancel _ _ _ _ _ _ q944 (Oom.L (rad c)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q946 := Oom.fuse_both _ _ _ _ _ _ q945 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q947 := Oom.fuse_neg _ _ _ _ _ _ q946 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q943
                                               have q948 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q893 q947)
                                               have q949 := Oom.fuse_cancel _ _ _ _ _ _ q940 (Oom.L (rad c)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q950 := Oom.fuse_both _ _ _ _ _ _ q949 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q951 := Oom.fuse_pos _ _ _ _ _ _ q950 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q948
                                               have q952 := Oom.fuse_neg _ _ _ _ _ _ q889 rfl rfl rfl false false q951
                                               have q956 := fun (q1 : Nat.le (rad c) q3) => have q885 := (fun (q883 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q14 (Oom.dot (Int.negSucc 0) (Oom.L
                                                 (rad c)) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ q1 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q14 _ _ rfl) q883) :); have q953 := (Oom.FM.Forward.toHolds _ _
                                                 (Oom.FM.Forward.lift1 _ _ q885 q952) :); have q954 := (Oom.fuse_pos _ _ _ _ _ _ q866 rfl rfl rfl false _ q882 q953 :);
                                                 (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q14 (Oom.dot (Int.ofNat 1) q12 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q3 _
                                                    (@Oom.sum_bound _ _ _)) q861 q954 :)
                                               exact Nat.lt_of_not_ge q956))

/-- Jobs verify exactly this report (given the file is read on this scratch). -/
lemma verified (v : t.Surveyor) (d e u)
    (need : v.Need (t.census s) d) (see : x.b = s.tape.get u)
    (z : t.Summary) :
    verdict d e u (t.survey s v z) = yes (z = x.summary) := by
  rw [survey, need.eval _ _ _ _ _ (fun b y => (True, x.tell (b, y)))]
  · rw [claims_iff _ x.summary x.summary_eq]
    simp
  · intros
    unfold census tell r
    rw [see]
    rfl

lemma web : x.row.web = x.r.pack (t.mix x.i).get := rfl

lemma good : x.row.web.Good := x.r.good_pack (t.mix x.i).get x.ok.good

lemma small : x.row.Small := fun z => x.ok.small (sendPos (t.mix x.i).get z)

lemma load (z) : x.row.web.load z ≤ f.loadCap := x.ok.load (sendPos (t.mix x.i).get z)

lemma W : x.row.web.W ≤ P.limit := by rw [x.web, Fabric.W_pack]; exact x.ok.W

lemma safe : x.row.web.potential P.before ≤ P.limit := by
  rw [x.web, Fabric.potential_pack]; exact x.ok.safe

/-- Chosen mixer works since survey truly measures bank scores. -/
lemma mixed : x.row.web.Mixed := by
  rw [x.web]
  apply x.r.mixed_pack _ t.eqn
  intro j
  have e (k : t.Index) : roll x.summary (.inr k) = ∑ b, x.r.bank (t.mix k) b :=
    sum_congr rfl fun b _ => x.summary_eq b (.inr k)
  have := t.wins_vote x.summary j
  rw [e, e] at this
  exact this

/-- Pattern matches stencil strategy (survey also has correct totals). -/
lemma net_eq : x.net = t.stencil.pattern x.row.web := by
  refine t.design_eq x.row.web (t.totals x.summary) ?_ x.load
  intro b d
  rw [totals, x.summary_eq, x.web, Fabric.total_pack,
    ← x.r.total_pack (t.mix 0).get, Fabric.total]
  symm
  rw [Fintype.sum_prod_type]
  rfl

lemma valid : x.net.Valid x.row.graph := by rw [x.net_eq]; exact P.valid x.row.web x.good

/-- Intended transaction. -/
def auction : Auction t.g t.k f.D t.D f.B t.Y f.J (cap c) :=
  ⟨x.row, x.net, P.seller, x.good, x.valid⟩

/-- Ticket validity and cut. -/
def wins (z : t.Tickets) : Prop := x.auction.Wins P.budget z

/-- Intended exchange given tickets. -/
def swap (z : t.Tickets) := x.auction.exchange z

/-- Selected mode. -/
def mode (z) := (x.swap z).mode

lemma mass_le (b) : mass (x.net.ask x.row.web b) ≤ t.τ * f.loadCap := by
  calc
    _ ≤ ∑ _ : Vec t.k, f.loadCap := sum_le_sum fun k _ =>
      le_trans (sum_le_sum fun d _ => by
        unfold Pattern.ask
        split
        · exact le_rfl
        · exact Nat.zero_le _) (x.load (b.1.1, b.2, k))
    _ ≤ _ := by (set_option backward.isDefEq.respectTransparency false in
                 have q2 := @Nat.instNeZeroSucc 1
                 have q3 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                 let q4 := Oom.L t.τ
                 have q5 := Oom.fuse_right _ _ _ _ _ _ q3 q4 (Int.ofNat 1) (Int.negSucc 0) rfl
                 let q6 := Oom.V c.dp
                 have q7 := Oom.fuse_right _ _ _ _ _ _ q5 q6 (Int.ofNat 2001) (Int.negSucc 2000) rfl
                 let q8 := Oom.L f.progress
                 have q9 := Oom.fuse_right _ _ _ _ _ _ q7 q8 (Int.ofNat 1) (Int.negSucc 0) rfl
                 let q10 := Nat.card (Vec t.k)
                 let q11 := Oom.L (q10 * peak fun (x : Vec t.k) => Format.loadCap f)
                 have q12 := Oom.fuse_left _ _ _ _ _ _ q9 q11 (Int.ofNat 1) (Int.ofNat 1) rfl
                 let q13 := Oom.L (∑ x : Vec t.k, Format.loadCap f)
                 have q14 := Oom.fuse_cancel _ _ _ _ _ _ q12 q13 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q15 := Oom.fuse_both _ _ _ _ _ _ q14 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q16 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                 have q17 := Oom.fuse_cancel _ _ _ _ _ _ q16 q4 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q18 := Oom.fuse_cancel _ _ _ _ _ _ q17 q6 (Int.negSucc 2000) (Int.ofNat 2001) rfl
                 have q19 := Oom.fuse_cancel _ _ _ _ _ _ q18 q8 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q20 := Oom.fuse_cancel _ _ _ _ _ _ q19 q11 (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q21 := Oom.fuse_both _ _ _ _ _ _ q20 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 let q23 := Oom.L (peak fun (x : Vec t.k) => Format.loadCap f)
                 let q24 := Oom.L q10
                 have q27 := fun (q22 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q11 (Oom.dot (Int.ofNat 1) q23 (Oom.dot (Int.ofNat 1) q24 Oom.dotZ))))) (q25 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
                   (Oom.dot (Int.negSucc 0) q11 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q10 _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q11 _ _ _ (@Oom.Order.step _ _ q24 q23 _ _ rfl) rfl) q22) q25
                 have q28 := Oom.fuse_left _ _ _ _ _ _ q9 q24 (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q29 := Oom.fuse_left _ _ _ _ _ _ q28 q23 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                 have q30 := Oom.fuse_cancel _ _ _ _ _ _ q29 q11 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q31 := Oom.fuse_both _ _ _ _ _ _ q30 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q32 := Oom.fuse_left _ _ _ _ _ _ q16 q4 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q33 := Oom.fuse_cancel _ _ _ _ _ _ q32 q6 (Int.negSucc 2000) (Int.ofNat 2001) rfl
                 have q34 := Oom.fuse_cancel _ _ _ _ _ _ q33 q8 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q35 := Oom.fuse_left _ _ _ _ _ _ q34 q24 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                 have q36 := Oom.fuse_cancel _ _ _ _ _ _ q35 q23 (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q37 := Oom.fuse_both _ _ _ _ _ _ q36 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q38 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (card_vector t.k))
                 let q39 := Oom.L (2 ^ t.k)
                 have q40 := Oom.fuse_cancel _ _ _ _ _ _ q17 q39 (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q41 := Oom.fuse_both _ _ _ _ _ _ q40 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q42 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q39 (Oom.dot (Int.ofNat 1) q4 Oom.dotZ))) (Oom.Laws.L_leRow _ _ (@pack c f t))
                 have q43 := Oom.fuse_pos _ _ _ _ _ _ q41 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q42
                 have q44 := Oom.fuse_left _ _ _ _ _ _ q5 q39 (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q45 := Oom.fuse_cancel _ _ _ _ _ _ q44 q24 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q46 := Oom.fuse_both _ _ _ _ _ _ q45 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q47 := Oom.fuse_neg _ _ _ _ _ _ q46 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q43
                 have q48 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q24 (Oom.dot (Int.ofNat 1) q39 Oom.dotZ)))) _ q38 q47
                 have q49 := Oom.fuse_cancel _ _ _ _ _ _ q17 q24 (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q50 := Oom.fuse_both _ _ _ _ _ _ q49 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q51 := Oom.fuse_pos _ _ _ _ _ _ q50 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q48)
                 have q53 := fun (q52 : Vec t.k) => Nat.le_refl (Format.loadCap f)
                 have q54 := Oom.fuse_right _ _ _ _ _ _ q3 q6 (Int.ofNat 2001) (Int.negSucc 2000) rfl
                 have q55 := Oom.fuse_right _ _ _ _ _ _ q54 q8 (Int.ofNat 1) (Int.negSucc 0) rfl
                 let q56 := Oom.L (Format.loadCap f)
                 have q57 := Oom.fuse_left _ _ _ _ _ _ q55 q56 (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q58 := Oom.fuse_cancel _ _ _ _ _ _ q57 q23 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q59 := Oom.fuse_both _ _ _ _ _ _ q58 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q60 := Oom.fuse_cancel _ _ _ _ _ _ q16 q6 (Int.negSucc 2000) (Int.ofNat 2001) rfl
                 have q61 := Oom.fuse_cancel _ _ _ _ _ _ q60 q8 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q62 := Oom.fuse_cancel _ _ _ _ _ _ q61 q56 (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q63 := Oom.fuse_both _ _ _ _ _ _ q62 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 let q65 := c.p ^ shield 2001
                 let q66 := Oom.L (f.progress * q65)
                 let q67 := Oom.L q65
                 let q69 := Oom.dot (Int.negSucc 0) q66 Oom.dotZ
                 have q71 := fun (q64 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q66 (Oom.dot (Int.ofNat 1) q67 (Oom.dot (Int.ofNat 1) q8 Oom.dotZ))))) (q68 : Oom.Miss false (Oom.dot
                   (Int.negSucc 0) Oom.dotU q69)) => And.left (@Oom.Laws.L_mulRow_up _ q65 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q66 _ _ _ (@Oom.Order.step _ _ q8 q67 _ _ rfl) rfl) q64) q68
                 have q72 := Oom.fuse_cancel _ _ _ _ _ _ q54 q8 (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q73 := Oom.fuse_left _ _ _ _ _ _ q72 q67 (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q74 := Oom.fuse_cancel _ _ _ _ _ _ q73 q66 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q75 := Oom.fuse_both _ _ _ _ _ _ q74 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q76 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ q65) _ (shield_eq 2001) (@Eq.refl Bool true)
                 have q77 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2001)
                 have q78 := Oom.fuse_right _ _ _ _ _ _ q77 q6 (Int.ofNat 2001) (Int.negSucc 0) rfl
                 let q79 := Oom.L c.p
                 have q80 := Oom.fuse_left _ _ _ _ _ _ q78 q79 (Int.ofNat 2001) (Int.ofNat 1) rfl
                 have q81 := Oom.fuse_cancel _ _ _ _ _ _ q80 q67 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q82 := Oom.fuse_both _ _ _ _ _ _ q81 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q83 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.p_eq c))
                 have q84 := Oom.fuse_right _ _ _ _ _ _ q3 q6 (Int.ofNat 1) (Int.negSucc 0) rfl
                 let q85 := Oom.L (2 ^ c.dp)
                 have q86 := Oom.fuse_left _ _ _ _ _ _ q84 q85 (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q87 := Oom.fuse_cancel _ _ _ _ _ _ q86 q79 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q88 := Oom.fuse_both _ _ _ _ _ _ q87 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q89 := Oom.fuse_cancel _ _ _ _ _ _ q16 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q90 := Oom.fuse_cancel _ _ _ _ _ _ q89 q85 (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q91 := Oom.fuse_both _ _ _ _ _ _ q90 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q92 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q85 (Oom.dot (Int.ofNat 1) q6 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dp)))
                 have q93 := Oom.fuse_pos _ _ _ _ _ _ q91 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q92
                 have q94 := Oom.fuse_neg _ _ _ _ _ _ q88 rfl rfl rfl false false q93
                 have q95 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q79 (Oom.dot (Int.ofNat 1) q85 Oom.dotZ)))) _ q83 q94
                 have q96 := Oom.fuse_cancel _ _ _ _ _ _ q89 q79 (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q97 := Oom.fuse_both _ _ _ _ _ _ q96 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q98 := Oom.fuse_pos _ _ _ _ _ _ q97 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q95)
                 have q99 := Oom.fuse_neg _ _ _ _ _ _ q82 rfl rfl rfl false false q98
                 have q100 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2001) (Int.ofNat 1)
                 let q101 := Oom.V c.M
                 have q102 := Oom.fuse_right _ _ _ _ _ _ q100 q101 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                   (Int.negSucc 2000999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                 have q103 := Oom.fuse_cancel _ _ _ _ _ _ q102 q6 (Int.negSucc 2000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q104 := Oom.fuse_both _ _ _ _ _ _ q103 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q107 := fun (q105 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q101 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.M_lower c)
                   (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q101 _ _ rfl) q105)
                 have q108 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                 have q109 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q108)
                 have q110 := Oom.fuse_cancel _ _ _ _ _ _ q16 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q111 := Oom.fuse_both _ _ _ _ _ _ q110 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                 have q112 := Oom.fuse_pos _ _ _ _ _ _ q111 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q109
                 have q113 := Oom.fuse_left _ _ _ _ _ _ q3 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q114 := Oom.fuse_cancel _ _ _ _ _ _ q113 q101 (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q115 := Oom.fuse_both _ _ _ _ _ _ q114 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
                 have q116 := Oom.fuse_neg _ _ _ _ _ _ q115 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q112
                 have q117 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q107 q116)
                 have q118 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                   (Int.ofNat 2001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                 have q119 := Oom.fuse_cancel _ _ _ _ _ _ q118 q101 (Int.negSucc 2000999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q120 := @Eq.refl ℤ (Int.negSucc 2001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                 have q121 := Oom.fuse_both _ _ _ _ _ _ q119 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q120
                 have q122 := Oom.fuse_pos _ _ _ _ _ _ q121 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q117
                 let q124 := Oom.V (shield 1000000000000000000 * c.S)
                 have q126 := fun (q123 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q6 (Oom.dot (Int.negSucc 0) q124 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dp_lower c) (@Oom.Order.restore _ _ _ _
                   (@Oom.Order.step _ _ q124 q6 _ _ rfl) q123)
                 have q127 := Oom.fuse_right _ _ _ _ _ _ q3 q101 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                   (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) rfl
                 have q128 := Oom.fuse_left _ _ _ _ _ _ q127 q124 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q129 := Oom.fuse_cancel _ _ _ _ _ _ q128 q6 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q130 := Oom.fuse_both _ _ _ _ _ _ q129 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q131 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                 have q132 := Oom.fuse_right _ _ _ _ _ _ q131 q101 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                   (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) rfl
                 have q133 := Oom.fuse_left _ _ _ _ _ _ q132 (Oom.V c.S) (Int.negSucc 999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
                 have q134 := Oom.fuse_cancel _ _ _ _ _ _ q133 q124 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q135 := Oom.fuse_both _ _ _ _ _ _ q134 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 let q137 := Oom.V (shield 1000000000000000000 * c.dS)
                 have q139 := fun (q136 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.S) (Oom.dot (Int.negSucc 0) q137 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.S_lower c) (@Oom.Order.restore _ _ _ _
                   (@Oom.Order.step _ _ q137 _ _ _ rfl) q136)
                 have q140 := Oom.fuse_right _ _ _ _ _ _ q3 q101 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                   (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) rfl
                 have q141 := Oom.fuse_left _ _ _ _ _ _ q140 q137 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q142 := Oom.fuse_cancel _ _ _ _ _ _ q141 (Oom.V c.S) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q143 := Oom.fuse_both _ _ _ _ _ _ q142 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q144 := Oom.fuse_right _ _ _ _ _ _ q131 q101 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) rfl
                 have q145 := Oom.fuse_left _ _ _ _ _ _ q144 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
                 have q146 := Oom.fuse_cancel _ _ _ _ _ _ q145 q137 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q147 := Oom.fuse_both _ _ _ _ _ _ q146 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 let q149 := Oom.V (shield 1000000000000000000 * c.R)
                 have q151 := fun (q148 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) q149 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dS_lower c) (@Oom.Order.restore _ _ _ _
                   (@Oom.Order.step _ _ q149 _ _ _ rfl) q148)
                 have q152 := Oom.fuse_right _ _ _ _ _ _ q3 q101 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) rfl
                 have q153 := Oom.fuse_left _ _ _ _ _ _ q152 q149 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q154 := Oom.fuse_cancel _ _ _ _ _ _ q153 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q155 := Oom.fuse_both _ _ _ _ _ _ q154 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q156 := Oom.fuse_right _ _ _ _ _ _ q131 q101 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                 have q157 := Oom.fuse_left _ _ _ _ _ _ q156 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
                 have q158 := Oom.fuse_cancel _ _ _ _ _ _ q157 q149 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q159 := Oom.fuse_both _ _ _ _ _ _ q158 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 let q161 := Oom.V (shield 1000000000000000000 * c.R0)
                 have q163 := fun (q160 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) q161 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R_lower c) (@Oom.Order.restore _ _ _ _
                   (@Oom.Order.step _ _ q161 _ _ _ rfl) q160)
                 have q164 := Oom.fuse_right _ _ _ _ _ _ q3 q101 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                 have q165 := Oom.fuse_left _ _ _ _ _ _ q164 q161 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q166 := Oom.fuse_cancel _ _ _ _ _ _ q165 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q167 := Oom.fuse_both _ _ _ _ _ _ q166 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q168 := Oom.fuse_right _ _ _ _ _ _ q131 q101 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
                 have q169 := Oom.fuse_left _ _ _ _ _ _ q168 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                 have q170 := Oom.fuse_cancel _ _ _ _ _ _ q169 q161 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q171 := Oom.fuse_both _ _ _ _ _ _ q170 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 let q173 := Oom.V (shield 1000000000000000000 * c.M)
                 have q175 := fun (q172 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) q173 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R0_lower c) (@Oom.Order.restore _ _ _ _
                   (@Oom.Order.step _ _ q173 _ _ _ rfl) q172)
                 have q176 := Oom.fuse_right _ _ _ _ _ _ q3 q101 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                 have q177 := Oom.fuse_left _ _ _ _ _ _ q176 q173 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q178 := Oom.fuse_cancel _ _ _ _ _ _ q177 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q179 := Oom.fuse_both _ _ _ _ _ _ q178 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q180 := Oom.fuse_cancel _ _ _ _ _ _ q16 q101 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                 have q181 := Oom.fuse_cancel _ _ _ _ _ _ q180 q173 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q182 := Oom.fuse_both _ _ _ _ _ _ q181 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q183 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q173 (Oom.dot (Int.negSucc 999999999999999999) q101 Oom.dotZ))) (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
                   (shield_eq 1000000000000000000))
                 have q184 := Oom.fuse_pos _ _ _ _ _ _ q182 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q183
                 have q185 := Oom.fuse_neg _ _ _ _ _ _ q179 rfl rfl rfl false false q184
                 have q186 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q175 q185)
                 have q187 := Oom.fuse_cancel _ _ _ _ _ _ q180 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q188 := Oom.fuse_both _ _ _ _ _ _ q187 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q189 := Oom.fuse_pos _ _ _ _ _ _ q188 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q186
                 have q190 := Oom.fuse_neg _ _ _ _ _ _ q171 rfl rfl rfl false false q189
                 have q191 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q161 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R0) Oom.dotZ)))) _
                   (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q190
                 have q192 := Oom.fuse_cancel _ _ _ _ _ _ q16 q101 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
                 have q193 := Oom.fuse_cancel _ _ _ _ _ _ q192 q161 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q194 := Oom.fuse_both _ _ _ _ _ _ q193 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q195 := Oom.fuse_pos _ _ _ _ _ _ q194 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q191)
                 have q196 := Oom.fuse_neg _ _ _ _ _ _ q167 rfl rfl rfl false false q195
                 have q197 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q163 q196)
                 have q198 := Oom.fuse_cancel _ _ _ _ _ _ q192 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q199 := Oom.fuse_both _ _ _ _ _ _ q198 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q200 := Oom.fuse_pos _ _ _ _ _ _ q199 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q197
                 have q201 := Oom.fuse_neg _ _ _ _ _ _ q159 rfl rfl rfl false false q200
                 have q202 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q149 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R) Oom.dotZ)))) _
                   (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q201
                 have q203 := Oom.fuse_cancel _ _ _ _ _ _ q16 q101 (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                 have q204 := Oom.fuse_cancel _ _ _ _ _ _ q203 q149 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q205 := Oom.fuse_both _ _ _ _ _ _ q204 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q206 := Oom.fuse_pos _ _ _ _ _ _ q205 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q202)
                 have q207 := Oom.fuse_neg _ _ _ _ _ _ q155 rfl rfl rfl false false q206
                 have q208 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q151 q207)
                 have q209 := Oom.fuse_cancel _ _ _ _ _ _ q203 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q210 := Oom.fuse_both _ _ _ _ _ _ q209 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q211 := Oom.fuse_pos _ _ _ _ _ _ q210 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q208
                 have q212 := Oom.fuse_neg _ _ _ _ _ _ q147 rfl rfl rfl false false q211
                 have q213 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q137 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dS) Oom.dotZ)))) _
                   (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q212
                 have q214 := Oom.fuse_cancel _ _ _ _ _ _ q16 q101 (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                   (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                 have q215 := Oom.fuse_cancel _ _ _ _ _ _ q214 q137 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q216 := Oom.fuse_both _ _ _ _ _ _ q215 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q217 := Oom.fuse_pos _ _ _ _ _ _ q216 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q213)
                 have q218 := Oom.fuse_neg _ _ _ _ _ _ q143 rfl rfl rfl false false q217
                 have q219 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q139 q218)
                 have q220 := Oom.fuse_cancel _ _ _ _ _ _ q214 (Oom.V c.S) (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q221 := Oom.fuse_both _ _ _ _ _ _ q220 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q222 := Oom.fuse_pos _ _ _ _ _ _ q221 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q219
                 have q223 := Oom.fuse_neg _ _ _ _ _ _ q135 rfl rfl rfl false false q222
                 have q224 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q124 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.S) Oom.dotZ)))) _
                   (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q223
                 have q225 := Oom.fuse_cancel _ _ _ _ _ _ q16 q101 (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                   (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                 have q226 := Oom.fuse_cancel _ _ _ _ _ _ q225 q124 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q227 := Oom.fuse_both _ _ _ _ _ _ q226 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q228 := Oom.fuse_pos _ _ _ _ _ _ q227 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q224)
                 have q229 := Oom.fuse_neg _ _ _ _ _ _ q130 rfl rfl rfl false false q228
                 have q230 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q126 q229)
                 have q231 := Oom.fuse_pos _ _ _ _ _ _ q104 rfl rfl rfl true _ q122 q230
                 have q232 := Oom.fuse_cancel _ _ _ _ _ _ q54 q67 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q233 := Oom.fuse_both _ _ _ _ _ _ q232 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                 have q234 := Oom.fuse_neg _ _ _ _ _ _ q233 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q231
                 let q235 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q67 Oom.dotZ)
                 have q236 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q67 (Oom.dot (Int.ofNat 2001) q79 Oom.dotZ)))) (Oom.Miss false q235) _ q76 q99 q234
                 have q237 := Oom.fuse_cancel _ _ _ _ _ _ q60 q67 (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q238 := Oom.fuse_both _ _ _ _ _ _ q237 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q239 := Oom.fuse_pos _ _ _ _ _ _ q238 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q236)
                 have q240 := Oom.fuse_neg _ _ _ _ _ _ q75 rfl rfl rfl false false q239
                 have q243 := fun (q241 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q8 (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (@Format.started c f) (@Oom.Order.restore _ _ _ _
                   (@Oom.Order.step _ _ _ q8 _ _ rfl) q241)
                 have q244 := Oom.fuse_left _ _ _ _ _ _ q3 (Oom.L 1) (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q245 := Oom.fuse_cancel _ _ _ _ _ _ q244 q8 (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q246 := Oom.fuse_both _ _ _ _ _ _ q245 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q247 := Oom.fuse_cancel _ _ _ _ _ _ q16 (Oom.L 1) (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q248 := Oom.fuse_both _ _ _ _ _ _ q247 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q249 := Oom.fuse_pos _ _ _ _ _ _ q248 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 1 rfl 0 (@Eq.refl Bool true)))
                 have q250 := Oom.fuse_neg _ _ _ _ _ _ q246 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q249
                 have q251 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q243 q250)
                 have q252 := Oom.fuse_left _ _ _ _ _ _ q16 q6 (Int.negSucc 2000) (Int.negSucc 2000) rfl
                 have q253 := Oom.fuse_cancel _ _ _ _ _ _ q252 q8 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q254 := Oom.fuse_both _ _ _ _ _ _ q253 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                 have q255 := Oom.fuse_pos _ _ _ _ _ _ q254 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q231 q251
                 have q256 := Oom.fuse_cancel _ _ _ _ _ _ q55 q66 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q257 := Oom.fuse_both _ _ _ _ _ _ q256 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q258 := Oom.fuse_neg _ _ _ _ _ _ q257 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q255
                 have q259 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q71 q240 q258)
                 have q260 := Oom.fuse_cancel _ _ _ _ _ _ q61 q66 (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q261 := Oom.fuse_both _ _ _ _ _ _ q260 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q262 := Oom.fuse_pos _ _ _ _ _ _ q261 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q259
                 have q263 := Oom.fuse_left _ _ _ _ _ _ q55 q66 (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q264 := Oom.fuse_cancel _ _ _ _ _ _ q263 q56 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q265 := Oom.fuse_both _ _ _ _ _ _ q264 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q266 := Oom.fuse_neg _ _ _ _ _ _ q265 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q262
                 have q267 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q56 (Oom.dot (Int.ofNat 1) q66 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) q266
                 have q268 := Oom.fuse_pos _ _ _ _ _ _ q63 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q267)
                 have q269 := Oom.fuse_neg _ _ _ _ _ _ q59 rfl rfl rfl false false q268
                 have q270 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q23 (Oom.dot (Int.ofNat 1) q56 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (peak_le q53)) q269
                 have q271 := Oom.fuse_pos _ _ _ _ _ _ q37 rfl rfl rfl true _ q51 (Oom.FM.Forward.toHolds _ _ q270)
                 have q272 := Oom.fuse_neg _ _ _ _ _ _ q31 rfl rfl rfl false false q271
                 have q273 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 20)
                 have q274 := Oom.fuse_left _ _ _ _ _ _ q273 q101 (Int.negSucc 2000999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                   (Int.negSucc 100049999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                 have q275 := Oom.fuse_cancel _ _ _ _ _ _ q274 q4 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q276 := Oom.fuse_both _ _ _ _ _ _ q275 Oom.dotU (Int.negSucc 0) (Int.negSucc 18) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 19))
                 have q277 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 100050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                   (Int.ofNat 100050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                 have q278 := Oom.fuse_cancel _ _ _ _ _ _ q277 q101 (Int.negSucc 100049999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q279 := @Eq.refl ℤ (Int.negSucc 100050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                 have q280 := Oom.fuse_both _ _ _ _ _ _ q278 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q279
                 have q281 := Oom.fuse_pos _ _ _ _ _ _ q280 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q117
                 have q284 := fun (q282 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q4 (Oom.dot (Int.negSucc 0) (Oom.L (shield 1000000)) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (@ample c f t)
                   (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q4 _ _ rfl) q282)
                 have q285 := Oom.fuse_cancel _ _ _ _ _ _ q16 (Oom.L (shield 1000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q286 := Oom.fuse_both _ _ _ _ _ _ q285 Oom.dotU (Int.ofNat 19) (Int.negSucc 18) (Int.ofNat 0) rfl
                 have q287 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 18) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 1000000)) Oom.dotZ)) (Oom.Laws.L_num_lo _ _ (shield_eq 1000000) 19 rfl)
                 have q288 := Oom.fuse_pos _ _ _ _ _ _ q286 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q287
                 have q289 := Oom.fuse_left _ _ _ _ _ _ q3 (Oom.L (shield 1000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q290 := Oom.fuse_cancel _ _ _ _ _ _ q289 q4 (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q291 := Oom.fuse_both _ _ _ _ _ _ q290 Oom.dotU (Int.ofNat 0) (Int.negSucc 18) (Int.ofNat 19) (@Eq.refl ℤ (Int.ofNat 19))
                 have q292 := Oom.fuse_neg _ _ _ _ _ _ q291 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q288
                 have q293 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q284 q292)
                 have q294 := Oom.fuse_pos _ _ _ _ _ _ q276 rfl rfl rfl true _ q281 q293
                 have q295 := Oom.fuse_left _ _ _ _ _ _ q102 q4 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q296 := Oom.fuse_cancel _ _ _ _ _ _ q295 q6 (Int.negSucc 2000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q297 := Oom.fuse_both _ _ _ _ _ _ q296 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q298 := Oom.fuse_pos _ _ _ _ _ _ q297 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q294 q230
                 have q299 := Oom.fuse_left _ _ _ _ _ _ q32 q6 (Int.negSucc 2000) (Int.negSucc 2000) rfl
                 have q300 := Oom.fuse_cancel _ _ _ _ _ _ q299 q8 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q301 := Oom.fuse_both _ _ _ _ _ _ q300 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q302 := Oom.fuse_pos _ _ _ _ _ _ q301 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q298 q251
                 have q303 := Oom.fuse_cancel _ _ _ _ _ _ q9 q11 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q304 := Oom.fuse_both _ _ _ _ _ _ q303 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q305 := Oom.fuse_neg _ _ _ _ _ _ q304 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q302
                 have q306 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q27 q272 q305)
                 have q307 := Oom.fuse_pos _ _ _ _ _ _ q21 rfl rfl rfl true _ Oom.miss_zero q306
                 have q308 := Oom.fuse_neg _ _ _ _ _ _ q15 rfl rfl rfl false false q307
                 have q309 := Oom.fuse_cancel _ _ _ _ _ _ q16 q4 (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q310 := Oom.fuse_cancel _ _ _ _ _ _ q309 q6 (Int.ofNat 2001) (Int.negSucc 2000) rfl
                 have q311 := Oom.fuse_cancel _ _ _ _ _ _ q310 q8 (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q312 := Oom.fuse_cancel _ _ _ _ _ _ q311 q13 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q313 := Oom.fuse_both _ _ _ _ _ _ q312 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 let q315 := Oom.L (t.τ * Format.loadCap f)
                 have q318 := Oom.fuse_right _ _ _ _ _ _ q3 q4 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q319 := Oom.fuse_right _ _ _ _ _ _ q318 q6 (Int.negSucc 2000) (Int.ofNat 2001) rfl
                 have q320 := Oom.fuse_right _ _ _ _ _ _ q319 q8 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q321 := Oom.fuse_left _ _ _ _ _ _ q320 q315 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q322 := Oom.fuse_cancel _ _ _ _ _ _ q321 q13 (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q323 := Oom.fuse_both _ _ _ _ _ _ q322 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 let q325 := Oom.dot (Int.negSucc 0) q4 Oom.dotZ
                 have q329 := fun (q324 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q315 (Oom.dot (Int.negSucc 0) q56 q325)))) (q326 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q325))
                   (q327 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q56 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q315 _ _ _
                   (@Oom.Order.step _ _ q4 q56 _ q325 rfl) rfl) q324) q326 q327
                 have q330 := Oom.fuse_cancel _ _ _ _ _ _ q3 q4 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q331 := Oom.fuse_right _ _ _ _ _ _ q330 q6 (Int.negSucc 2000) (Int.ofNat 2001) rfl
                 have q332 := Oom.fuse_right _ _ _ _ _ _ q331 q8 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q333 := Oom.fuse_left _ _ _ _ _ _ q332 q56 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q334 := Oom.fuse_cancel _ _ _ _ _ _ q333 q315 (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q335 := Oom.fuse_both _ _ _ _ _ _ q334 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q336 := Oom.fuse_cancel _ _ _ _ _ _ q16 q6 (Int.ofNat 2001) (Int.negSucc 2000) rfl
                 have q337 := Oom.fuse_cancel _ _ _ _ _ _ q336 q8 (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q338 := Oom.fuse_cancel _ _ _ _ _ _ q337 q56 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q339 := Oom.fuse_both _ _ _ _ _ _ q338 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q342 := fun (q340 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q56 q69))) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl) (@Oom.Order.restore _ _ _ _
                   (@Oom.Order.step _ _ q66 q56 _ q69 rfl) q340)
                 have q343 := Oom.fuse_right _ _ _ _ _ _ q3 q6 (Int.negSucc 2000) (Int.ofNat 2001) rfl
                 have q344 := Oom.fuse_right _ _ _ _ _ _ q343 q8 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q345 := Oom.fuse_left _ _ _ _ _ _ q344 q66 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q346 := Oom.fuse_cancel _ _ _ _ _ _ q345 q56 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q347 := Oom.fuse_both _ _ _ _ _ _ q346 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q352 := fun (q348 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q66 (Oom.dot (Int.negSucc 0) q67 (Oom.dot (Int.negSucc 0) q8 Oom.dotZ))))) (q349 : Oom.Miss false (Oom.dot
                   (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q8 Oom.dotZ))) (q350 : Oom.Miss false q235) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q66 _ _ _
                   (@Oom.Order.step _ _ q8 q67 _ _ rfl) rfl) q348) q349 q350
                 have q353 := Oom.fuse_cancel _ _ _ _ _ _ q343 q8 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q354 := Oom.fuse_left _ _ _ _ _ _ q353 q67 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q355 := Oom.fuse_cancel _ _ _ _ _ _ q354 q66 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q356 := Oom.fuse_both _ _ _ _ _ _ q355 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q357 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ q65) _ (shield_eq 2001) (@Eq.refl Bool true)
                 have q358 := Oom.fuse_right _ _ _ _ _ _ q77 q6 (Int.negSucc 2000) (Int.ofNat 1) rfl
                 have q359 := Oom.fuse_left _ _ _ _ _ _ q358 q79 (Int.negSucc 2000) (Int.negSucc 0) rfl
                 have q360 := Oom.fuse_cancel _ _ _ _ _ _ q359 q67 (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q361 := Oom.fuse_both _ _ _ _ _ _ q360 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q364 := fun (q362 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q79 (Oom.dot (Int.negSucc 0) q85 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.p_eq c)))
                   (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q85 q79 _ _ rfl) q362)
                 have q365 := Oom.fuse_right _ _ _ _ _ _ q3 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q366 := Oom.fuse_left _ _ _ _ _ _ q365 q85 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q367 := Oom.fuse_cancel _ _ _ _ _ _ q366 q79 (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q368 := Oom.fuse_both _ _ _ _ _ _ q367 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q369 := Oom.fuse_cancel _ _ _ _ _ _ q16 q6 (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q370 := Oom.fuse_cancel _ _ _ _ _ _ q369 q85 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q371 := Oom.fuse_both _ _ _ _ _ _ q370 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q372 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q85 (Oom.dot (Int.negSucc 0) q6 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dp)))
                 have q373 := Oom.fuse_pos _ _ _ _ _ _ q371 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q372
                 have q374 := Oom.fuse_neg _ _ _ _ _ _ q368 rfl rfl rfl false false q373
                 have q375 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q364 q374)
                 have q376 := Oom.fuse_cancel _ _ _ _ _ _ q369 q79 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q377 := Oom.fuse_both _ _ _ _ _ _ q376 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q378 := Oom.fuse_pos _ _ _ _ _ _ q377 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q375
                 have q379 := Oom.fuse_neg _ _ _ _ _ _ q361 rfl rfl rfl false false q378
                 have q380 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q67 (Oom.dot (Int.negSucc 2000) q79 Oom.dotZ)))) _ q357 q379
                 have q381 := Oom.fuse_cancel _ _ _ _ _ _ q336 q67 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q382 := Oom.fuse_both _ _ _ _ _ _ q381 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q383 := Oom.fuse_pos _ _ _ _ _ _ q382 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q380)
                 have q384 := Oom.fuse_neg _ _ _ _ _ _ q356 rfl rfl rfl false false q383
                 have q385 := Oom.fuse_cancel _ _ _ _ _ _ q16 q8 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q386 := Oom.fuse_both _ _ _ _ _ _ q385 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                 have q387 := Oom.fuse_pos _ _ _ _ _ _ q386 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q251
                 let q388 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q66 (Oom.dot (Int.negSucc 0) q8 (Oom.dot (Int.negSucc 2000) q6 Oom.dotZ)))
                 have q389 := Oom.FM.Forward.constImp (Oom.Miss false q388) _ q387
                 have q390 := Oom.fuse_right _ _ _ _ _ _ q16 q6 (Int.negSucc 2000) (Int.negSucc 2000) rfl
                 have q391 := Oom.fuse_cancel _ _ _ _ _ _ q390 q67 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q392 := Oom.fuse_both _ _ _ _ _ _ q391 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                 have q393 := Oom.fuse_pos _ _ _ _ _ _ q121 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q117
                 have q394 := Oom.fuse_pos _ _ _ _ _ _ q104 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q393 q230
                 have q395 := Oom.fuse_pos _ _ _ _ _ _ q392 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q394 (Oom.FM.Forward.toHolds _ _ q380)
                 have q396 := Oom.FM.Forward.constImp (Oom.Miss false q388) _ q395
                 have q397 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q352 q384 q389 q396)
                 have q398 := Oom.fuse_cancel _ _ _ _ _ _ q337 q66 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q399 := Oom.fuse_both _ _ _ _ _ _ q398 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q400 := Oom.fuse_pos _ _ _ _ _ _ q399 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q397
                 have q401 := Oom.fuse_neg _ _ _ _ _ _ q347 rfl rfl rfl false false q400
                 have q402 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q342 q401)
                 have q403 := Oom.fuse_pos _ _ _ _ _ _ q339 rfl rfl rfl true _ Oom.miss_zero q402
                 have q404 := Oom.fuse_neg _ _ _ _ _ _ q335 rfl rfl rfl false false q403
                 have q405 := Oom.fuse_cancel _ _ _ _ _ _ q273 q4 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q406 := Oom.fuse_both _ _ _ _ _ _ q405 Oom.dotU (Int.negSucc 0) (Int.negSucc 18) (Int.negSucc 0) rfl
                 have q407 := Oom.fuse_pos _ _ _ _ _ _ q406 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q293
                 let q408 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q315 (Oom.dot (Int.negSucc 0) q8 (Oom.dot (Int.negSucc 2000) q6 q325)))
                 have q409 := Oom.FM.Forward.constImp (Oom.Miss false q408) _ q407
                 have q410 := Oom.fuse_right _ _ _ _ _ _ q390 q8 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q411 := Oom.fuse_cancel _ _ _ _ _ _ q410 q56 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q412 := Oom.fuse_both _ _ _ _ _ _ q411 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q413 := Oom.fuse_pos _ _ _ _ _ _ q254 rfl rfl rfl false _ q394 q251
                 have q414 := Oom.fuse_pos _ _ _ _ _ _ q412 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q413 q402
                 have q415 := Oom.FM.Forward.constImp (Oom.Miss false q408) _ q414
                 have q416 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q329 q404 q409 q415)
                 have q417 := Oom.fuse_cancel _ _ _ _ _ _ q311 q315 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q418 := Oom.fuse_both _ _ _ _ _ _ q417 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q419 := Oom.fuse_pos _ _ _ _ _ _ q418 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q416
                 have q420 := Oom.fuse_neg _ _ _ _ _ _ q323 rfl rfl rfl true true q419
                 have q424 := fun (q1 : Nat.lt (t.τ * Format.loadCap f) (∑ x : Vec t.k, Format.loadCap f)) => have q317 := (fun (q314 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q13 (Oom.dot
                   (Int.negSucc 0) q315 Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q315 q13 _ _ rfl) q314) :); have q421 := (Oom.FM.Forward.toHolds _ _
                   (Oom.FM.Forward.lift1 _ _ q317 q420) :); have q422 := (Oom.fuse_pos _ _ _ _ _ _ q313 rfl rfl rfl false _ Oom.miss_zero q421 :);
                   (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q13 (Oom.dot (Int.ofNat 1) q11 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.sum_bound _ _ _)) q308 q422 :)
                 exact Nat.le_of_not_gt q424)

set_option maxHeartbeats 4000000 in
/-- Stamp capacity suffices. -/
lemma backed : x.auction.Backed P.N P.L P.H P.tax := by
  apply x.auction.backed P.honest x.small
  · intro b
    change P.N * mass (x.net.ask x.row.web b) ≤ _
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := P.N * mass (Pattern.ask (net x) (Row.web (row x)) b)
     let q4 := Oom.L q2
     let q5 := Oom.L (mass (Pattern.ask (net x) (Row.web (row x)) b))
     let q6 := Oom.L P.N
     have q9 := fun (q3 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q4 (Oom.dot (Int.ofNat 1) q5 (Oom.dot (Int.ofNat 1) q6 Oom.dotZ))))) (q7 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
       (Int.negSucc 0) q4 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ q2 rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q4 _ _ _ (@Oom.Order.step _ _ q6 q5 _ _ rfl) rfl) q3) q7
     have q10 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
     let q11 := Oom.V c.M
     have q12 := Oom.fuse_right _ _ _ _ _ _ q10 q11 (Int.ofNat 2) (Int.negSucc 1) rfl
     let q13 := Oom.V c.dp
     have q14 := Oom.fuse_right _ _ _ _ _ _ q12 q13 (Int.ofNat 2002) (Int.negSucc 2001) rfl
     have q15 := Oom.fuse_left _ _ _ _ _ _ q14 q6 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q16 := Oom.fuse_left _ _ _ _ _ _ q15 q5 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q17 := Oom.fuse_cancel _ _ _ _ _ _ q16 q4 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q18 := Oom.fuse_both _ _ _ _ _ _ q17 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q19 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
     have q20 := Oom.fuse_both _ _ _ _ _ _ q19 q11 (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q21 := Oom.fuse_cancel _ _ _ _ _ _ q20 q13 (Int.negSucc 2001) (Int.ofNat 2002) rfl
     have q22 := Oom.fuse_left _ _ _ _ _ _ q21 q6 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q23 := Oom.fuse_cancel _ _ _ _ _ _ q22 q5 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q24 := Oom.fuse_both _ _ _ _ _ _ q23 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q25 := Oom.fuse_right _ _ _ _ _ _ q10 q11 (Int.ofNat 1) (Int.negSucc 0) rfl
     let q26 := Oom.L t.τ
     have q27 := Oom.fuse_left _ _ _ _ _ _ q25 q26 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q28 := Oom.fuse_cancel _ _ _ _ _ _ q27 q6 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q29 := Oom.fuse_both _ _ _ _ _ _ q28 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q30 := Oom.fuse_cancel _ _ _ _ _ _ q19 q11 (Int.negSucc 0) (Int.ofNat 1) rfl
     let q31 := Oom.L (2 ^ c.M)
     have q32 := Oom.fuse_cancel _ _ _ _ _ _ q30 q31 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q33 := Oom.fuse_both _ _ _ _ _ _ q32 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q34 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q31 (Oom.dot (Int.ofNat 1) q11 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.M)))
     have q35 := Oom.fuse_pos _ _ _ _ _ _ q33 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q34
     have q36 := Oom.fuse_left _ _ _ _ _ _ q25 q31 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q37 := Oom.fuse_cancel _ _ _ _ _ _ q36 (Oom.L c.M) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q38 := Oom.fuse_both _ _ _ _ _ _ q37 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q39 := Oom.fuse_neg _ _ _ _ _ _ q38 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q35
     have q40 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.M) (Oom.dot (Int.ofNat 1) q31 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Scale.M_upper c)) q39
     have q41 := Oom.fuse_cancel _ _ _ _ _ _ q30 (Oom.L c.M) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q42 := Oom.fuse_both _ _ _ _ _ _ q41 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q43 := Oom.fuse_pos _ _ _ _ _ _ q42 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q40)
     have q44 := Oom.fuse_left _ _ _ _ _ _ q25 (Oom.L c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q45 := Oom.fuse_cancel _ _ _ _ _ _ q44 q26 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q46 := Oom.fuse_both _ _ _ _ _ _ q45 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q47 := Oom.fuse_neg _ _ _ _ _ _ q46 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q43
     have q48 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q26 (Oom.dot (Int.ofNat 1) (Oom.L c.M) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (@Turn.small c f t)) q47
     have q49 := Oom.fuse_cancel _ _ _ _ _ _ q30 q26 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q50 := Oom.fuse_both _ _ _ _ _ _ q49 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q51 := Oom.fuse_pos _ _ _ _ _ _ q50 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q48)
     have q52 := Oom.fuse_neg _ _ _ _ _ _ q29 rfl rfl rfl false false q51
     have q53 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q6 (Oom.dot (Int.ofNat 1) q26 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (@Protocol.modest c f t P)) q52
     have q54 := Oom.fuse_cancel _ _ _ _ _ _ q30 q6 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q55 := Oom.fuse_both _ _ _ _ _ _ q54 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q56 := Oom.fuse_pos _ _ _ _ _ _ q55 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q53)
     have q57 := Oom.fuse_right _ _ _ _ _ _ q25 q13 (Int.ofNat 2002) (Int.negSucc 2001) rfl
     let q58 := Oom.L (t.τ * Format.loadCap f)
     have q59 := Oom.fuse_left _ _ _ _ _ _ q57 q58 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q60 := Oom.fuse_cancel _ _ _ _ _ _ q59 q5 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q61 := Oom.fuse_both _ _ _ _ _ _ q60 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     let q63 := Oom.L (Format.loadCap f)
     have q65 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (t.τ * Format.loadCap f))
     have q67 := fun (q62 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q58 (Oom.dot (Int.ofNat 1) q63 (Oom.dot (Int.ofNat 1) q26 Oom.dotZ))))) (q64 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
       (Int.negSucc 0) q58 Oom.dotZ))) => And.left q65 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q58 _ _ _ (@Oom.Order.step _ _ q26 q63 _ _ rfl) rfl) q62) q64
     have q68 := Oom.fuse_left _ _ _ _ _ _ q57 q26 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q69 := Oom.fuse_left _ _ _ _ _ _ q68 q63 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
     have q70 := Oom.fuse_cancel _ _ _ _ _ _ q69 q58 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q71 := Oom.fuse_both _ _ _ _ _ _ q70 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q72 := Oom.fuse_left _ _ _ _ _ _ q19 q11 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q73 := Oom.fuse_cancel _ _ _ _ _ _ q72 q13 (Int.negSucc 2001) (Int.ofNat 2002) rfl
     have q74 := Oom.fuse_left _ _ _ _ _ _ q73 q26 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q75 := Oom.fuse_cancel _ _ _ _ _ _ q74 q63 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q76 := Oom.fuse_both _ _ _ _ _ _ q75 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q77 := Oom.fuse_right _ _ _ _ _ _ q10 q13 (Int.ofNat 2002) (Int.negSucc 2001) rfl
     let q78 := c.p ^ shield 2001
     let q79 := Oom.L (f.progress * q78)
     have q80 := Oom.fuse_left _ _ _ _ _ _ q77 q79 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q81 := Oom.fuse_cancel _ _ _ _ _ _ q80 q63 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q82 := Oom.fuse_both _ _ _ _ _ _ q81 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     let q84 := Oom.L q78
     let q85 := Oom.L f.progress
     have q88 := fun (q83 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q79 (Oom.dot (Int.ofNat 1) q84 (Oom.dot (Int.ofNat 1) q85 Oom.dotZ))))) (q86 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
       (Int.negSucc 0) q79 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ q78 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q79 _ _ _ (@Oom.Order.step _ _ q85 q84 _ _ rfl) rfl) q83) q86
     have q89 := Oom.fuse_left _ _ _ _ _ _ q77 q85 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q90 := Oom.fuse_left _ _ _ _ _ _ q89 q84 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q91 := Oom.fuse_cancel _ _ _ _ _ _ q90 q79 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q92 := Oom.fuse_both _ _ _ _ _ _ q91 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q93 := Oom.fuse_both _ _ _ _ _ _ q19 q13 (Int.negSucc 2001) (Int.ofNat 2001) (Int.negSucc 0) rfl
     have q94 := Oom.fuse_left _ _ _ _ _ _ q93 q85 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q95 := Oom.fuse_cancel _ _ _ _ _ _ q94 q84 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q96 := Oom.fuse_both _ _ _ _ _ _ q95 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q97 := Oom.fuse_right _ _ _ _ _ _ q10 q13 (Int.ofNat 1) (Int.negSucc 0) rfl
     let q98 := Oom.L c.p
     have q99 := Oom.fuse_left _ _ _ _ _ _ q97 q98 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q100 := Oom.fuse_cancel _ _ _ _ _ _ q99 q85 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q101 := Oom.fuse_both _ _ _ _ _ _ q100 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q102 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.p_eq c))
     have q103 := Oom.fuse_cancel _ _ _ _ _ _ q19 q13 (Int.negSucc 0) (Int.ofNat 1) rfl
     let q104 := Oom.L (2 ^ c.dp)
     have q105 := Oom.fuse_cancel _ _ _ _ _ _ q103 q104 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q106 := Oom.fuse_both _ _ _ _ _ _ q105 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q107 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q104 (Oom.dot (Int.ofNat 1) q13 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dp)))
     have q108 := Oom.fuse_pos _ _ _ _ _ _ q106 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q107
     have q109 := Oom.fuse_left _ _ _ _ _ _ q97 q104 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q110 := Oom.fuse_cancel _ _ _ _ _ _ q109 q98 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q111 := Oom.fuse_both _ _ _ _ _ _ q110 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q112 := Oom.fuse_neg _ _ _ _ _ _ q111 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q108
     have q113 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q98 (Oom.dot (Int.ofNat 1) q104 Oom.dotZ)))) _ q102 q112
     have q114 := Oom.fuse_cancel _ _ _ _ _ _ q103 q98 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q115 := Oom.fuse_both _ _ _ _ _ _ q114 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q116 := Oom.fuse_pos _ _ _ _ _ _ q115 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q113)
     have q117 := Oom.fuse_neg _ _ _ _ _ _ q101 rfl rfl rfl false false q116
     have q118 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q85 (Oom.dot (Int.ofNat 1) q98 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (@Format.early c f)) q117
     have q119 := Oom.fuse_cancel _ _ _ _ _ _ q103 q85 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q120 := Oom.fuse_both _ _ _ _ _ _ q119 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q121 := Oom.fuse_pos _ _ _ _ _ _ q120 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q118)
     have q122 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ q78) _ (shield_eq 2001) (@Eq.refl Bool true)
     have q123 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2001)
     have q124 := Oom.fuse_right _ _ _ _ _ _ q123 q13 (Int.ofNat 2001) (Int.negSucc 0) rfl
     have q125 := Oom.fuse_left _ _ _ _ _ _ q124 q98 (Int.ofNat 2001) (Int.ofNat 1) rfl
     have q126 := Oom.fuse_cancel _ _ _ _ _ _ q125 q84 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q127 := Oom.fuse_both _ _ _ _ _ _ q126 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q128 := Oom.fuse_neg _ _ _ _ _ _ q127 rfl rfl rfl false false q116
     have q129 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2001) (Int.ofNat 1)
     have q130 := Oom.fuse_right _ _ _ _ _ _ q129 q11 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
       (Int.negSucc 2000999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
     have q131 := Oom.fuse_cancel _ _ _ _ _ _ q130 q13 (Int.negSucc 2000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q132 := Oom.fuse_both _ _ _ _ _ _ q131 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q135 := fun (q133 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q11 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.M_lower c)
       (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q11 _ _ rfl) q133)
     have q136 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
     have q137 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q136)
     have q138 := Oom.fuse_cancel _ _ _ _ _ _ q19 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q139 := Oom.fuse_both _ _ _ _ _ _ q138 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
     have q140 := Oom.fuse_pos _ _ _ _ _ _ q139 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q137
     have q141 := Oom.fuse_left _ _ _ _ _ _ q10 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q142 := Oom.fuse_cancel _ _ _ _ _ _ q141 q11 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q143 := Oom.fuse_both _ _ _ _ _ _ q142 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
     have q144 := Oom.fuse_neg _ _ _ _ _ _ q143 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q140
     have q145 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q135 q144)
     have q146 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
       (Int.ofNat 2001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
     have q147 := Oom.fuse_cancel _ _ _ _ _ _ q146 q11 (Int.negSucc 2000999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q148 := @Eq.refl ℤ (Int.negSucc 2001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
     have q149 := Oom.fuse_both _ _ _ _ _ _ q147 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q148
     have q150 := Oom.fuse_pos _ _ _ _ _ _ q149 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q145
     let q152 := Oom.V (shield 1000000000000000000 * c.S)
     have q154 := fun (q151 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q13 (Oom.dot (Int.negSucc 0) q152 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dp_lower c) (@Oom.Order.restore _ _ _ _
       (@Oom.Order.step _ _ q152 q13 _ _ rfl) q151)
     have q155 := Oom.fuse_right _ _ _ _ _ _ q10 q11 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
       (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) rfl
     have q156 := Oom.fuse_left _ _ _ _ _ _ q155 q152 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q157 := Oom.fuse_cancel _ _ _ _ _ _ q156 q13 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q158 := Oom.fuse_both _ _ _ _ _ _ q157 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q159 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
     have q160 := Oom.fuse_right _ _ _ _ _ _ q159 q11 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
       (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) rfl
     have q161 := Oom.fuse_left _ _ _ _ _ _ q160 (Oom.V c.S) (Int.negSucc 999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
     have q162 := Oom.fuse_cancel _ _ _ _ _ _ q161 q152 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q163 := Oom.fuse_both _ _ _ _ _ _ q162 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     let q165 := Oom.V (shield 1000000000000000000 * c.dS)
     have q167 := fun (q164 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.S) (Oom.dot (Int.negSucc 0) q165 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.S_lower c) (@Oom.Order.restore _ _ _ _
       (@Oom.Order.step _ _ q165 _ _ _ rfl) q164)
     have q168 := Oom.fuse_right _ _ _ _ _ _ q10 q11 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) rfl
     have q169 := Oom.fuse_left _ _ _ _ _ _ q168 q165 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q170 := Oom.fuse_cancel _ _ _ _ _ _ q169 (Oom.V c.S) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q171 := Oom.fuse_both _ _ _ _ _ _ q170 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q172 := Oom.fuse_right _ _ _ _ _ _ q159 q11 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) rfl
     have q173 := Oom.fuse_left _ _ _ _ _ _ q172 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
     have q174 := Oom.fuse_cancel _ _ _ _ _ _ q173 q165 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q175 := Oom.fuse_both _ _ _ _ _ _ q174 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     let q177 := Oom.V (shield 1000000000000000000 * c.R)
     have q179 := fun (q176 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) q177 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dS_lower c) (@Oom.Order.restore _ _ _ _
       (@Oom.Order.step _ _ q177 _ _ _ rfl) q176)
     have q180 := Oom.fuse_right _ _ _ _ _ _ q10 q11 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) rfl
     have q181 := Oom.fuse_left _ _ _ _ _ _ q180 q177 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q182 := Oom.fuse_cancel _ _ _ _ _ _ q181 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q183 := Oom.fuse_both _ _ _ _ _ _ q182 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q184 := Oom.fuse_right _ _ _ _ _ _ q159 q11 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
     have q185 := Oom.fuse_left _ _ _ _ _ _ q184 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
     have q186 := Oom.fuse_cancel _ _ _ _ _ _ q185 q177 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q187 := Oom.fuse_both _ _ _ _ _ _ q186 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     let q189 := Oom.V (shield 1000000000000000000 * c.R0)
     have q191 := fun (q188 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) q189 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R_lower c) (@Oom.Order.restore _ _ _ _
       (@Oom.Order.step _ _ q189 _ _ _ rfl) q188)
     have q192 := Oom.fuse_right _ _ _ _ _ _ q10 q11 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
     have q193 := Oom.fuse_left _ _ _ _ _ _ q192 q189 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q194 := Oom.fuse_cancel _ _ _ _ _ _ q193 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q195 := Oom.fuse_both _ _ _ _ _ _ q194 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q196 := Oom.fuse_right _ _ _ _ _ _ q159 q11 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
     have q197 := Oom.fuse_left _ _ _ _ _ _ q196 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
     have q198 := Oom.fuse_cancel _ _ _ _ _ _ q197 q189 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q199 := Oom.fuse_both _ _ _ _ _ _ q198 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     let q201 := Oom.V (shield 1000000000000000000 * c.M)
     have q203 := fun (q200 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) q201 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R0_lower c) (@Oom.Order.restore _ _ _ _
       (@Oom.Order.step _ _ q201 _ _ _ rfl) q200)
     have q204 := Oom.fuse_right _ _ _ _ _ _ q10 q11 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
     have q205 := Oom.fuse_left _ _ _ _ _ _ q204 q201 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q206 := Oom.fuse_cancel _ _ _ _ _ _ q205 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q207 := Oom.fuse_both _ _ _ _ _ _ q206 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q208 := Oom.fuse_cancel _ _ _ _ _ _ q19 q11 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
     have q209 := Oom.fuse_cancel _ _ _ _ _ _ q208 q201 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q210 := Oom.fuse_both _ _ _ _ _ _ q209 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q211 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q201 (Oom.dot (Int.negSucc 999999999999999999) q11 Oom.dotZ))) (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
       (shield_eq 1000000000000000000))
     have q212 := Oom.fuse_pos _ _ _ _ _ _ q210 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q211
     have q213 := Oom.fuse_neg _ _ _ _ _ _ q207 rfl rfl rfl false false q212
     have q214 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q203 q213)
     have q215 := Oom.fuse_cancel _ _ _ _ _ _ q208 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q216 := Oom.fuse_both _ _ _ _ _ _ q215 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q217 := Oom.fuse_pos _ _ _ _ _ _ q216 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q214
     have q218 := Oom.fuse_neg _ _ _ _ _ _ q199 rfl rfl rfl false false q217
     have q219 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q189 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R0) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
       (shield_eq 1000000000000000000)) q218
     have q220 := Oom.fuse_cancel _ _ _ _ _ _ q19 q11 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
     have q221 := Oom.fuse_cancel _ _ _ _ _ _ q220 q189 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q222 := Oom.fuse_both _ _ _ _ _ _ q221 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q223 := Oom.fuse_pos _ _ _ _ _ _ q222 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q219)
     have q224 := Oom.fuse_neg _ _ _ _ _ _ q195 rfl rfl rfl false false q223
     have q225 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q191 q224)
     have q226 := Oom.fuse_cancel _ _ _ _ _ _ q220 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q227 := Oom.fuse_both _ _ _ _ _ _ q226 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q228 := Oom.fuse_pos _ _ _ _ _ _ q227 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q225
     have q229 := Oom.fuse_neg _ _ _ _ _ _ q187 rfl rfl rfl false false q228
     have q230 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q177 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
       (shield_eq 1000000000000000000)) q229
     have q231 := Oom.fuse_cancel _ _ _ _ _ _ q19 q11 (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
     have q232 := Oom.fuse_cancel _ _ _ _ _ _ q231 q177 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q233 := Oom.fuse_both _ _ _ _ _ _ q232 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q234 := Oom.fuse_pos _ _ _ _ _ _ q233 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q230)
     have q235 := Oom.fuse_neg _ _ _ _ _ _ q183 rfl rfl rfl false false q234
     have q236 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q179 q235)
     have q237 := Oom.fuse_cancel _ _ _ _ _ _ q231 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q238 := Oom.fuse_both _ _ _ _ _ _ q237 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q239 := Oom.fuse_pos _ _ _ _ _ _ q238 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q236
     have q240 := Oom.fuse_neg _ _ _ _ _ _ q175 rfl rfl rfl false false q239
     have q241 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q165 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dS) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
       (shield_eq 1000000000000000000)) q240
     have q242 := Oom.fuse_cancel _ _ _ _ _ _ q19 q11 (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) rfl
     have q243 := Oom.fuse_cancel _ _ _ _ _ _ q242 q165 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q244 := Oom.fuse_both _ _ _ _ _ _ q243 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q245 := Oom.fuse_pos _ _ _ _ _ _ q244 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q241)
     have q246 := Oom.fuse_neg _ _ _ _ _ _ q171 rfl rfl rfl false false q245
     have q247 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q167 q246)
     have q248 := Oom.fuse_cancel _ _ _ _ _ _ q242 (Oom.V c.S) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q249 := Oom.fuse_both _ _ _ _ _ _ q248 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q250 := Oom.fuse_pos _ _ _ _ _ _ q249 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q247
     have q251 := Oom.fuse_neg _ _ _ _ _ _ q163 rfl rfl rfl false false q250
     have q252 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q152 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.S) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
       (shield_eq 1000000000000000000)) q251
     have q253 := Oom.fuse_cancel _ _ _ _ _ _ q19 q11 (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
       (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
     have q254 := Oom.fuse_cancel _ _ _ _ _ _ q253 q152 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q255 := Oom.fuse_both _ _ _ _ _ _ q254 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q256 := Oom.fuse_pos _ _ _ _ _ _ q255 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q252)
     have q257 := Oom.fuse_neg _ _ _ _ _ _ q158 rfl rfl rfl false false q256
     have q258 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q154 q257)
     have q259 := Oom.fuse_pos _ _ _ _ _ _ q132 rfl rfl rfl true _ q150 q258
     have q260 := Oom.fuse_right _ _ _ _ _ _ q10 q13 (Int.ofNat 2001) (Int.negSucc 2000) rfl
     have q261 := Oom.fuse_cancel _ _ _ _ _ _ q260 q84 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q262 := Oom.fuse_both _ _ _ _ _ _ q261 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
     have q263 := Oom.fuse_neg _ _ _ _ _ _ q262 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q259
     have q264 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q84 (Oom.dot (Int.ofNat 2001) q98 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
       (Int.negSucc 0) q84 Oom.dotZ))) _ q122 q128 q263
     have q265 := Oom.fuse_pos _ _ _ _ _ _ q96 rfl rfl rfl true _ q121 (Oom.FM.Forward.toHolds _ _ q264)
     have q266 := Oom.fuse_neg _ _ _ _ _ _ q92 rfl rfl rfl false false q265
     have q267 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2002) (Int.ofNat 1)
     have q268 := Oom.fuse_right _ _ _ _ _ _ q267 q11 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
       (Int.negSucc 2001999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
     have q269 := Oom.fuse_cancel _ _ _ _ _ _ q268 q13 (Int.negSucc 2001) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q270 := Oom.fuse_both _ _ _ _ _ _ q269 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q271 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
       (Int.ofNat 2002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
     have q272 := Oom.fuse_cancel _ _ _ _ _ _ q271 q11 (Int.negSucc 2001999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q273 := @Eq.refl ℤ (Int.negSucc 2002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
     have q274 := Oom.fuse_both _ _ _ _ _ _ q272 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q273
     have q275 := Oom.fuse_pos _ _ _ _ _ _ q274 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q145
     have q276 := Oom.fuse_pos _ _ _ _ _ _ q270 rfl rfl rfl true _ q275 q258
     have q277 := Oom.fuse_cancel _ _ _ _ _ _ q77 q79 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q278 := Oom.fuse_both _ _ _ _ _ _ q277 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
     have q279 := Oom.fuse_neg _ _ _ _ _ _ q278 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q276
     have q280 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q88 q266 q279)
     have q281 := Oom.fuse_cancel _ _ _ _ _ _ q19 q13 (Int.negSucc 2001) (Int.ofNat 2002) rfl
     have q282 := Oom.fuse_cancel _ _ _ _ _ _ q281 q79 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q283 := Oom.fuse_both _ _ _ _ _ _ q282 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q284 := Oom.fuse_pos _ _ _ _ _ _ q283 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q280
     have q285 := Oom.fuse_neg _ _ _ _ _ _ q82 rfl rfl rfl false false q284
     have q286 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q63 (Oom.dot (Int.ofNat 1) q79 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) q285
     have q287 := Oom.fuse_pos _ _ _ _ _ _ q76 rfl rfl rfl true _ q51 (Oom.FM.Forward.toHolds _ _ q286)
     have q288 := Oom.fuse_neg _ _ _ _ _ _ q71 rfl rfl rfl false false q287
     have q289 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
       (Int.ofNat 2002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000001)
     have q290 := Oom.fuse_cancel _ _ _ _ _ _ q289 q11 (Int.negSucc 2002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q291 := @Eq.refl ℤ (Int.negSucc 2002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000)
     have q292 := Oom.fuse_both _ _ _ _ _ _ q290 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q291
     have q293 := Oom.fuse_pos _ _ _ _ _ _ q292 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q145
     have q294 := Oom.fuse_both _ _ _ _ _ _ q267 q11 (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
       (Int.negSucc 2002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) rfl
     have q295 := Oom.fuse_cancel _ _ _ _ _ _ q294 q13 (Int.negSucc 2001) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q296 := Oom.fuse_both _ _ _ _ _ _ q295 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q297 := Oom.fuse_pos _ _ _ _ _ _ q296 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q293 q258
     have q298 := Oom.fuse_cancel _ _ _ _ _ _ q57 q58 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q299 := Oom.fuse_both _ _ _ _ _ _ q298 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q300 := Oom.fuse_neg _ _ _ _ _ _ q299 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q297
     have q301 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q67 q288 q300)
     have q302 := Oom.fuse_cancel _ _ _ _ _ _ q30 q13 (Int.negSucc 2001) (Int.ofNat 2002) rfl
     have q303 := Oom.fuse_cancel _ _ _ _ _ _ q302 q58 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q304 := Oom.fuse_both _ _ _ _ _ _ q303 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q305 := Oom.fuse_pos _ _ _ _ _ _ q304 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q301
     have q306 := Oom.fuse_neg _ _ _ _ _ _ q61 rfl rfl rfl false false q305
     have q307 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q5 (Oom.dot (Int.ofNat 1) q58 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@mass_le c f t P s x b)) q306
     have q308 := Oom.fuse_pos _ _ _ _ _ _ q24 rfl rfl rfl true _ q56 (Oom.FM.Forward.toHolds _ _ q307)
     have q309 := Oom.fuse_neg _ _ _ _ _ _ q18 rfl rfl rfl false false q308
     have q310 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002)
       (Int.ofNat 2002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000001)
     have q311 := Oom.fuse_cancel _ _ _ _ _ _ q310 q11 (Int.negSucc 2002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q312 := @Eq.refl ℤ (Int.negSucc 2002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000)
     have q313 := Oom.fuse_both _ _ _ _ _ _ q311 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q312
     have q314 := Oom.fuse_pos _ _ _ _ _ _ q313 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q145
     have q315 := Oom.fuse_both _ _ _ _ _ _ q267 q11 (Int.negSucc 1) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
       (Int.negSucc 2002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001) rfl
     have q316 := Oom.fuse_cancel _ _ _ _ _ _ q315 q13 (Int.negSucc 2001) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q317 := Oom.fuse_both _ _ _ _ _ _ q316 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q318 := Oom.fuse_pos _ _ _ _ _ _ q317 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q314 q258
     have q319 := Oom.fuse_cancel _ _ _ _ _ _ q14 q4 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q320 := Oom.fuse_both _ _ _ _ _ _ q319 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q321 := Oom.fuse_neg _ _ _ _ _ _ q320 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q318
     have q322 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2)
     have q323 := Oom.fuse_left _ _ _ _ _ _ q322 q11 (Int.ofNat 2) (Int.ofNat 1) rfl
     have q324 := Oom.fuse_both _ _ _ _ _ _ q323 q13 (Int.ofNat 2002) (Int.negSucc 2039) (Int.negSucc 18) rfl
     have q325 := Oom.fuse_cancel _ _ _ _ _ _ q324 q4 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q326 := Oom.fuse_both _ _ _ _ _ _ q325 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q327 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 19) (Int.ofNat 18999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
     have q328 := @Eq.refl ℤ (Int.negSucc 18999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998)
     have q329 := Oom.fuse_both _ _ _ _ _ _ q327 q11 (Int.ofNat 1) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q328
     have q330 := Oom.fuse_cancel _ _ _ _ _ _ q329 q13 (Int.negSucc 18) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q331 := Oom.fuse_both _ _ _ _ _ _ q330 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q332 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000)
     have q333 := Oom.fuse_cancel _ _ _ _ _ _ q332 q11 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q334 := Oom.fuse_both _ _ _ _ _ _ q333 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
     have q335 := Oom.fuse_pos _ _ _ _ _ _ q334 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q145
     have q336 := Oom.fuse_pos _ _ _ _ _ _ q331 rfl rfl rfl true _ q335 q258
     have q340 := Oom.fuse_right _ _ _ _ _ _ q10 q13 (Int.negSucc 2039) (Int.ofNat 2040) rfl
     have q341 := Oom.fuse_left _ _ _ _ _ _ q340 (Oom.L (cap c)) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q342 := Oom.fuse_cancel _ _ _ _ _ _ q341 q4 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q343 := Oom.fuse_both _ _ _ _ _ _ q342 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     let q345 := Oom.L (c.p ^ shield 2040)
     have q346 := Oom.eq_le _ (cap c) (@Eq.refl ℕ (c.p ^ shield 2040))
     have q348 := fun (q344 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (cap c)) (Oom.dot (Int.negSucc 0) q345 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ q346 (@Oom.Order.restore _ _ _ _
       (@Oom.Order.step _ _ q345 _ _ _ rfl) q344)
     have q349 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.p ^ shield 2040)) _ (shield_eq 2040) (@Eq.refl Bool true)
     have q350 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2040)
     have q351 := Oom.fuse_right _ _ _ _ _ _ q350 q13 (Int.negSucc 2039) (Int.ofNat 1) rfl
     have q352 := Oom.fuse_left _ _ _ _ _ _ q351 q98 (Int.negSucc 2039) (Int.negSucc 0) rfl
     have q353 := Oom.fuse_cancel _ _ _ _ _ _ q352 q345 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q354 := Oom.fuse_both _ _ _ _ _ _ q353 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q357 := fun (q355 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q98 (Oom.dot (Int.negSucc 0) q104 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.p_eq c)))
       (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q104 q98 _ _ rfl) q355)
     have q358 := Oom.fuse_right _ _ _ _ _ _ q10 q13 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q359 := Oom.fuse_left _ _ _ _ _ _ q358 q104 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q360 := Oom.fuse_cancel _ _ _ _ _ _ q359 q98 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q361 := Oom.fuse_both _ _ _ _ _ _ q360 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q362 := Oom.fuse_cancel _ _ _ _ _ _ q19 q13 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q363 := Oom.fuse_cancel _ _ _ _ _ _ q362 q104 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q364 := Oom.fuse_both _ _ _ _ _ _ q363 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q365 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q104 (Oom.dot (Int.negSucc 0) q13 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dp)))
     have q366 := Oom.fuse_pos _ _ _ _ _ _ q364 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q365
     have q367 := Oom.fuse_neg _ _ _ _ _ _ q361 rfl rfl rfl false false q366
     have q368 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q357 q367)
     have q369 := Oom.fuse_cancel _ _ _ _ _ _ q362 q98 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q370 := Oom.fuse_both _ _ _ _ _ _ q369 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q371 := Oom.fuse_pos _ _ _ _ _ _ q370 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q368
     have q372 := Oom.fuse_neg _ _ _ _ _ _ q354 rfl rfl rfl false false q371
     have q373 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q345 (Oom.dot (Int.negSucc 2039) q98 Oom.dotZ)))) _ q349 q372
     have q374 := Oom.fuse_cancel _ _ _ _ _ _ q19 q13 (Int.ofNat 2040) (Int.negSucc 2039) rfl
     have q375 := Oom.fuse_cancel _ _ _ _ _ _ q374 q345 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q376 := Oom.fuse_both _ _ _ _ _ _ q375 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q377 := Oom.fuse_pos _ _ _ _ _ _ q376 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q373)
     have q378 := Oom.fuse_left _ _ _ _ _ _ q340 q345 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q379 := Oom.fuse_cancel _ _ _ _ _ _ q378 (Oom.L (cap c)) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q380 := Oom.fuse_both _ _ _ _ _ _ q379 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q381 := Oom.fuse_neg _ _ _ _ _ _ q380 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q377
     have q382 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q348 q381)
     have q383 := Oom.fuse_cancel _ _ _ _ _ _ q374 (Oom.L (cap c)) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q384 := Oom.fuse_both _ _ _ _ _ _ q383 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q385 := Oom.fuse_pos _ _ _ _ _ _ q384 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q382
     have q386 := Oom.fuse_neg _ _ _ _ _ _ q343 rfl rfl rfl true true q385
     have q389 := fun (q1 : Nat.lt (cap c) q2) => have q339 := (fun (q337 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q4 (Oom.dot (Int.negSucc 0) (Oom.L (cap c)) Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q1)
       (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q4 _ _ rfl) q337) :); have q387 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q339 q386) :); have q388 := (Oom.fuse_pos _ _ _ _ _ _ q326 rfl rfl rfl false _ q336 q387 :);
       (Oom.FM.Forward.lift2 _ _ _ q9 q309 q321 q388 :)
     exact Nat.le_of_not_gt q389)
  · intro b
    change P.tax * mass (x.net.ask x.row.web b) ≤ _
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := P.tax * mass (Pattern.ask (net x) (Row.web (row x)) b)
     let q4 := Oom.L q2
     let q5 := Oom.L (mass (Pattern.ask (net x) (Row.web (row x)) b))
     let q6 := Oom.L P.tax
     have q9 := fun (q3 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q4 (Oom.dot (Int.ofNat 1) q5 (Oom.dot (Int.ofNat 1) q6 Oom.dotZ))))) (q7 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
       (Int.negSucc 0) q4 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ q2 rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q4 _ _ _ (@Oom.Order.step _ _ q6 q5 _ _ rfl) rfl) q3) q7
     have q10 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
     let q11 := Oom.V c.M
     have q12 := Oom.fuse_right _ _ _ _ _ _ q10 q11 (Int.ofNat 1) (Int.negSucc 0) rfl
     let q13 := Oom.V c.dp
     have q14 := Oom.fuse_right _ _ _ _ _ _ q12 q13 (Int.ofNat 2003) (Int.negSucc 2002) rfl
     have q15 := Oom.fuse_left _ _ _ _ _ _ q14 q6 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q16 := Oom.fuse_left _ _ _ _ _ _ q15 q5 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q17 := Oom.fuse_cancel _ _ _ _ _ _ q16 q4 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q18 := Oom.fuse_both _ _ _ _ _ _ q17 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q19 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
     have q20 := Oom.fuse_cancel _ _ _ _ _ _ q19 q11 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q21 := Oom.fuse_both _ _ _ _ _ _ q20 q13 (Int.negSucc 2002) (Int.ofNat 2002) (Int.negSucc 0) rfl
     have q22 := Oom.fuse_left _ _ _ _ _ _ q21 q6 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q23 := Oom.fuse_cancel _ _ _ _ _ _ q22 q5 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q24 := Oom.fuse_both _ _ _ _ _ _ q23 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q25 := Oom.fuse_right _ _ _ _ _ _ q10 q13 (Int.ofNat 1) (Int.negSucc 0) rfl
     let q26 := Oom.L c.p
     have q27 := Oom.fuse_left _ _ _ _ _ _ q25 q26 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q28 := Oom.fuse_cancel _ _ _ _ _ _ q27 q6 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q29 := Oom.fuse_both _ _ _ _ _ _ q28 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q30 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.p_eq c))
     have q31 := Oom.fuse_cancel _ _ _ _ _ _ q19 q13 (Int.negSucc 0) (Int.ofNat 1) rfl
     let q32 := Oom.L (2 ^ c.dp)
     have q33 := Oom.fuse_cancel _ _ _ _ _ _ q31 q32 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q34 := Oom.fuse_both _ _ _ _ _ _ q33 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q35 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q32 (Oom.dot (Int.ofNat 1) q13 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dp)))
     have q36 := Oom.fuse_pos _ _ _ _ _ _ q34 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q35
     have q37 := Oom.fuse_left _ _ _ _ _ _ q25 q32 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q38 := Oom.fuse_cancel _ _ _ _ _ _ q37 q26 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q39 := Oom.fuse_both _ _ _ _ _ _ q38 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q40 := Oom.fuse_neg _ _ _ _ _ _ q39 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q36
     have q41 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q26 (Oom.dot (Int.ofNat 1) q32 Oom.dotZ)))) _ q30 q40
     have q42 := Oom.fuse_cancel _ _ _ _ _ _ q31 q26 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q43 := Oom.fuse_both _ _ _ _ _ _ q42 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q44 := Oom.fuse_pos _ _ _ _ _ _ q43 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q41)
     have q45 := Oom.fuse_neg _ _ _ _ _ _ q29 rfl rfl rfl false false q44
     have q46 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q6 (Oom.dot (Int.ofNat 1) q26 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (@Protocol.small c f t P)) q45
     have q47 := Oom.fuse_cancel _ _ _ _ _ _ q31 q6 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q48 := Oom.fuse_both _ _ _ _ _ _ q47 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q49 := Oom.fuse_pos _ _ _ _ _ _ q48 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q46)
     have q50 := Oom.fuse_right _ _ _ _ _ _ q12 q13 (Int.ofNat 2002) (Int.negSucc 2001) rfl
     let q51 := Oom.L (t.τ * Format.loadCap f)
     have q52 := Oom.fuse_left _ _ _ _ _ _ q50 q51 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q53 := Oom.fuse_cancel _ _ _ _ _ _ q52 q5 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q54 := Oom.fuse_both _ _ _ _ _ _ q53 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     let q56 := Oom.L (Format.loadCap f)
     have q58 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (t.τ * Format.loadCap f))
     have q60 := fun (q55 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q51 (Oom.dot (Int.ofNat 1) q56 (Oom.dot (Int.ofNat 1) (Oom.L t.τ) Oom.dotZ))))) (q57 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
       (Oom.dot (Int.negSucc 0) q51 Oom.dotZ))) => And.left q58 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q51 _ _ _ (@Oom.Order.step _ _ _ q56 _ _ rfl) rfl) q55) q57
     have q61 := Oom.fuse_left _ _ _ _ _ _ q50 (Oom.L t.τ) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q62 := Oom.fuse_left _ _ _ _ _ _ q61 q56 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
     have q63 := Oom.fuse_cancel _ _ _ _ _ _ q62 q51 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q64 := Oom.fuse_both _ _ _ _ _ _ q63 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q65 := Oom.fuse_left _ _ _ _ _ _ q19 q11 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q66 := Oom.fuse_cancel _ _ _ _ _ _ q65 q13 (Int.negSucc 2001) (Int.ofNat 2002) rfl
     have q67 := Oom.fuse_left _ _ _ _ _ _ q66 (Oom.L t.τ) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q68 := Oom.fuse_cancel _ _ _ _ _ _ q67 q56 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q69 := Oom.fuse_both _ _ _ _ _ _ q68 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     let q70 := Oom.L (2 ^ c.M)
     have q71 := Oom.fuse_left _ _ _ _ _ _ q12 q70 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q72 := Oom.fuse_cancel _ _ _ _ _ _ q71 (Oom.L c.M) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q73 := Oom.fuse_both _ _ _ _ _ _ q72 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q74 := Oom.fuse_cancel _ _ _ _ _ _ q20 q70 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q75 := Oom.fuse_both _ _ _ _ _ _ q74 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q76 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q70 (Oom.dot (Int.ofNat 1) q11 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.M)))
     have q77 := Oom.fuse_pos _ _ _ _ _ _ q75 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q76
     have q78 := Oom.fuse_neg _ _ _ _ _ _ q73 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q77
     have q79 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.M) (Oom.dot (Int.ofNat 1) q70 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Scale.M_upper c)) q78
     have q80 := Oom.fuse_cancel _ _ _ _ _ _ q20 (Oom.L c.M) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q81 := Oom.fuse_both _ _ _ _ _ _ q80 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q82 := Oom.fuse_pos _ _ _ _ _ _ q81 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q79)
     have q83 := Oom.fuse_left _ _ _ _ _ _ q12 (Oom.L c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q84 := Oom.fuse_cancel _ _ _ _ _ _ q83 (Oom.L t.τ) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q85 := Oom.fuse_both _ _ _ _ _ _ q84 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q86 := Oom.fuse_neg _ _ _ _ _ _ q85 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q82
     have q87 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L t.τ) (Oom.dot (Int.ofNat 1) (Oom.L c.M) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (@Turn.small c f t)) q86
     have q88 := Oom.fuse_cancel _ _ _ _ _ _ q20 (Oom.L t.τ) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q89 := Oom.fuse_both _ _ _ _ _ _ q88 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q90 := Oom.fuse_pos _ _ _ _ _ _ q89 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q87)
     have q91 := Oom.fuse_right _ _ _ _ _ _ q10 q13 (Int.ofNat 2002) (Int.negSucc 2001) rfl
     let q92 := c.p ^ shield 2001
     let q93 := Oom.L (f.progress * q92)
     have q94 := Oom.fuse_left _ _ _ _ _ _ q91 q93 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q95 := Oom.fuse_cancel _ _ _ _ _ _ q94 q56 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q96 := Oom.fuse_both _ _ _ _ _ _ q95 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     let q98 := Oom.L q92
     let q99 := Oom.L f.progress
     have q102 := fun (q97 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q93 (Oom.dot (Int.ofNat 1) q98 (Oom.dot (Int.ofNat 1) q99 Oom.dotZ))))) (q100 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
       (Int.negSucc 0) q93 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ q92 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q93 _ _ _ (@Oom.Order.step _ _ q99 q98 _ _ rfl) rfl) q97) q100
     have q103 := Oom.fuse_left _ _ _ _ _ _ q91 q99 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q104 := Oom.fuse_left _ _ _ _ _ _ q103 q98 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q105 := Oom.fuse_cancel _ _ _ _ _ _ q104 q93 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q106 := Oom.fuse_both _ _ _ _ _ _ q105 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q107 := Oom.fuse_both _ _ _ _ _ _ q19 q13 (Int.negSucc 2001) (Int.ofNat 2001) (Int.negSucc 0) rfl
     have q108 := Oom.fuse_left _ _ _ _ _ _ q107 q99 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q109 := Oom.fuse_cancel _ _ _ _ _ _ q108 q98 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q110 := Oom.fuse_both _ _ _ _ _ _ q109 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q111 := Oom.fuse_cancel _ _ _ _ _ _ q27 q99 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q112 := Oom.fuse_both _ _ _ _ _ _ q111 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q113 := Oom.fuse_neg _ _ _ _ _ _ q112 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q44
     have q114 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q99 (Oom.dot (Int.ofNat 1) q26 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (@Format.early c f)) q113
     have q115 := Oom.fuse_cancel _ _ _ _ _ _ q31 q99 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q116 := Oom.fuse_both _ _ _ _ _ _ q115 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q117 := Oom.fuse_pos _ _ _ _ _ _ q116 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q114)
     have q118 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ q92) _ (shield_eq 2001) (@Eq.refl Bool true)
     have q119 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2001)
     have q120 := Oom.fuse_right _ _ _ _ _ _ q119 q13 (Int.ofNat 2001) (Int.negSucc 0) rfl
     have q121 := Oom.fuse_left _ _ _ _ _ _ q120 q26 (Int.ofNat 2001) (Int.ofNat 1) rfl
     have q122 := Oom.fuse_cancel _ _ _ _ _ _ q121 q98 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q123 := Oom.fuse_both _ _ _ _ _ _ q122 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q124 := Oom.fuse_neg _ _ _ _ _ _ q123 rfl rfl rfl false false q44
     have q125 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2001) (Int.ofNat 1)
     have q126 := Oom.fuse_right _ _ _ _ _ _ q125 q11 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
       (Int.negSucc 2000999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
     have q127 := Oom.fuse_cancel _ _ _ _ _ _ q126 q13 (Int.negSucc 2000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q128 := Oom.fuse_both _ _ _ _ _ _ q127 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q131 := fun (q129 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q11 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.M_lower c)
       (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q11 _ _ rfl) q129)
     have q132 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
     have q133 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q132)
     have q134 := Oom.fuse_cancel _ _ _ _ _ _ q19 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q135 := Oom.fuse_both _ _ _ _ _ _ q134 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
     have q136 := Oom.fuse_pos _ _ _ _ _ _ q135 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q133
     have q137 := Oom.fuse_left _ _ _ _ _ _ q10 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q138 := Oom.fuse_cancel _ _ _ _ _ _ q137 q11 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q139 := Oom.fuse_both _ _ _ _ _ _ q138 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
     have q140 := Oom.fuse_neg _ _ _ _ _ _ q139 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q136
     have q141 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q131 q140)
     have q142 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
       (Int.ofNat 2001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
     have q143 := Oom.fuse_cancel _ _ _ _ _ _ q142 q11 (Int.negSucc 2000999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q144 := @Eq.refl ℤ (Int.negSucc 2001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
     have q145 := Oom.fuse_both _ _ _ _ _ _ q143 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q144
     have q146 := Oom.fuse_pos _ _ _ _ _ _ q145 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q141
     let q148 := Oom.V (shield 1000000000000000000 * c.S)
     have q150 := fun (q147 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q13 (Oom.dot (Int.negSucc 0) q148 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dp_lower c) (@Oom.Order.restore _ _ _ _
       (@Oom.Order.step _ _ q148 q13 _ _ rfl) q147)
     have q151 := Oom.fuse_right _ _ _ _ _ _ q10 q11 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
       (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) rfl
     have q152 := Oom.fuse_left _ _ _ _ _ _ q151 q148 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q153 := Oom.fuse_cancel _ _ _ _ _ _ q152 q13 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q154 := Oom.fuse_both _ _ _ _ _ _ q153 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q155 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
     have q156 := Oom.fuse_right _ _ _ _ _ _ q155 q11 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
       (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) rfl
     have q157 := Oom.fuse_left _ _ _ _ _ _ q156 (Oom.V c.S) (Int.negSucc 999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
     have q158 := Oom.fuse_cancel _ _ _ _ _ _ q157 q148 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q159 := Oom.fuse_both _ _ _ _ _ _ q158 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     let q161 := Oom.V (shield 1000000000000000000 * c.dS)
     have q163 := fun (q160 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.S) (Oom.dot (Int.negSucc 0) q161 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.S_lower c) (@Oom.Order.restore _ _ _ _
       (@Oom.Order.step _ _ q161 _ _ _ rfl) q160)
     have q164 := Oom.fuse_right _ _ _ _ _ _ q10 q11 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) rfl
     have q165 := Oom.fuse_left _ _ _ _ _ _ q164 q161 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q166 := Oom.fuse_cancel _ _ _ _ _ _ q165 (Oom.V c.S) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q167 := Oom.fuse_both _ _ _ _ _ _ q166 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q168 := Oom.fuse_right _ _ _ _ _ _ q155 q11 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) rfl
     have q169 := Oom.fuse_left _ _ _ _ _ _ q168 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
     have q170 := Oom.fuse_cancel _ _ _ _ _ _ q169 q161 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q171 := Oom.fuse_both _ _ _ _ _ _ q170 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     let q173 := Oom.V (shield 1000000000000000000 * c.R)
     have q175 := fun (q172 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) q173 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dS_lower c) (@Oom.Order.restore _ _ _ _
       (@Oom.Order.step _ _ q173 _ _ _ rfl) q172)
     have q176 := Oom.fuse_right _ _ _ _ _ _ q10 q11 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) rfl
     have q177 := Oom.fuse_left _ _ _ _ _ _ q176 q173 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q178 := Oom.fuse_cancel _ _ _ _ _ _ q177 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q179 := Oom.fuse_both _ _ _ _ _ _ q178 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q180 := Oom.fuse_right _ _ _ _ _ _ q155 q11 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
     have q181 := Oom.fuse_left _ _ _ _ _ _ q180 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
     have q182 := Oom.fuse_cancel _ _ _ _ _ _ q181 q173 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q183 := Oom.fuse_both _ _ _ _ _ _ q182 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     let q185 := Oom.V (shield 1000000000000000000 * c.R0)
     have q187 := fun (q184 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) q185 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R_lower c) (@Oom.Order.restore _ _ _ _
       (@Oom.Order.step _ _ q185 _ _ _ rfl) q184)
     have q188 := Oom.fuse_right _ _ _ _ _ _ q10 q11 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
     have q189 := Oom.fuse_left _ _ _ _ _ _ q188 q185 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q190 := Oom.fuse_cancel _ _ _ _ _ _ q189 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q191 := Oom.fuse_both _ _ _ _ _ _ q190 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q192 := Oom.fuse_right _ _ _ _ _ _ q155 q11 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
     have q193 := Oom.fuse_left _ _ _ _ _ _ q192 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
     have q194 := Oom.fuse_cancel _ _ _ _ _ _ q193 q185 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q195 := Oom.fuse_both _ _ _ _ _ _ q194 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     let q197 := Oom.V (shield 1000000000000000000 * c.M)
     have q199 := fun (q196 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) q197 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R0_lower c) (@Oom.Order.restore _ _ _ _
       (@Oom.Order.step _ _ q197 _ _ _ rfl) q196)
     have q200 := Oom.fuse_right _ _ _ _ _ _ q10 q11 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
     have q201 := Oom.fuse_left _ _ _ _ _ _ q200 q197 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q202 := Oom.fuse_cancel _ _ _ _ _ _ q201 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q203 := Oom.fuse_both _ _ _ _ _ _ q202 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q204 := Oom.fuse_cancel _ _ _ _ _ _ q19 q11 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
     have q205 := Oom.fuse_cancel _ _ _ _ _ _ q204 q197 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q206 := Oom.fuse_both _ _ _ _ _ _ q205 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q207 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q197 (Oom.dot (Int.negSucc 999999999999999999) q11 Oom.dotZ))) (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
       (shield_eq 1000000000000000000))
     have q208 := Oom.fuse_pos _ _ _ _ _ _ q206 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q207
     have q209 := Oom.fuse_neg _ _ _ _ _ _ q203 rfl rfl rfl false false q208
     have q210 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q199 q209)
     have q211 := Oom.fuse_cancel _ _ _ _ _ _ q204 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q212 := Oom.fuse_both _ _ _ _ _ _ q211 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q213 := Oom.fuse_pos _ _ _ _ _ _ q212 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q210
     have q214 := Oom.fuse_neg _ _ _ _ _ _ q195 rfl rfl rfl false false q213
     have q215 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q185 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R0) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
       (shield_eq 1000000000000000000)) q214
     have q216 := Oom.fuse_cancel _ _ _ _ _ _ q19 q11 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
     have q217 := Oom.fuse_cancel _ _ _ _ _ _ q216 q185 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q218 := Oom.fuse_both _ _ _ _ _ _ q217 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q219 := Oom.fuse_pos _ _ _ _ _ _ q218 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q215)
     have q220 := Oom.fuse_neg _ _ _ _ _ _ q191 rfl rfl rfl false false q219
     have q221 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q187 q220)
     have q222 := Oom.fuse_cancel _ _ _ _ _ _ q216 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q223 := Oom.fuse_both _ _ _ _ _ _ q222 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q224 := Oom.fuse_pos _ _ _ _ _ _ q223 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q221
     have q225 := Oom.fuse_neg _ _ _ _ _ _ q183 rfl rfl rfl false false q224
     have q226 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q173 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
       (shield_eq 1000000000000000000)) q225
     have q227 := Oom.fuse_cancel _ _ _ _ _ _ q19 q11 (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
     have q228 := Oom.fuse_cancel _ _ _ _ _ _ q227 q173 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q229 := Oom.fuse_both _ _ _ _ _ _ q228 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q230 := Oom.fuse_pos _ _ _ _ _ _ q229 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q226)
     have q231 := Oom.fuse_neg _ _ _ _ _ _ q179 rfl rfl rfl false false q230
     have q232 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q175 q231)
     have q233 := Oom.fuse_cancel _ _ _ _ _ _ q227 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q234 := Oom.fuse_both _ _ _ _ _ _ q233 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q235 := Oom.fuse_pos _ _ _ _ _ _ q234 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q232
     have q236 := Oom.fuse_neg _ _ _ _ _ _ q171 rfl rfl rfl false false q235
     have q237 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q161 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dS) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
       (shield_eq 1000000000000000000)) q236
     have q238 := Oom.fuse_cancel _ _ _ _ _ _ q19 q11 (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) rfl
     have q239 := Oom.fuse_cancel _ _ _ _ _ _ q238 q161 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q240 := Oom.fuse_both _ _ _ _ _ _ q239 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q241 := Oom.fuse_pos _ _ _ _ _ _ q240 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q237)
     have q242 := Oom.fuse_neg _ _ _ _ _ _ q167 rfl rfl rfl false false q241
     have q243 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q163 q242)
     have q244 := Oom.fuse_cancel _ _ _ _ _ _ q238 (Oom.V c.S) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q245 := Oom.fuse_both _ _ _ _ _ _ q244 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q246 := Oom.fuse_pos _ _ _ _ _ _ q245 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q243
     have q247 := Oom.fuse_neg _ _ _ _ _ _ q159 rfl rfl rfl false false q246
     have q248 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q148 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.S) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
       (shield_eq 1000000000000000000)) q247
     have q249 := Oom.fuse_cancel _ _ _ _ _ _ q19 q11 (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
       (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
     have q250 := Oom.fuse_cancel _ _ _ _ _ _ q249 q148 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q251 := Oom.fuse_both _ _ _ _ _ _ q250 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q252 := Oom.fuse_pos _ _ _ _ _ _ q251 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q248)
     have q253 := Oom.fuse_neg _ _ _ _ _ _ q154 rfl rfl rfl false false q252
     have q254 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q150 q253)
     have q255 := Oom.fuse_pos _ _ _ _ _ _ q128 rfl rfl rfl true _ q146 q254
     have q256 := Oom.fuse_right _ _ _ _ _ _ q10 q13 (Int.ofNat 2001) (Int.negSucc 2000) rfl
     have q257 := Oom.fuse_cancel _ _ _ _ _ _ q256 q98 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q258 := Oom.fuse_both _ _ _ _ _ _ q257 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
     have q259 := Oom.fuse_neg _ _ _ _ _ _ q258 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q255
     have q260 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q98 (Oom.dot (Int.ofNat 2001) q26 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
       (Int.negSucc 0) q98 Oom.dotZ))) _ q118 q124 q259
     have q261 := Oom.fuse_pos _ _ _ _ _ _ q110 rfl rfl rfl true _ q117 (Oom.FM.Forward.toHolds _ _ q260)
     have q262 := Oom.fuse_neg _ _ _ _ _ _ q106 rfl rfl rfl false false q261
     have q263 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2002) (Int.ofNat 1)
     have q264 := Oom.fuse_right _ _ _ _ _ _ q263 q11 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
       (Int.negSucc 2001999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
     have q265 := Oom.fuse_cancel _ _ _ _ _ _ q264 q13 (Int.negSucc 2001) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q266 := Oom.fuse_both _ _ _ _ _ _ q265 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q267 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
       (Int.ofNat 2002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
     have q268 := Oom.fuse_cancel _ _ _ _ _ _ q267 q11 (Int.negSucc 2001999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q269 := @Eq.refl ℤ (Int.negSucc 2002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
     have q270 := Oom.fuse_both _ _ _ _ _ _ q268 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q269
     have q271 := Oom.fuse_pos _ _ _ _ _ _ q270 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q141
     have q272 := Oom.fuse_pos _ _ _ _ _ _ q266 rfl rfl rfl true _ q271 q254
     have q273 := Oom.fuse_cancel _ _ _ _ _ _ q91 q93 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q274 := Oom.fuse_both _ _ _ _ _ _ q273 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
     have q275 := Oom.fuse_neg _ _ _ _ _ _ q274 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q272
     have q276 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q102 q262 q275)
     have q277 := Oom.fuse_cancel _ _ _ _ _ _ q19 q13 (Int.negSucc 2001) (Int.ofNat 2002) rfl
     have q278 := Oom.fuse_cancel _ _ _ _ _ _ q277 q93 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q279 := Oom.fuse_both _ _ _ _ _ _ q278 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q280 := Oom.fuse_pos _ _ _ _ _ _ q279 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q276
     have q281 := Oom.fuse_neg _ _ _ _ _ _ q96 rfl rfl rfl false false q280
     have q282 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q56 (Oom.dot (Int.ofNat 1) q93 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) q281
     have q283 := Oom.fuse_pos _ _ _ _ _ _ q69 rfl rfl rfl true _ q90 (Oom.FM.Forward.toHolds _ _ q282)
     have q284 := Oom.fuse_neg _ _ _ _ _ _ q64 rfl rfl rfl false false q283
     have q285 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
       (Int.ofNat 2002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000001)
     have q286 := Oom.fuse_cancel _ _ _ _ _ _ q285 q11 (Int.negSucc 2002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q287 := @Eq.refl ℤ (Int.negSucc 2002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000)
     have q288 := Oom.fuse_both _ _ _ _ _ _ q286 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q287
     have q289 := Oom.fuse_pos _ _ _ _ _ _ q288 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q141
     have q290 := Oom.fuse_both _ _ _ _ _ _ q263 q11 (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
       (Int.negSucc 2002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) rfl
     have q291 := Oom.fuse_cancel _ _ _ _ _ _ q290 q13 (Int.negSucc 2001) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q292 := Oom.fuse_both _ _ _ _ _ _ q291 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q293 := Oom.fuse_pos _ _ _ _ _ _ q292 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q289 q254
     have q294 := Oom.fuse_cancel _ _ _ _ _ _ q50 q51 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q295 := Oom.fuse_both _ _ _ _ _ _ q294 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q296 := Oom.fuse_neg _ _ _ _ _ _ q295 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q293
     have q297 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q60 q284 q296)
     have q298 := Oom.fuse_cancel _ _ _ _ _ _ q20 q13 (Int.negSucc 2001) (Int.ofNat 2002) rfl
     have q299 := Oom.fuse_cancel _ _ _ _ _ _ q298 q51 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q300 := Oom.fuse_both _ _ _ _ _ _ q299 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q301 := Oom.fuse_pos _ _ _ _ _ _ q300 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q297
     have q302 := Oom.fuse_neg _ _ _ _ _ _ q54 rfl rfl rfl false false q301
     have q303 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q5 (Oom.dot (Int.ofNat 1) q51 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@mass_le c f t P s x b)) q302
     have q304 := Oom.fuse_pos _ _ _ _ _ _ q24 rfl rfl rfl true _ q49 (Oom.FM.Forward.toHolds _ _ q303)
     have q305 := Oom.fuse_neg _ _ _ _ _ _ q18 rfl rfl rfl false false q304
     have q306 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2003) (Int.ofNat 1)
     have q307 := Oom.fuse_both _ _ _ _ _ _ q306 q11 (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
       (Int.negSucc 2003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) rfl
     have q308 := Oom.fuse_cancel _ _ _ _ _ _ q307 q13 (Int.negSucc 2002) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q309 := Oom.fuse_both _ _ _ _ _ _ q308 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q310 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
       (Int.ofNat 2003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000001)
     have q311 := Oom.fuse_cancel _ _ _ _ _ _ q310 q11 (Int.negSucc 2003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q312 := @Eq.refl ℤ (Int.negSucc 2003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000)
     have q313 := Oom.fuse_both _ _ _ _ _ _ q311 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q312
     have q314 := Oom.fuse_pos _ _ _ _ _ _ q313 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q141
     have q315 := Oom.fuse_pos _ _ _ _ _ _ q309 rfl rfl rfl true _ q314 q254
     have q316 := Oom.fuse_cancel _ _ _ _ _ _ q14 q4 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q317 := Oom.fuse_both _ _ _ _ _ _ q316 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q318 := Oom.fuse_neg _ _ _ _ _ _ q317 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q315
     have q319 := Oom.fuse_left _ _ _ _ _ _ q19 q11 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q320 := Oom.fuse_both _ _ _ _ _ _ q319 q13 (Int.ofNat 2003) (Int.negSucc 2039) (Int.negSucc 36) rfl
     have q321 := Oom.fuse_cancel _ _ _ _ _ _ q320 q4 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q322 := Oom.fuse_both _ _ _ _ _ _ q321 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q323 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 37) (Int.ofNat 36999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
     have q324 := @Eq.refl ℤ (Int.negSucc 36999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998)
     have q325 := Oom.fuse_both _ _ _ _ _ _ q323 q11 (Int.ofNat 1) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q324
     have q326 := Oom.fuse_cancel _ _ _ _ _ _ q325 q13 (Int.negSucc 36) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q327 := Oom.fuse_both _ _ _ _ _ _ q326 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q328 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000)
     have q329 := Oom.fuse_cancel _ _ _ _ _ _ q328 q11 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q330 := Oom.fuse_both _ _ _ _ _ _ q329 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
     have q331 := Oom.fuse_pos _ _ _ _ _ _ q330 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q141
     have q332 := Oom.fuse_pos _ _ _ _ _ _ q327 rfl rfl rfl true _ q331 q254
     have q336 := Oom.fuse_right _ _ _ _ _ _ q10 q13 (Int.negSucc 2039) (Int.ofNat 2040) rfl
     have q337 := Oom.fuse_left _ _ _ _ _ _ q336 (Oom.L (cap c)) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q338 := Oom.fuse_cancel _ _ _ _ _ _ q337 q4 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q339 := Oom.fuse_both _ _ _ _ _ _ q338 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     let q341 := Oom.L (c.p ^ shield 2040)
     have q342 := Oom.eq_le _ (cap c) (@Eq.refl ℕ (c.p ^ shield 2040))
     have q344 := fun (q340 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (cap c)) (Oom.dot (Int.negSucc 0) q341 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ q342 (@Oom.Order.restore _ _ _ _
       (@Oom.Order.step _ _ q341 _ _ _ rfl) q340)
     have q345 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.p ^ shield 2040)) _ (shield_eq 2040) (@Eq.refl Bool true)
     have q346 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2040)
     have q347 := Oom.fuse_right _ _ _ _ _ _ q346 q13 (Int.negSucc 2039) (Int.ofNat 1) rfl
     have q348 := Oom.fuse_left _ _ _ _ _ _ q347 q26 (Int.negSucc 2039) (Int.negSucc 0) rfl
     have q349 := Oom.fuse_cancel _ _ _ _ _ _ q348 q341 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q350 := Oom.fuse_both _ _ _ _ _ _ q349 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q353 := fun (q351 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q26 (Oom.dot (Int.negSucc 0) q32 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.p_eq c)))
       (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q32 q26 _ _ rfl) q351)
     have q354 := Oom.fuse_right _ _ _ _ _ _ q10 q13 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q355 := Oom.fuse_left _ _ _ _ _ _ q354 q32 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q356 := Oom.fuse_cancel _ _ _ _ _ _ q355 q26 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q357 := Oom.fuse_both _ _ _ _ _ _ q356 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q358 := Oom.fuse_cancel _ _ _ _ _ _ q19 q13 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q359 := Oom.fuse_cancel _ _ _ _ _ _ q358 q32 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q360 := Oom.fuse_both _ _ _ _ _ _ q359 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q361 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q32 (Oom.dot (Int.negSucc 0) q13 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dp)))
     have q362 := Oom.fuse_pos _ _ _ _ _ _ q360 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q361
     have q363 := Oom.fuse_neg _ _ _ _ _ _ q357 rfl rfl rfl false false q362
     have q364 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q353 q363)
     have q365 := Oom.fuse_cancel _ _ _ _ _ _ q358 q26 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q366 := Oom.fuse_both _ _ _ _ _ _ q365 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q367 := Oom.fuse_pos _ _ _ _ _ _ q366 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q364
     have q368 := Oom.fuse_neg _ _ _ _ _ _ q350 rfl rfl rfl false false q367
     have q369 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q341 (Oom.dot (Int.negSucc 2039) q26 Oom.dotZ)))) _ q345 q368
     have q370 := Oom.fuse_cancel _ _ _ _ _ _ q19 q13 (Int.ofNat 2040) (Int.negSucc 2039) rfl
     have q371 := Oom.fuse_cancel _ _ _ _ _ _ q370 q341 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q372 := Oom.fuse_both _ _ _ _ _ _ q371 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q373 := Oom.fuse_pos _ _ _ _ _ _ q372 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q369)
     have q374 := Oom.fuse_left _ _ _ _ _ _ q336 q341 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q375 := Oom.fuse_cancel _ _ _ _ _ _ q374 (Oom.L (cap c)) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q376 := Oom.fuse_both _ _ _ _ _ _ q375 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q377 := Oom.fuse_neg _ _ _ _ _ _ q376 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q373
     have q378 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q344 q377)
     have q379 := Oom.fuse_cancel _ _ _ _ _ _ q370 (Oom.L (cap c)) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q380 := Oom.fuse_both _ _ _ _ _ _ q379 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q381 := Oom.fuse_pos _ _ _ _ _ _ q380 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q378
     have q382 := Oom.fuse_neg _ _ _ _ _ _ q339 rfl rfl rfl true true q381
     have q385 := fun (q1 : Nat.lt (cap c) q2) => have q335 := (fun (q333 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q4 (Oom.dot (Int.negSucc 0) (Oom.L (cap c)) Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q1)
       (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q4 _ _ rfl) q333) :); have q383 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q335 q382) :); have q384 := (Oom.fuse_pos _ _ _ _ _ _ q322 rfl rfl rfl false _ q332 q383 :);
       (Oom.FM.Forward.lift2 _ _ _ q9 q305 q318 q384 :)
     exact Nat.le_of_not_gt q385)

lemma fair (z) (hz : x.auction.accepts z) (b) :
    Fair P.N P.tax (x.net.layout b.1) (x.net.ask x.row.web b) ((x.swap z).fee b) :=
  (x.backed b).fair (z b) (hz b)

set_option maxHeartbeats 4000000 in
/-- Cell pile bound maintains load cap and suffices for digit expansion. -/
lemma pile (z) (hz : x.auction.accepts z) (w) :
    ((x.swap z).batch w).pile ≤ t.next.loadCap := by
  have h (b : t.Box) :
      x.net.pile x.row.web (x.swap z).fee b ≤ 4 * t.τ ^ 2 * f.loadCap := by
    unfold Pattern.pile
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := t.τ ^ 2
     let q3 := 4 * q2 * Format.loadCap f
     let q4 := mass (Pattern.ask (net x) (Row.web (row x)) b)
     let q5 := Finset.sum univ (Exchange.fee (swap x z) b).width
     let q6 := 2 * q5
     let q7 := q4 + q6
     have q8 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
     let q9 := Oom.L t.τ
     have q10 := Oom.fuse_right _ _ _ _ _ _ q8 q9 (Int.negSucc 1) (Int.negSucc 1) rfl
     let q11 := Oom.V c.dp
     have q12 := Oom.fuse_right _ _ _ _ _ _ q10 q11 (Int.negSucc 2000) (Int.negSucc 2000) rfl
     let q13 := Oom.L f.progress
     have q14 := Oom.fuse_right _ _ _ _ _ _ q12 q13 (Int.negSucc 0) (Int.negSucc 0) rfl
     let q15 := Oom.L q4
     have q16 := Oom.fuse_left _ _ _ _ _ _ q14 q15 (Int.ofNat 1) (Int.ofNat 1) rfl
     let q17 := Oom.L q7
     have q18 := Oom.fuse_cancel _ _ _ _ _ _ q16 q17 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q19 := Oom.fuse_both _ _ _ _ _ _ q18 Oom.dotU (Int.ofNat 1) (Int.negSucc 1) (Int.negSucc 0) rfl
     have q20 := Oom.fuse_both _ _ _ _ _ _ q8 q9 (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q21 := Oom.fuse_cancel _ _ _ _ _ _ q20 q11 (Int.negSucc 2000) (Int.ofNat 2001) rfl
     have q22 := Oom.fuse_cancel _ _ _ _ _ _ q21 q13 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q23 := Oom.fuse_cancel _ _ _ _ _ _ q22 q15 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q24 := Oom.fuse_both _ _ _ _ _ _ q23 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
     have q25 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 20)
     have q26 := Oom.fuse_cancel _ _ _ _ _ _ q25 q9 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q27 := Oom.fuse_both _ _ _ _ _ _ q26 Oom.dotU (Int.negSucc 0) (Int.negSucc 18) (Int.negSucc 0) rfl
     have q30 := fun (q28 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q9 (Oom.dot (Int.negSucc 0) (Oom.L (shield 1000000)) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (@ample c f t) (@Oom.Order.restore _ _ _ _
       (@Oom.Order.step _ _ _ q9 _ _ rfl) q28)
     have q31 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
     have q32 := Oom.fuse_left _ _ _ _ _ _ q31 (Oom.L (shield 1000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q33 := Oom.fuse_cancel _ _ _ _ _ _ q32 q9 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q34 := Oom.fuse_both _ _ _ _ _ _ q33 Oom.dotU (Int.ofNat 0) (Int.negSucc 18) (Int.ofNat 19) (@Eq.refl ℤ (Int.ofNat 19))
     have q35 := Oom.fuse_cancel _ _ _ _ _ _ q8 (Oom.L (shield 1000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q36 := Oom.fuse_both _ _ _ _ _ _ q35 Oom.dotU (Int.ofNat 19) (Int.negSucc 18) (Int.ofNat 0) rfl
     have q37 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 18) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 1000000)) Oom.dotZ)) (Oom.Laws.L_num_lo _ _ (shield_eq 1000000) 19 rfl)
     have q38 := Oom.fuse_pos _ _ _ _ _ _ q36 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q37
     have q39 := Oom.fuse_neg _ _ _ _ _ _ q34 rfl rfl rfl false false q38
     have q40 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q30 q39)
     have q41 := Oom.fuse_pos _ _ _ _ _ _ q27 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q40
     have q42 := Oom.fuse_right _ _ _ _ _ _ q31 q9 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q43 := Oom.fuse_right _ _ _ _ _ _ q42 q11 (Int.ofNat 2001) (Int.negSucc 2000) rfl
     have q44 := Oom.fuse_right _ _ _ _ _ _ q43 q13 (Int.ofNat 1) (Int.negSucc 0) rfl
     let q45 := Oom.L (t.τ * Format.loadCap f)
     have q46 := Oom.fuse_left _ _ _ _ _ _ q44 q45 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
     have q47 := Oom.fuse_cancel _ _ _ _ _ _ q46 q15 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q48 := Oom.fuse_both _ _ _ _ _ _ q47 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q49 := Oom.fuse_cancel _ _ _ _ _ _ q8 q9 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q50 := Oom.fuse_cancel _ _ _ _ _ _ q49 q11 (Int.negSucc 2000) (Int.ofNat 2001) rfl
     have q51 := Oom.fuse_cancel _ _ _ _ _ _ q50 q13 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q52 := Oom.fuse_cancel _ _ _ _ _ _ q51 q45 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q53 := Oom.fuse_both _ _ _ _ _ _ q52 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     let q55 := Oom.L (Format.loadCap f)
     have q57 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (t.τ * Format.loadCap f))
     have q59 := fun (q54 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q45 (Oom.dot (Int.ofNat 1) q55 (Oom.dot (Int.ofNat 1) q9 Oom.dotZ))))) (q56 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
       (Int.negSucc 0) q45 Oom.dotZ))) => And.left q57 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q45 _ _ _ (@Oom.Order.step _ _ q9 q55 _ _ rfl) rfl) q54) q56
     have q60 := Oom.fuse_cancel _ _ _ _ _ _ q31 q9 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q61 := Oom.fuse_right _ _ _ _ _ _ q60 q11 (Int.ofNat 2001) (Int.negSucc 2000) rfl
     have q62 := Oom.fuse_right _ _ _ _ _ _ q61 q13 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q63 := Oom.fuse_left _ _ _ _ _ _ q62 q55 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
     have q64 := Oom.fuse_cancel _ _ _ _ _ _ q63 q45 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q65 := Oom.fuse_both _ _ _ _ _ _ q64 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q66 := Oom.fuse_cancel _ _ _ _ _ _ q8 q11 (Int.negSucc 2000) (Int.ofNat 2001) rfl
     have q67 := Oom.fuse_cancel _ _ _ _ _ _ q66 q13 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q68 := Oom.fuse_cancel _ _ _ _ _ _ q67 q55 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q69 := Oom.fuse_both _ _ _ _ _ _ q68 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q70 := Oom.fuse_right _ _ _ _ _ _ q31 q11 (Int.ofNat 2001) (Int.negSucc 2000) rfl
     have q71 := Oom.fuse_right _ _ _ _ _ _ q70 q13 (Int.ofNat 1) (Int.negSucc 0) rfl
     let q72 := c.p ^ shield 2001
     let q73 := Oom.L (f.progress * q72)
     have q74 := Oom.fuse_left _ _ _ _ _ _ q71 q73 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q75 := Oom.fuse_cancel _ _ _ _ _ _ q74 q55 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q76 := Oom.fuse_both _ _ _ _ _ _ q75 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     let q78 := Oom.L q72
     let q80 := Oom.dot (Int.negSucc 0) q73 Oom.dotZ
     have q82 := fun (q77 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q73 (Oom.dot (Int.ofNat 1) q78 (Oom.dot (Int.ofNat 1) q13 Oom.dotZ))))) (q79 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q80)) =>
       And.left (@Oom.Laws.L_mulRow_up _ q72 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q73 _ _ _ (@Oom.Order.step _ _ q13 q78 _ _ rfl) rfl) q77) q79
     have q83 := Oom.fuse_cancel _ _ _ _ _ _ q70 q13 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q84 := Oom.fuse_left _ _ _ _ _ _ q83 q78 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q85 := Oom.fuse_cancel _ _ _ _ _ _ q84 q73 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q86 := Oom.fuse_both _ _ _ _ _ _ q85 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q87 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ q72) _ (shield_eq 2001) (@Eq.refl Bool true)
     have q88 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2001)
     have q89 := Oom.fuse_right _ _ _ _ _ _ q88 q11 (Int.ofNat 2001) (Int.negSucc 0) rfl
     let q90 := Oom.L c.p
     have q91 := Oom.fuse_left _ _ _ _ _ _ q89 q90 (Int.ofNat 2001) (Int.ofNat 1) rfl
     have q92 := Oom.fuse_cancel _ _ _ _ _ _ q91 q78 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q93 := Oom.fuse_both _ _ _ _ _ _ q92 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q94 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.p_eq c))
     have q95 := Oom.fuse_right _ _ _ _ _ _ q31 q11 (Int.ofNat 1) (Int.negSucc 0) rfl
     let q96 := Oom.L (2 ^ c.dp)
     have q97 := Oom.fuse_left _ _ _ _ _ _ q95 q96 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q98 := Oom.fuse_cancel _ _ _ _ _ _ q97 q90 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q99 := Oom.fuse_both _ _ _ _ _ _ q98 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q100 := Oom.fuse_cancel _ _ _ _ _ _ q8 q11 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q101 := Oom.fuse_cancel _ _ _ _ _ _ q100 q96 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q102 := Oom.fuse_both _ _ _ _ _ _ q101 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q103 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q96 (Oom.dot (Int.ofNat 1) q11 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dp)))
     have q104 := Oom.fuse_pos _ _ _ _ _ _ q102 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q103
     have q105 := Oom.fuse_neg _ _ _ _ _ _ q99 rfl rfl rfl false false q104
     have q106 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q90 (Oom.dot (Int.ofNat 1) q96 Oom.dotZ)))) _ q94 q105
     have q107 := Oom.fuse_cancel _ _ _ _ _ _ q100 q90 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q108 := Oom.fuse_both _ _ _ _ _ _ q107 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q109 := Oom.fuse_pos _ _ _ _ _ _ q108 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q106)
     have q110 := Oom.fuse_neg _ _ _ _ _ _ q93 rfl rfl rfl false false q109
     have q111 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2001) (Int.ofNat 1)
     let q112 := Oom.V c.M
     have q113 := Oom.fuse_right _ _ _ _ _ _ q111 q112 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
       (Int.negSucc 2000999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
     have q114 := Oom.fuse_cancel _ _ _ _ _ _ q113 q11 (Int.negSucc 2000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q115 := Oom.fuse_both _ _ _ _ _ _ q114 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q118 := fun (q116 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q112 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.M_lower c)
       (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q112 _ _ rfl) q116)
     have q119 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
     have q120 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q119)
     have q121 := Oom.fuse_cancel _ _ _ _ _ _ q8 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q122 := Oom.fuse_both _ _ _ _ _ _ q121 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
     have q123 := Oom.fuse_pos _ _ _ _ _ _ q122 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q120
     have q124 := Oom.fuse_left _ _ _ _ _ _ q31 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q125 := Oom.fuse_cancel _ _ _ _ _ _ q124 q112 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q126 := Oom.fuse_both _ _ _ _ _ _ q125 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
     have q127 := Oom.fuse_neg _ _ _ _ _ _ q126 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q123
     have q128 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q118 q127)
     have q129 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
       (Int.ofNat 2001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
     have q130 := Oom.fuse_cancel _ _ _ _ _ _ q129 q112 (Int.negSucc 2000999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q131 := @Eq.refl ℤ (Int.negSucc 2001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
     have q132 := Oom.fuse_both _ _ _ _ _ _ q130 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q131
     have q133 := Oom.fuse_pos _ _ _ _ _ _ q132 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q128
     let q135 := Oom.V (shield 1000000000000000000 * c.S)
     have q137 := fun (q134 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q11 (Oom.dot (Int.negSucc 0) q135 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dp_lower c) (@Oom.Order.restore _ _ _ _
       (@Oom.Order.step _ _ q135 q11 _ _ rfl) q134)
     have q138 := Oom.fuse_right _ _ _ _ _ _ q31 q112 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
       (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) rfl
     have q139 := Oom.fuse_left _ _ _ _ _ _ q138 q135 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q140 := Oom.fuse_cancel _ _ _ _ _ _ q139 q11 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q141 := Oom.fuse_both _ _ _ _ _ _ q140 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q142 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
     have q143 := Oom.fuse_right _ _ _ _ _ _ q142 q112 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
       (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) rfl
     have q144 := Oom.fuse_left _ _ _ _ _ _ q143 (Oom.V c.S) (Int.negSucc 999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
     have q145 := Oom.fuse_cancel _ _ _ _ _ _ q144 q135 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q146 := Oom.fuse_both _ _ _ _ _ _ q145 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     let q148 := Oom.V (shield 1000000000000000000 * c.dS)
     have q150 := fun (q147 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.S) (Oom.dot (Int.negSucc 0) q148 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.S_lower c) (@Oom.Order.restore _ _ _ _
       (@Oom.Order.step _ _ q148 _ _ _ rfl) q147)
     have q151 := Oom.fuse_right _ _ _ _ _ _ q31 q112 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) rfl
     have q152 := Oom.fuse_left _ _ _ _ _ _ q151 q148 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q153 := Oom.fuse_cancel _ _ _ _ _ _ q152 (Oom.V c.S) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q154 := Oom.fuse_both _ _ _ _ _ _ q153 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q155 := Oom.fuse_right _ _ _ _ _ _ q142 q112 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) rfl
     have q156 := Oom.fuse_left _ _ _ _ _ _ q155 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
     have q157 := Oom.fuse_cancel _ _ _ _ _ _ q156 q148 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q158 := Oom.fuse_both _ _ _ _ _ _ q157 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     let q160 := Oom.V (shield 1000000000000000000 * c.R)
     have q162 := fun (q159 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) q160 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dS_lower c) (@Oom.Order.restore _ _ _ _
       (@Oom.Order.step _ _ q160 _ _ _ rfl) q159)
     have q163 := Oom.fuse_right _ _ _ _ _ _ q31 q112 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) rfl
     have q164 := Oom.fuse_left _ _ _ _ _ _ q163 q160 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q165 := Oom.fuse_cancel _ _ _ _ _ _ q164 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q166 := Oom.fuse_both _ _ _ _ _ _ q165 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q167 := Oom.fuse_right _ _ _ _ _ _ q142 q112 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
     have q168 := Oom.fuse_left _ _ _ _ _ _ q167 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
     have q169 := Oom.fuse_cancel _ _ _ _ _ _ q168 q160 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q170 := Oom.fuse_both _ _ _ _ _ _ q169 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     let q172 := Oom.V (shield 1000000000000000000 * c.R0)
     have q174 := fun (q171 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) q172 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R_lower c) (@Oom.Order.restore _ _ _ _
       (@Oom.Order.step _ _ q172 _ _ _ rfl) q171)
     have q175 := Oom.fuse_right _ _ _ _ _ _ q31 q112 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
     have q176 := Oom.fuse_left _ _ _ _ _ _ q175 q172 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q177 := Oom.fuse_cancel _ _ _ _ _ _ q176 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q178 := Oom.fuse_both _ _ _ _ _ _ q177 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q179 := Oom.fuse_right _ _ _ _ _ _ q142 q112 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
     have q180 := Oom.fuse_left _ _ _ _ _ _ q179 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
     have q181 := Oom.fuse_cancel _ _ _ _ _ _ q180 q172 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q182 := Oom.fuse_both _ _ _ _ _ _ q181 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     let q184 := Oom.V (shield 1000000000000000000 * c.M)
     have q186 := fun (q183 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) q184 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R0_lower c) (@Oom.Order.restore _ _ _ _
       (@Oom.Order.step _ _ q184 _ _ _ rfl) q183)
     have q187 := Oom.fuse_right _ _ _ _ _ _ q31 q112 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
     have q188 := Oom.fuse_left _ _ _ _ _ _ q187 q184 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q189 := Oom.fuse_cancel _ _ _ _ _ _ q188 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q190 := Oom.fuse_both _ _ _ _ _ _ q189 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q191 := Oom.fuse_cancel _ _ _ _ _ _ q8 q112 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
     have q192 := Oom.fuse_cancel _ _ _ _ _ _ q191 q184 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q193 := Oom.fuse_both _ _ _ _ _ _ q192 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q194 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q184 (Oom.dot (Int.negSucc 999999999999999999) q112 Oom.dotZ))) (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
       (shield_eq 1000000000000000000))
     have q195 := Oom.fuse_pos _ _ _ _ _ _ q193 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q194
     have q196 := Oom.fuse_neg _ _ _ _ _ _ q190 rfl rfl rfl false false q195
     have q197 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q186 q196)
     have q198 := Oom.fuse_cancel _ _ _ _ _ _ q191 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q199 := Oom.fuse_both _ _ _ _ _ _ q198 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q200 := Oom.fuse_pos _ _ _ _ _ _ q199 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q197
     have q201 := Oom.fuse_neg _ _ _ _ _ _ q182 rfl rfl rfl false false q200
     have q202 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q172 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R0) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
       (shield_eq 1000000000000000000)) q201
     have q203 := Oom.fuse_cancel _ _ _ _ _ _ q8 q112 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
     have q204 := Oom.fuse_cancel _ _ _ _ _ _ q203 q172 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q205 := Oom.fuse_both _ _ _ _ _ _ q204 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q206 := Oom.fuse_pos _ _ _ _ _ _ q205 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q202)
     have q207 := Oom.fuse_neg _ _ _ _ _ _ q178 rfl rfl rfl false false q206
     have q208 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q174 q207)
     have q209 := Oom.fuse_cancel _ _ _ _ _ _ q203 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q210 := Oom.fuse_both _ _ _ _ _ _ q209 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q211 := Oom.fuse_pos _ _ _ _ _ _ q210 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q208
     have q212 := Oom.fuse_neg _ _ _ _ _ _ q170 rfl rfl rfl false false q211
     have q213 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q160 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
       (shield_eq 1000000000000000000)) q212
     have q214 := Oom.fuse_cancel _ _ _ _ _ _ q8 q112 (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
     have q215 := Oom.fuse_cancel _ _ _ _ _ _ q214 q160 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q216 := Oom.fuse_both _ _ _ _ _ _ q215 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q217 := Oom.fuse_pos _ _ _ _ _ _ q216 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q213)
     have q218 := Oom.fuse_neg _ _ _ _ _ _ q166 rfl rfl rfl false false q217
     have q219 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q162 q218)
     have q220 := Oom.fuse_cancel _ _ _ _ _ _ q214 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q221 := Oom.fuse_both _ _ _ _ _ _ q220 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q222 := Oom.fuse_pos _ _ _ _ _ _ q221 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q219
     have q223 := Oom.fuse_neg _ _ _ _ _ _ q158 rfl rfl rfl false false q222
     have q224 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q148 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dS) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
       (shield_eq 1000000000000000000)) q223
     have q225 := Oom.fuse_cancel _ _ _ _ _ _ q8 q112 (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) rfl
     have q226 := Oom.fuse_cancel _ _ _ _ _ _ q225 q148 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q227 := Oom.fuse_both _ _ _ _ _ _ q226 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q228 := Oom.fuse_pos _ _ _ _ _ _ q227 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q224)
     have q229 := Oom.fuse_neg _ _ _ _ _ _ q154 rfl rfl rfl false false q228
     have q230 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q150 q229)
     have q231 := Oom.fuse_cancel _ _ _ _ _ _ q225 (Oom.V c.S) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q232 := Oom.fuse_both _ _ _ _ _ _ q231 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q233 := Oom.fuse_pos _ _ _ _ _ _ q232 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q230
     have q234 := Oom.fuse_neg _ _ _ _ _ _ q146 rfl rfl rfl false false q233
     have q235 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q135 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.S) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
       (shield_eq 1000000000000000000)) q234
     have q236 := Oom.fuse_cancel _ _ _ _ _ _ q8 q112 (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
       (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
     have q237 := Oom.fuse_cancel _ _ _ _ _ _ q236 q135 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q238 := Oom.fuse_both _ _ _ _ _ _ q237 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q239 := Oom.fuse_pos _ _ _ _ _ _ q238 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q235)
     have q240 := Oom.fuse_neg _ _ _ _ _ _ q141 rfl rfl rfl false false q239
     have q241 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q137 q240)
     have q242 := Oom.fuse_pos _ _ _ _ _ _ q115 rfl rfl rfl true _ q133 q241
     have q243 := Oom.fuse_cancel _ _ _ _ _ _ q70 q78 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q244 := Oom.fuse_both _ _ _ _ _ _ q243 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
     have q245 := Oom.fuse_neg _ _ _ _ _ _ q244 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q242
     let q246 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q78 Oom.dotZ)
     have q247 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q78 (Oom.dot (Int.ofNat 2001) q90 Oom.dotZ)))) (Oom.Miss false q246) _ q87 q110 q245
     have q248 := Oom.fuse_cancel _ _ _ _ _ _ q66 q78 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q249 := Oom.fuse_both _ _ _ _ _ _ q248 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q250 := Oom.fuse_pos _ _ _ _ _ _ q249 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q247)
     have q251 := Oom.fuse_neg _ _ _ _ _ _ q86 rfl rfl rfl false false q250
     have q254 := fun (q252 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q13 (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (@Format.started c f) (@Oom.Order.restore _ _ _ _
       (@Oom.Order.step _ _ _ q13 _ _ rfl) q252)
     have q255 := Oom.fuse_left _ _ _ _ _ _ q31 (Oom.L 1) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q256 := Oom.fuse_cancel _ _ _ _ _ _ q255 q13 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q257 := Oom.fuse_both _ _ _ _ _ _ q256 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q258 := Oom.fuse_cancel _ _ _ _ _ _ q8 (Oom.L 1) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q259 := Oom.fuse_both _ _ _ _ _ _ q258 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q260 := Oom.fuse_pos _ _ _ _ _ _ q259 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 1 rfl 0 (@Eq.refl Bool true)))
     have q261 := Oom.fuse_neg _ _ _ _ _ _ q257 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q260
     have q262 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q254 q261)
     have q263 := Oom.fuse_left _ _ _ _ _ _ q8 q11 (Int.negSucc 2000) (Int.negSucc 2000) rfl
     have q264 := Oom.fuse_cancel _ _ _ _ _ _ q263 q13 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q265 := Oom.fuse_both _ _ _ _ _ _ q264 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
     have q266 := Oom.fuse_pos _ _ _ _ _ _ q265 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q242 q262
     have q267 := Oom.fuse_cancel _ _ _ _ _ _ q71 q73 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q268 := Oom.fuse_both _ _ _ _ _ _ q267 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q269 := Oom.fuse_neg _ _ _ _ _ _ q268 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q266
     have q270 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q82 q251 q269)
     have q271 := Oom.fuse_cancel _ _ _ _ _ _ q67 q73 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q272 := Oom.fuse_both _ _ _ _ _ _ q271 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q273 := Oom.fuse_pos _ _ _ _ _ _ q272 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q270
     have q274 := Oom.fuse_neg _ _ _ _ _ _ q76 rfl rfl rfl false false q273
     have q275 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q55 (Oom.dot (Int.ofNat 1) q73 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) q274
     have q276 := Oom.fuse_pos _ _ _ _ _ _ q69 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q275)
     have q277 := Oom.fuse_neg _ _ _ _ _ _ q65 rfl rfl rfl false false q276
     have q278 := Oom.fuse_left _ _ _ _ _ _ q8 q9 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q279 := Oom.fuse_left _ _ _ _ _ _ q278 q11 (Int.negSucc 2000) (Int.negSucc 2000) rfl
     have q280 := Oom.fuse_cancel _ _ _ _ _ _ q279 q13 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q281 := Oom.fuse_both _ _ _ _ _ _ q280 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q282 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 100050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
       (Int.ofNat 100050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
     have q283 := Oom.fuse_cancel _ _ _ _ _ _ q282 q112 (Int.negSucc 100049999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q284 := @Eq.refl ℤ (Int.negSucc 100050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
     have q285 := Oom.fuse_both _ _ _ _ _ _ q283 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q284
     have q286 := Oom.fuse_pos _ _ _ _ _ _ q285 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q128
     have q287 := Oom.fuse_left _ _ _ _ _ _ q25 q112 (Int.negSucc 2000999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
       (Int.negSucc 100049999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
     have q288 := Oom.fuse_cancel _ _ _ _ _ _ q287 q9 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q289 := Oom.fuse_both _ _ _ _ _ _ q288 Oom.dotU (Int.negSucc 0) (Int.negSucc 18) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 19))
     have q290 := Oom.fuse_pos _ _ _ _ _ _ q289 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q286 q40
     have q291 := Oom.fuse_left _ _ _ _ _ _ q113 q9 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q292 := Oom.fuse_cancel _ _ _ _ _ _ q291 q11 (Int.negSucc 2000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q293 := Oom.fuse_both _ _ _ _ _ _ q292 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q294 := Oom.fuse_pos _ _ _ _ _ _ q293 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q290 q241
     have q295 := Oom.fuse_pos _ _ _ _ _ _ q281 rfl rfl rfl true _ q294 q262
     have q296 := Oom.fuse_cancel _ _ _ _ _ _ q44 q45 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q297 := Oom.fuse_both _ _ _ _ _ _ q296 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q298 := Oom.fuse_neg _ _ _ _ _ _ q297 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q295
     have q299 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q59 q277 q298)
     have q300 := Oom.fuse_pos _ _ _ _ _ _ q53 rfl rfl rfl true _ Oom.miss_zero q299
     have q301 := Oom.fuse_neg _ _ _ _ _ _ q48 rfl rfl rfl false false q300
     have q302 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q15 (Oom.dot (Int.ofNat 1) q45 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (@mass_le c f t P s x b)) q301
     have q303 := Oom.fuse_pos _ _ _ _ _ _ q24 rfl rfl rfl true _ q41 (Oom.FM.Forward.toHolds _ _ q302)
     let q305 := Oom.L q3
     have q308 := Oom.fuse_right _ _ _ _ _ _ q31 q9 (Int.negSucc 1) (Int.ofNat 2) rfl
     have q309 := Oom.fuse_right _ _ _ _ _ _ q308 q11 (Int.negSucc 2000) (Int.ofNat 2001) rfl
     have q310 := Oom.fuse_right _ _ _ _ _ _ q309 q13 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q311 := Oom.fuse_left _ _ _ _ _ _ q310 q305 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q312 := Oom.fuse_cancel _ _ _ _ _ _ q311 q17 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q313 := Oom.fuse_both _ _ _ _ _ _ q312 Oom.dotU (Int.ofNat 0) (Int.negSucc 1) (Int.ofNat 2) rfl
     have q314 := Oom.fuse_cancel _ _ _ _ _ _ q8 q9 (Int.ofNat 2) (Int.negSucc 1) rfl
     have q315 := Oom.fuse_cancel _ _ _ _ _ _ q314 q11 (Int.ofNat 2001) (Int.negSucc 2000) rfl
     have q316 := Oom.fuse_cancel _ _ _ _ _ _ q315 q13 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q317 := Oom.fuse_cancel _ _ _ _ _ _ q316 q305 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q318 := Oom.fuse_both _ _ _ _ _ _ q317 Oom.dotU (Int.ofNat 2) (Int.negSucc 1) (Int.ofNat 0) rfl
     have q319 := Oom.fuse_left _ _ _ _ _ _ q310 q55 (Int.negSucc 0) (Int.negSucc 0) rfl
     let q320 := Oom.L (4 * q2)
     have q321 := Oom.fuse_left _ _ _ _ _ _ q319 q320 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q322 := Oom.fuse_cancel _ _ _ _ _ _ q321 q305 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q323 := Oom.fuse_both _ _ _ _ _ _ q322 Oom.dotU (Int.ofNat 0) (Int.negSucc 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
     have q324 := Oom.fuse_left _ _ _ _ _ _ q314 q11 (Int.ofNat 2001) (Int.ofNat 2001) rfl
     have q325 := Oom.fuse_left _ _ _ _ _ _ q324 q13 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q326 := Oom.fuse_left _ _ _ _ _ _ q325 q55 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q327 := Oom.fuse_cancel _ _ _ _ _ _ q326 q320 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q328 := Oom.fuse_both _ _ _ _ _ _ q327 Oom.dotU (Int.ofNat 2) (Int.negSucc 1) (Int.ofNat 0) rfl
     have q329 := Oom.fuse_cancel _ _ _ _ _ _ q8 q11 (Int.ofNat 2001) (Int.negSucc 2000) rfl
     have q330 := Oom.fuse_cancel _ _ _ _ _ _ q329 q13 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q331 := Oom.fuse_cancel _ _ _ _ _ _ q330 q55 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q332 := Oom.fuse_both _ _ _ _ _ _ q331 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q335 := fun (q333 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q55 q80))) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q73 q55 _ q80 rfl) q333)
     have q336 := Oom.fuse_right _ _ _ _ _ _ q31 q11 (Int.negSucc 2000) (Int.ofNat 2001) rfl
     have q337 := Oom.fuse_right _ _ _ _ _ _ q336 q13 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q338 := Oom.fuse_left _ _ _ _ _ _ q337 q73 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q339 := Oom.fuse_cancel _ _ _ _ _ _ q338 q55 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q340 := Oom.fuse_both _ _ _ _ _ _ q339 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q345 := fun (q341 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q73 (Oom.dot (Int.negSucc 0) q78 (Oom.dot (Int.negSucc 0) q13 Oom.dotZ))))) (q342 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
       (Oom.dot (Int.negSucc 0) q13 Oom.dotZ))) (q343 : Oom.Miss false q246) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q73 _ _ _ (@Oom.Order.step _ _ q13 q78 _ _ rfl) rfl) q341) q342 q343
     have q346 := Oom.fuse_cancel _ _ _ _ _ _ q336 q13 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q347 := Oom.fuse_left _ _ _ _ _ _ q346 q78 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q348 := Oom.fuse_cancel _ _ _ _ _ _ q347 q73 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q349 := Oom.fuse_both _ _ _ _ _ _ q348 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q350 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ q72) _ (shield_eq 2001) (@Eq.refl Bool true)
     have q351 := Oom.fuse_right _ _ _ _ _ _ q88 q11 (Int.negSucc 2000) (Int.ofNat 1) rfl
     have q352 := Oom.fuse_left _ _ _ _ _ _ q351 q90 (Int.negSucc 2000) (Int.negSucc 0) rfl
     have q353 := Oom.fuse_cancel _ _ _ _ _ _ q352 q78 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q354 := Oom.fuse_both _ _ _ _ _ _ q353 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q357 := fun (q355 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q90 (Oom.dot (Int.negSucc 0) q96 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.p_eq c)))
       (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q96 q90 _ _ rfl) q355)
     have q358 := Oom.fuse_right _ _ _ _ _ _ q31 q11 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q359 := Oom.fuse_left _ _ _ _ _ _ q358 q96 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q360 := Oom.fuse_cancel _ _ _ _ _ _ q359 q90 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q361 := Oom.fuse_both _ _ _ _ _ _ q360 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q362 := Oom.fuse_cancel _ _ _ _ _ _ q8 q11 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q363 := Oom.fuse_cancel _ _ _ _ _ _ q362 q96 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q364 := Oom.fuse_both _ _ _ _ _ _ q363 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q365 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q96 (Oom.dot (Int.negSucc 0) q11 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dp)))
     have q366 := Oom.fuse_pos _ _ _ _ _ _ q364 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q365
     have q367 := Oom.fuse_neg _ _ _ _ _ _ q361 rfl rfl rfl false false q366
     have q368 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q357 q367)
     have q369 := Oom.fuse_cancel _ _ _ _ _ _ q362 q90 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q370 := Oom.fuse_both _ _ _ _ _ _ q369 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q371 := Oom.fuse_pos _ _ _ _ _ _ q370 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q368
     have q372 := Oom.fuse_neg _ _ _ _ _ _ q354 rfl rfl rfl false false q371
     have q373 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q78 (Oom.dot (Int.negSucc 2000) q90 Oom.dotZ)))) _ q350 q372
     have q374 := Oom.fuse_cancel _ _ _ _ _ _ q329 q78 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q375 := Oom.fuse_both _ _ _ _ _ _ q374 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q376 := Oom.fuse_pos _ _ _ _ _ _ q375 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q373)
     have q377 := Oom.fuse_neg _ _ _ _ _ _ q349 rfl rfl rfl false false q376
     have q378 := Oom.fuse_cancel _ _ _ _ _ _ q8 q13 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q379 := Oom.fuse_both _ _ _ _ _ _ q378 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
     have q380 := Oom.fuse_pos _ _ _ _ _ _ q379 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q262
     let q381 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q73 (Oom.dot (Int.negSucc 0) q13 (Oom.dot (Int.negSucc 2000) q11 Oom.dotZ)))
     have q382 := Oom.FM.Forward.constImp (Oom.Miss false q381) _ q380
     have q383 := Oom.fuse_right _ _ _ _ _ _ q8 q11 (Int.negSucc 2000) (Int.negSucc 2000) rfl
     have q384 := Oom.fuse_cancel _ _ _ _ _ _ q383 q78 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q385 := Oom.fuse_both _ _ _ _ _ _ q384 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
     have q386 := Oom.fuse_pos _ _ _ _ _ _ q132 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q128
     have q387 := Oom.fuse_pos _ _ _ _ _ _ q115 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q386 q241
     have q388 := Oom.fuse_pos _ _ _ _ _ _ q385 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q387 (Oom.FM.Forward.toHolds _ _ q373)
     have q389 := Oom.FM.Forward.constImp (Oom.Miss false q381) _ q388
     have q390 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q345 q377 q382 q389)
     have q391 := Oom.fuse_cancel _ _ _ _ _ _ q330 q73 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q392 := Oom.fuse_both _ _ _ _ _ _ q391 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q393 := Oom.fuse_pos _ _ _ _ _ _ q392 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q390
     have q394 := Oom.fuse_neg _ _ _ _ _ _ q340 rfl rfl rfl false false q393
     have q395 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q335 q394)
     have q396 := Oom.fuse_pos _ _ _ _ _ _ q332 rfl rfl rfl true _ Oom.miss_zero q395
     let q398 := Oom.L q2
     have q402 := fun (q397 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q320 (Oom.dot (Int.negSucc 0) q398 (Oom.dot (Int.negSucc 0) (Oom.L 4) Oom.dotZ))))) (q399 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
       (Oom.dot (Int.negSucc 0) (Oom.L 4) Oom.dotZ))) (q400 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q398 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _
       (@Oom.Order.ins _ q320 _ _ _ (@Oom.Order.step _ _ _ q398 _ _ rfl) rfl) q397) q399 q400
     have q403 := Oom.fuse_left _ _ _ _ _ _ q308 (Oom.L 4) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q404 := Oom.fuse_left _ _ _ _ _ _ q403 q398 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q405 := Oom.fuse_cancel _ _ _ _ _ _ q404 q320 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q406 := Oom.fuse_both _ _ _ _ _ _ q405 Oom.dotU (Int.ofNat 0) (Int.negSucc 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
     have q407 := Oom.fuse_left _ _ _ _ _ _ q314 (Oom.L 4) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q408 := Oom.fuse_cancel _ _ _ _ _ _ q407 q398 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q409 := Oom.fuse_both _ _ _ _ _ _ q408 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
     have q410 := Oom.fuse_cancel _ _ _ _ _ _ q8 (Oom.L 4) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q411 := Oom.fuse_both _ _ _ _ _ _ q410 Oom.dotU (Int.ofNat 2) (Int.negSucc 1) (Int.ofNat 0) rfl
     have q412 := Oom.fuse_pos _ _ _ _ _ _ q411 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 4 rfl 2 (@Eq.refl Bool true)))
     have q413 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ q2) _ (@Eq.refl ℕ 2) (@Eq.refl Bool true)
     let q414 := Oom.dot (Int.negSucc 1) q9 Oom.dotZ
     have q415 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q398 q414)) q413
     have q416 := Oom.fuse_pos _ _ _ _ _ _ q409 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q412 q415
     have q417 := Oom.fuse_neg _ _ _ _ _ _ q406 rfl rfl rfl false false q416
     have q418 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 3)
     have q419 := Oom.fuse_cancel _ _ _ _ _ _ q418 (Oom.L 4) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q420 := Oom.fuse_both _ _ _ _ _ _ q419 Oom.dotU (Int.negSucc 0) (Int.negSucc 1) (Int.negSucc 0) rfl
     have q421 := Oom.fuse_pos _ _ _ _ _ _ q420 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 4 rfl 2 (@Eq.refl Bool true)))
     let q422 := Oom.dot (Int.negSucc 1) Oom.dotU (Oom.dot (Int.ofNat 1) q320 q414)
     have q423 := Oom.FM.Forward.constImp (Oom.Miss false q422) _ q421
     have q424 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 39)
     have q425 := Oom.fuse_cancel _ _ _ _ _ _ q424 q9 (Int.negSucc 1) (Int.ofNat 1) rfl
     have q426 := Oom.fuse_both _ _ _ _ _ _ q425 Oom.dotU (Int.negSucc 0) (Int.negSucc 18) (Int.negSucc 0) rfl
     have q427 := Oom.fuse_pos _ _ _ _ _ _ q426 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q40
     have q428 := Oom.fuse_cancel _ _ _ _ _ _ q10 q398 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q429 := Oom.fuse_both _ _ _ _ _ _ q428 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
     have q430 := Oom.fuse_pos _ _ _ _ _ _ q429 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q427 q415
     have q431 := Oom.FM.Forward.constImp (Oom.Miss false q422) _ q430
     have q432 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q402 q417 q423 q431)
     have q433 := Oom.fuse_pos _ _ _ _ _ _ q328 rfl rfl rfl true _ q396 q432
     have q434 := Oom.fuse_neg _ _ _ _ _ _ q323 rfl rfl rfl false false q433
     have q435 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 41)
     have q436 := Oom.fuse_cancel _ _ _ _ _ _ q435 q9 (Int.negSucc 1) (Int.ofNat 1) rfl
     have q437 := Oom.fuse_both _ _ _ _ _ _ q436 Oom.dotU (Int.negSucc 2) (Int.negSucc 18) (Int.negSucc 0) rfl
     have q438 := Oom.fuse_pos _ _ _ _ _ _ q437 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q40
     have q439 := Oom.fuse_cancel _ _ _ _ _ _ q10 q320 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q440 := Oom.fuse_both _ _ _ _ _ _ q439 Oom.dotU (Int.negSucc 0) (Int.negSucc 1) (Int.negSucc 2) rfl
     have q441 := Oom.fuse_pos _ _ _ _ _ _ q440 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q438 q432
     let q442 := Oom.dot (Int.negSucc 1) Oom.dotU (Oom.dot (Int.ofNat 1) q305 (Oom.dot (Int.negSucc 0) q13 (Oom.dot (Int.negSucc 2000) q11 q414)))
     have q443 := Oom.FM.Forward.constImp (Oom.Miss false q442) _ q441
     have q444 := Oom.fuse_right _ _ _ _ _ _ q383 q13 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q445 := Oom.fuse_cancel _ _ _ _ _ _ q444 q55 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q446 := Oom.fuse_both _ _ _ _ _ _ q445 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q447 := Oom.fuse_pos _ _ _ _ _ _ q265 rfl rfl rfl false _ q387 q262
     have q448 := Oom.fuse_pos _ _ _ _ _ _ q446 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q447 q395
     have q449 := Oom.FM.Forward.constImp (Oom.Miss false q442) _ q448
     have q450 := Oom.FM.Forward.lift3 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q305 (Oom.dot (Int.negSucc 0) q320 (Oom.dot (Int.negSucc 0) q55 Oom.dotZ))))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
       (Oom.dot (Int.negSucc 0) q320 Oom.dotZ))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q55 Oom.dotZ))) _ (Oom.Laws.L_mulRow_lo _ _ _ (@Eq.refl ℕ q3)) q434 q443 q449
     have q451 := Oom.fuse_pos _ _ _ _ _ _ q318 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q450)
     have q452 := Oom.fuse_neg _ _ _ _ _ _ q313 rfl rfl rfl true true q451
     have q455 := Oom.fuse_left _ _ _ _ _ _ q8 q9 (Int.negSucc 1) (Int.negSucc 1) rfl
     have q456 := Oom.fuse_left _ _ _ _ _ _ q455 q11 (Int.negSucc 2000) (Int.negSucc 2000) rfl
     have q457 := Oom.fuse_left _ _ _ _ _ _ q456 q13 (Int.negSucc 0) (Int.negSucc 0) rfl
     let q458 := Oom.L q5
     have q459 := Oom.fuse_right _ _ _ _ _ _ q457 q458 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
     let q460 := Oom.L q6
     have q461 := Oom.fuse_cancel _ _ _ _ _ _ q459 q460 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q462 := Oom.fuse_both _ _ _ _ _ _ q461 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
     have q463 := Oom.fuse_cancel _ _ _ _ _ _ q8 q9 (Int.negSucc 1) (Int.ofNat 2) rfl
     have q464 := Oom.fuse_cancel _ _ _ _ _ _ q463 q11 (Int.negSucc 2000) (Int.ofNat 2001) rfl
     have q465 := Oom.fuse_cancel _ _ _ _ _ _ q464 q13 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q466 := Oom.fuse_cancel _ _ _ _ _ _ q465 q458 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q467 := Oom.fuse_both _ _ _ _ _ _ q466 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q468 := Oom.fuse_right _ _ _ _ _ _ q31 q9 (Int.ofNat 2) (Int.negSucc 1) rfl
     have q469 := Oom.fuse_right _ _ _ _ _ _ q468 q11 (Int.ofNat 2001) (Int.negSucc 2000) rfl
     have q470 := Oom.fuse_right _ _ _ _ _ _ q469 q13 (Int.ofNat 1) (Int.negSucc 0) rfl
     let q471 := Oom.L (P.N * q4)
     have q472 := Oom.fuse_left _ _ _ _ _ _ q470 q471 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
     have q473 := Oom.fuse_cancel _ _ _ _ _ _ q472 q458 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q474 := Oom.fuse_both _ _ _ _ _ _ q473 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q478 := fun (q475 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q471 (Oom.dot (Int.ofNat 1) q15 (Oom.dot (Int.ofNat 1) (Oom.L P.N) Oom.dotZ))))) (q476 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
       (Oom.dot (Int.negSucc 0) q471 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ q4 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q471 _ _ _ (@Oom.Order.step _ _ _ q15 _ _ rfl) rfl) q475) q476
     have q479 := Oom.fuse_left _ _ _ _ _ _ q468 (Oom.L P.N) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q480 := Oom.fuse_right _ _ _ _ _ _ q479 q11 (Int.ofNat 2001) (Int.negSucc 2000) rfl
     have q481 := Oom.fuse_right _ _ _ _ _ _ q480 q13 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q482 := Oom.fuse_left _ _ _ _ _ _ q481 q15 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
     have q483 := Oom.fuse_cancel _ _ _ _ _ _ q482 q471 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q484 := Oom.fuse_both _ _ _ _ _ _ q483 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q485 := Oom.fuse_left _ _ _ _ _ _ q20 (Oom.L P.N) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q486 := Oom.fuse_cancel _ _ _ _ _ _ q485 q11 (Int.negSucc 2000) (Int.ofNat 2001) rfl
     have q487 := Oom.fuse_cancel _ _ _ _ _ _ q486 q13 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q488 := Oom.fuse_cancel _ _ _ _ _ _ q487 q15 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q489 := Oom.fuse_both _ _ _ _ _ _ q488 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q490 := Oom.fuse_cancel _ _ _ _ _ _ q49 (Oom.L P.N) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q491 := Oom.fuse_both _ _ _ _ _ _ q490 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q492 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L P.N) (Oom.dot (Int.ofNat 1) q9 Oom.dotZ))) (Oom.Laws.L_leRow _ _ (@Protocol.modest c f t P))
     have q493 := Oom.fuse_pos _ _ _ _ _ _ q491 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q492
     have q494 := Oom.fuse_pos _ _ _ _ _ _ q489 rfl rfl rfl true _ q493 (Oom.FM.Forward.toHolds _ _ q302)
     have q495 := Oom.fuse_neg _ _ _ _ _ _ q484 rfl rfl rfl false false q494
     have q496 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3)
     have q497 := Oom.fuse_left _ _ _ _ _ _ q496 q112 (Int.negSucc 2000999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
       (Int.negSucc 666999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
     have q498 := Oom.fuse_cancel _ _ _ _ _ _ q497 q9 (Int.negSucc 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q499 := Oom.fuse_both _ _ _ _ _ _ q498 Oom.dotU (Int.negSucc 0) (Int.negSucc 18) (Int.negSucc 12) (@Eq.refl ℤ (Int.negSucc 38))
     have q500 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 667000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
       (Int.ofNat 667000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013)
     have q501 := Oom.fuse_cancel _ _ _ _ _ _ q500 q112 (Int.negSucc 666999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q502 := @Eq.refl ℤ (Int.negSucc 667000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012)
     have q503 := Oom.fuse_both _ _ _ _ _ _ q501 Oom.dotU (Int.negSucc 12) (Int.negSucc 999999999999999999) (Int.negSucc 0) q502
     have q504 := Oom.fuse_pos _ _ _ _ _ _ q503 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q128
     have q505 := Oom.fuse_pos _ _ _ _ _ _ q499 rfl rfl rfl true _ q504 q40
     have q506 := Oom.fuse_left _ _ _ _ _ _ q113 q9 (Int.negSucc 1) (Int.negSucc 1) rfl
     have q507 := Oom.fuse_cancel _ _ _ _ _ _ q506 q11 (Int.negSucc 2000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q508 := Oom.fuse_both _ _ _ _ _ _ q507 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q509 := Oom.fuse_pos _ _ _ _ _ _ q508 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q505 q241
     have q510 := Oom.fuse_cancel _ _ _ _ _ _ q456 q13 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q511 := Oom.fuse_both _ _ _ _ _ _ q510 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q512 := Oom.fuse_pos _ _ _ _ _ _ q511 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q509 q262
     have q513 := Oom.fuse_cancel _ _ _ _ _ _ q470 q471 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q514 := Oom.fuse_both _ _ _ _ _ _ q513 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q515 := Oom.fuse_neg _ _ _ _ _ _ q514 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q512
     have q516 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q478 q495 q515)
     have q517 := Oom.fuse_cancel _ _ _ _ _ _ q465 q471 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q518 := Oom.fuse_both _ _ _ _ _ _ q517 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q519 := Oom.fuse_pos _ _ _ _ _ _ q518 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q516
     have q520 := Oom.fuse_neg _ _ _ _ _ _ q474 rfl rfl rfl false false q519
     have q521 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q458 (Oom.dot (Int.ofNat 1) q471 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q5 _ (@Fair.width _ _ _ _ _ _ _ _ _
       (@fair c f t P s x z hz b))) q520
     have q522 := Oom.fuse_pos _ _ _ _ _ _ q467 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q521)
     have q523 := And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q6))
     have q524 := Oom.fuse_cancel _ _ _ _ _ _ q31 q458 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q525 := Oom.fuse_left _ _ _ _ _ _ q524 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q526 := Oom.fuse_cancel _ _ _ _ _ _ q525 q460 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q527 := Oom.fuse_both _ _ _ _ _ _ q526 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q528 := Oom.fuse_neg _ _ _ _ _ _ q527 rfl rfl rfl false false (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q8 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0)))
       (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 2 (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true))))
     have q529 := Oom.fuse_right _ _ _ _ _ _ q31 q458 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q530 := Oom.fuse_cancel _ _ _ _ _ _ q529 q460 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q531 := Oom.fuse_both _ _ _ _ _ _ q530 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
     have q532 := Oom.fuse_cancel _ _ _ _ _ _ q8 q458 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q533 := Oom.fuse_both _ _ _ _ _ _ q532 Oom.dotU (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q534 := Oom.fuse_pos _ _ _ _ _ _ q533 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ (Oom.Laws.L_base q5))
     have q535 := Oom.fuse_neg _ _ _ _ _ _ q531 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q534
     have q536 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q460 (Oom.dot (Int.ofNat 1) (Oom.L 2) (Oom.dot (Int.ofNat 1) q458 Oom.dotZ))))) (Oom.Miss false (Oom.dot
       (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q460 Oom.dotZ))) _ q523 q528 q535
     have q537 := Oom.fuse_pos _ _ _ _ _ _ q462 rfl rfl rfl true _ q522 (Oom.FM.Forward.toHolds _ _ q536)
     have q538 := Oom.fuse_left _ _ _ _ _ _ q14 q460 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q539 := Oom.fuse_cancel _ _ _ _ _ _ q538 q17 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q540 := Oom.fuse_both _ _ _ _ _ _ q539 Oom.dotU (Int.ofNat 1) (Int.negSucc 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q543 := fun (q1 : Nat.lt q3 q7) => have q307 := (fun (q304 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q17 (Oom.dot (Int.negSucc 0) q305 Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q1)
       (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q305 q17 _ _ rfl) q304) :); have q453 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q307 q452) :);
       have q454 := (Oom.fuse_pos _ _ _ _ _ _ q19 rfl rfl rfl false _ q303 q453 :); have q541 := (Oom.fuse_pos _ _ _ _ _ _ q540 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q537 q453 :);
       (And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q7)) q454 q541 :)
     exact Nat.le_of_not_gt q543)
  change (∑ a : t.g.C, x.net.pile x.row.web (x.swap z).fee
      ((x.swap z).plan.pullNode (w, a)).1) ≤ _
  rw [Format.loadCap, t.progress_next]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := t.τ ^ shield 100
   let q3 := q2 * f.progress
   let q4 := c.p ^ shield 2001
   let q5 := q3 * q4
   have q6 := @Nat.instNeZeroSucc 1
   let q7 := ∑ a, Pattern.pile (net x) (Row.web (row x)) (Exchange.fee (swap x z)) (Plan.pullNode (Exchange.plan (swap x z)) (w, a)).1
   have q8 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
   let q9 := Oom.V c.dp
   have q10 := Oom.fuse_right _ _ _ _ _ _ q8 q9 (Int.ofNat 2001) (Int.negSucc 2000) rfl
   let q11 := Oom.L f.progress
   have q12 := Oom.fuse_right _ _ _ _ _ _ q10 q11 (Int.ofNat 1) (Int.negSucc 0) rfl
   let q13 := Oom.L t.τ
   have q14 := Oom.fuse_right _ _ _ _ _ _ q12 q13 (Int.ofNat 3) (Int.negSucc 2) rfl
   let q15 := peak fun a => Pattern.pile (net x) (Row.web (row x)) (Exchange.fee (swap x z)) (Plan.pullNode (Exchange.plan (swap x z)) (w, a)).1
   let q16 := Oom.L (Nat.card t.g.C.ty * q15)
   have q17 := Oom.fuse_left _ _ _ _ _ _ q14 q16 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q18 := Oom.L q7
   have q19 := Oom.fuse_cancel _ _ _ _ _ _ q17 q18 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q20 := Oom.fuse_both _ _ _ _ _ _ q19 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) rfl
   have q21 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
   have q22 := Oom.fuse_cancel _ _ _ _ _ _ q21 q9 (Int.negSucc 2000) (Int.ofNat 2001) rfl
   have q23 := Oom.fuse_cancel _ _ _ _ _ _ q22 q11 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q24 := Oom.fuse_cancel _ _ _ _ _ _ q23 q13 (Int.negSucc 2) (Int.ofNat 3) rfl
   have q25 := Oom.fuse_cancel _ _ _ _ _ _ q24 q16 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q26 := Oom.fuse_both _ _ _ _ _ _ q25 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
   let q28 := Oom.L q15
   let q29 := Oom.L (Nat.card t.g.C.ty)
   have q32 := fun (q27 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q16 (Oom.dot (Int.ofNat 1) q28 (Oom.dot (Int.ofNat 1) q29 Oom.dotZ))))) (q30 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q16 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ q15 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q16 _ _ _ (@Oom.Order.step _ _ q29 q28 _ _ rfl) rfl) q27) q30
   have q33 := Oom.fuse_left _ _ _ _ _ _ q14 q29 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q34 := Oom.fuse_left _ _ _ _ _ _ q33 q28 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q35 := Oom.fuse_cancel _ _ _ _ _ _ q34 q16 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q36 := Oom.fuse_both _ _ _ _ _ _ q35 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
   have q37 := Oom.fuse_both _ _ _ _ _ _ q23 q13 (Int.negSucc 2) (Int.ofNat 2) (Int.negSucc 0) rfl
   have q38 := Oom.fuse_left _ _ _ _ _ _ q37 q29 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q39 := Oom.fuse_cancel _ _ _ _ _ _ q38 q28 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q40 := Oom.fuse_both _ _ _ _ _ _ q39 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q41 := Oom.fuse_cancel _ _ _ _ _ _ q21 q13 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q42 := Oom.fuse_cancel _ _ _ _ _ _ q41 q29 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q43 := Oom.fuse_both _ _ _ _ _ _ q42 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q44 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q29 (Oom.dot (Int.ofNat 1) q13 Oom.dotZ))) (Oom.Laws.L_leRow _ _ (@seats c f t))
   have q45 := Oom.fuse_pos _ _ _ _ _ _ q43 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q44
   have q48 := fun (q46 : t.g.C.ty) => have q47 := (h ((Plan.pullNode (Exchange.plan (swap x z)) (w, q46)).1) :); (Nat.le_trans q47 (@Nat.le_refl _) :)
   have q49 := Oom.fuse_right _ _ _ _ _ _ q12 q13 (Int.ofNat 2) (Int.negSucc 1) rfl
   let q50 := 4 * t.τ ^ 2
   let q51 := Oom.L (q50 * Format.loadCap f)
   have q52 := Oom.fuse_left _ _ _ _ _ _ q49 q51 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q53 := Oom.fuse_cancel _ _ _ _ _ _ q52 q28 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q54 := Oom.fuse_both _ _ _ _ _ _ q53 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
   let q56 := Oom.L (Format.loadCap f)
   let q57 := Oom.L q50
   have q60 := fun (q55 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q51 (Oom.dot (Int.ofNat 1) q56 (Oom.dot (Int.ofNat 1) q57 Oom.dotZ))))) (q58 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q51 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q50 _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q51 _ _ _ (@Oom.Order.step _ _ q57 q56 _ _ rfl) rfl) q55) q58
   have q61 := Oom.fuse_left _ _ _ _ _ _ q49 q57 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q62 := Oom.fuse_left _ _ _ _ _ _ q61 q56 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q63 := Oom.fuse_cancel _ _ _ _ _ _ q62 q51 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q64 := Oom.fuse_both _ _ _ _ _ _ q63 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
   have q65 := Oom.fuse_left _ _ _ _ _ _ q23 q13 (Int.negSucc 1) (Int.negSucc 1) rfl
   have q66 := Oom.fuse_left _ _ _ _ _ _ q65 q57 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q67 := Oom.fuse_cancel _ _ _ _ _ _ q66 q56 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q68 := Oom.fuse_both _ _ _ _ _ _ q67 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
   let q70 := Oom.L (t.τ ^ 2)
   have q73 := fun (q69 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q57 (Oom.dot (Int.ofNat 1) q70 (Oom.dot (Int.ofNat 1) (Oom.L 4) Oom.dotZ))))) (q71 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q57 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q50)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q57 _ _ _ (@Oom.Order.step _ _ _ q70 _ _ rfl) rfl) q69) q71
   have q74 := Oom.fuse_right _ _ _ _ _ _ q8 q13 (Int.ofNat 2) (Int.negSucc 1) rfl
   have q75 := Oom.fuse_left _ _ _ _ _ _ q74 (Oom.L 4) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q76 := Oom.fuse_left _ _ _ _ _ _ q75 q70 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q77 := Oom.fuse_cancel _ _ _ _ _ _ q76 q57 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q78 := Oom.fuse_both _ _ _ _ _ _ q77 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) rfl
   have q79 := Oom.fuse_cancel _ _ _ _ _ _ q21 q13 (Int.negSucc 1) (Int.ofNat 2) rfl
   have q80 := Oom.fuse_left _ _ _ _ _ _ q79 (Oom.L 4) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q81 := Oom.fuse_cancel _ _ _ _ _ _ q80 q70 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q82 := Oom.fuse_both _ _ _ _ _ _ q81 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
   have q83 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (t.τ ^ 2)) _ (@Eq.refl ℕ 2) (@Eq.refl Bool true)
   have q84 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 39)
   have q85 := Oom.fuse_cancel _ _ _ _ _ _ q84 q13 (Int.negSucc 1) (Int.ofNat 1) rfl
   have q86 := Oom.fuse_both _ _ _ _ _ _ q85 Oom.dotU (Int.negSucc 0) (Int.negSucc 18) (Int.negSucc 0) rfl
   have q89 := fun (q87 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q13 (Oom.dot (Int.negSucc 0) (Oom.L (shield 1000000)) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (@ample c f t) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ _ q13 _ _ rfl) q87)
   have q90 := Oom.fuse_cancel _ _ _ _ _ _ q21 (Oom.L (shield 1000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q91 := Oom.fuse_both _ _ _ _ _ _ q90 Oom.dotU (Int.ofNat 19) (Int.negSucc 18) (Int.ofNat 0) rfl
   have q92 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 18) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 1000000)) Oom.dotZ)) (Oom.Laws.L_num_lo _ _ (shield_eq 1000000) 19 rfl)
   have q93 := Oom.fuse_pos _ _ _ _ _ _ q91 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q92
   have q94 := Oom.fuse_left _ _ _ _ _ _ q8 (Oom.L (shield 1000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q95 := Oom.fuse_cancel _ _ _ _ _ _ q94 q13 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q96 := Oom.fuse_both _ _ _ _ _ _ q95 Oom.dotU (Int.ofNat 0) (Int.negSucc 18) (Int.ofNat 19) (@Eq.refl ℤ (Int.ofNat 19))
   have q97 := Oom.fuse_neg _ _ _ _ _ _ q96 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q93
   have q98 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q89 q97)
   have q99 := Oom.fuse_pos _ _ _ _ _ _ q86 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q98
   have q100 := Oom.fuse_cancel _ _ _ _ _ _ q74 q70 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q101 := Oom.fuse_both _ _ _ _ _ _ q100 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q102 := Oom.fuse_neg _ _ _ _ _ _ q101 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q99
   have q103 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q70 (Oom.dot (Int.ofNat 2) q13 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q70 Oom.dotZ))) _ q83 (@Oom.FM.Forward.trivialImp _) q102
   have q104 := Oom.fuse_pos _ _ _ _ _ _ q82 rfl rfl rfl true _ (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q21 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0)))
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 4 rfl 2 (@Eq.refl Bool true)))) (Oom.FM.Forward.toHolds _ _ q103)
   have q105 := Oom.fuse_neg _ _ _ _ _ _ q78 rfl rfl rfl false false q104
   have q106 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 41)
   have q107 := Oom.fuse_cancel _ _ _ _ _ _ q106 q13 (Int.negSucc 1) (Int.ofNat 1) rfl
   have q108 := Oom.fuse_both _ _ _ _ _ _ q107 Oom.dotU (Int.negSucc 2) (Int.negSucc 18) (Int.negSucc 0) rfl
   have q109 := Oom.fuse_pos _ _ _ _ _ _ q108 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q98
   have q110 := Oom.fuse_cancel _ _ _ _ _ _ q74 q57 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q111 := Oom.fuse_both _ _ _ _ _ _ q110 Oom.dotU (Int.negSucc 0) (Int.ofNat 2) (Int.negSucc 2) rfl
   have q112 := Oom.fuse_neg _ _ _ _ _ _ q111 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q109
   have q113 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q73 q105 q112)
   have q114 := Oom.fuse_cancel _ _ _ _ _ _ q79 q57 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q115 := Oom.fuse_both _ _ _ _ _ _ q114 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
   have q116 := Oom.fuse_pos _ _ _ _ _ _ q115 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q113
   let q117 := f.progress * q4
   have q118 := And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q117))
   let q119 := Oom.L q4
   have q120 := Oom.fuse_left _ _ _ _ _ _ q10 q119 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q121 := Oom.fuse_cancel _ _ _ _ _ _ q120 q11 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q122 := Oom.L q117
   have q123 := Oom.fuse_cancel _ _ _ _ _ _ q121 q122 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q124 := Oom.fuse_both _ _ _ _ _ _ q123 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q125 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ q4) _ (shield_eq 2001) (@Eq.refl Bool true)
   have q126 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2001)
   have q127 := Oom.fuse_right _ _ _ _ _ _ q126 q9 (Int.ofNat 2001) (Int.negSucc 0) rfl
   let q128 := Oom.L c.p
   have q129 := Oom.fuse_left _ _ _ _ _ _ q127 q128 (Int.ofNat 2001) (Int.ofNat 1) rfl
   have q130 := Oom.fuse_cancel _ _ _ _ _ _ q129 q119 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q131 := Oom.fuse_both _ _ _ _ _ _ q130 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q132 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.p_eq c))
   have q133 := Oom.fuse_right _ _ _ _ _ _ q8 q9 (Int.ofNat 1) (Int.negSucc 0) rfl
   let q134 := Oom.L (2 ^ c.dp)
   have q135 := Oom.fuse_left _ _ _ _ _ _ q133 q134 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q136 := Oom.fuse_cancel _ _ _ _ _ _ q135 q128 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q137 := Oom.fuse_both _ _ _ _ _ _ q136 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q138 := Oom.fuse_cancel _ _ _ _ _ _ q21 q9 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q139 := Oom.fuse_cancel _ _ _ _ _ _ q138 q134 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q140 := Oom.fuse_both _ _ _ _ _ _ q139 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q141 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q134 (Oom.dot (Int.ofNat 1) q9 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dp)))
   have q142 := Oom.fuse_pos _ _ _ _ _ _ q140 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q141
   have q143 := Oom.fuse_neg _ _ _ _ _ _ q137 rfl rfl rfl false false q142
   have q144 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q128 (Oom.dot (Int.ofNat 1) q134 Oom.dotZ)))) _ q132 q143
   have q145 := Oom.fuse_cancel _ _ _ _ _ _ q138 q128 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q146 := Oom.fuse_both _ _ _ _ _ _ q145 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q147 := Oom.fuse_pos _ _ _ _ _ _ q146 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q144)
   have q148 := Oom.fuse_neg _ _ _ _ _ _ q131 rfl rfl rfl false false q147
   have q149 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2001) (Int.ofNat 1)
   let q150 := Oom.V c.M
   have q151 := Oom.fuse_right _ _ _ _ _ _ q149 q150 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
     (Int.negSucc 2000999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
   have q152 := Oom.fuse_cancel _ _ _ _ _ _ q151 q9 (Int.negSucc 2000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q153 := Oom.fuse_both _ _ _ _ _ _ q152 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q156 := fun (q154 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q150 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.M_lower c)
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q150 _ _ rfl) q154)
   have q157 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
   have q158 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q157)
   have q159 := Oom.fuse_cancel _ _ _ _ _ _ q21 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q160 := Oom.fuse_both _ _ _ _ _ _ q159 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
   have q161 := Oom.fuse_pos _ _ _ _ _ _ q160 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q158
   have q162 := Oom.fuse_left _ _ _ _ _ _ q8 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q163 := Oom.fuse_cancel _ _ _ _ _ _ q162 q150 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q164 := Oom.fuse_both _ _ _ _ _ _ q163 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
   have q165 := Oom.fuse_neg _ _ _ _ _ _ q164 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q161
   have q166 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q156 q165)
   have q167 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
     (Int.ofNat 2001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
   have q168 := Oom.fuse_cancel _ _ _ _ _ _ q167 q150 (Int.negSucc 2000999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q169 := @Eq.refl ℤ (Int.negSucc 2001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
   have q170 := Oom.fuse_both _ _ _ _ _ _ q168 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q169
   have q171 := Oom.fuse_pos _ _ _ _ _ _ q170 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q166
   let q173 := Oom.V (shield 1000000000000000000 * c.S)
   have q175 := fun (q172 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q9 (Oom.dot (Int.negSucc 0) q173 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dp_lower c) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q173 q9 _ _ rfl) q172)
   have q176 := Oom.fuse_right _ _ _ _ _ _ q8 q150 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
     (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) rfl
   have q177 := Oom.fuse_left _ _ _ _ _ _ q176 q173 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q178 := Oom.fuse_cancel _ _ _ _ _ _ q177 q9 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q179 := Oom.fuse_both _ _ _ _ _ _ q178 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q180 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
   have q181 := Oom.fuse_right _ _ _ _ _ _ q180 q150 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
     (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) rfl
   have q182 := Oom.fuse_left _ _ _ _ _ _ q181 (Oom.V c.S) (Int.negSucc 999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
   have q183 := Oom.fuse_cancel _ _ _ _ _ _ q182 q173 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q184 := Oom.fuse_both _ _ _ _ _ _ q183 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   let q186 := Oom.V (shield 1000000000000000000 * c.dS)
   have q188 := fun (q185 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.S) (Oom.dot (Int.negSucc 0) q186 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.S_lower c) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q186 _ _ _ rfl) q185)
   have q189 := Oom.fuse_right _ _ _ _ _ _ q8 q150 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) rfl
   have q190 := Oom.fuse_left _ _ _ _ _ _ q189 q186 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q191 := Oom.fuse_cancel _ _ _ _ _ _ q190 (Oom.V c.S) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q192 := Oom.fuse_both _ _ _ _ _ _ q191 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q193 := Oom.fuse_right _ _ _ _ _ _ q180 q150 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) rfl
   have q194 := Oom.fuse_left _ _ _ _ _ _ q193 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
   have q195 := Oom.fuse_cancel _ _ _ _ _ _ q194 q186 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q196 := Oom.fuse_both _ _ _ _ _ _ q195 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   let q198 := Oom.V (shield 1000000000000000000 * c.R)
   have q200 := fun (q197 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) q198 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dS_lower c) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q198 _ _ _ rfl) q197)
   have q201 := Oom.fuse_right _ _ _ _ _ _ q8 q150 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) rfl
   have q202 := Oom.fuse_left _ _ _ _ _ _ q201 q198 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q203 := Oom.fuse_cancel _ _ _ _ _ _ q202 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q204 := Oom.fuse_both _ _ _ _ _ _ q203 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q205 := Oom.fuse_right _ _ _ _ _ _ q180 q150 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
   have q206 := Oom.fuse_left _ _ _ _ _ _ q205 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
   have q207 := Oom.fuse_cancel _ _ _ _ _ _ q206 q198 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q208 := Oom.fuse_both _ _ _ _ _ _ q207 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   let q210 := Oom.V (shield 1000000000000000000 * c.R0)
   have q212 := fun (q209 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) q210 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R_lower c) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q210 _ _ _ rfl) q209)
   have q213 := Oom.fuse_right _ _ _ _ _ _ q8 q150 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
   have q214 := Oom.fuse_left _ _ _ _ _ _ q213 q210 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q215 := Oom.fuse_cancel _ _ _ _ _ _ q214 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q216 := Oom.fuse_both _ _ _ _ _ _ q215 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q217 := Oom.fuse_right _ _ _ _ _ _ q180 q150 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
   have q218 := Oom.fuse_left _ _ _ _ _ _ q217 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
   have q219 := Oom.fuse_cancel _ _ _ _ _ _ q218 q210 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q220 := Oom.fuse_both _ _ _ _ _ _ q219 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   let q222 := Oom.V (shield 1000000000000000000 * c.M)
   have q224 := fun (q221 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) q222 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R0_lower c) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q222 _ _ _ rfl) q221)
   have q225 := Oom.fuse_right _ _ _ _ _ _ q8 q150 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
   have q226 := Oom.fuse_left _ _ _ _ _ _ q225 q222 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q227 := Oom.fuse_cancel _ _ _ _ _ _ q226 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q228 := Oom.fuse_both _ _ _ _ _ _ q227 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q229 := Oom.fuse_cancel _ _ _ _ _ _ q21 q150 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
   have q230 := Oom.fuse_cancel _ _ _ _ _ _ q229 q222 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q231 := Oom.fuse_both _ _ _ _ _ _ q230 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q232 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q222 (Oom.dot (Int.negSucc 999999999999999999) q150 Oom.dotZ))) (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
     (shield_eq 1000000000000000000))
   have q233 := Oom.fuse_pos _ _ _ _ _ _ q231 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q232
   have q234 := Oom.fuse_neg _ _ _ _ _ _ q228 rfl rfl rfl false false q233
   have q235 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q224 q234)
   have q236 := Oom.fuse_cancel _ _ _ _ _ _ q229 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q237 := Oom.fuse_both _ _ _ _ _ _ q236 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q238 := Oom.fuse_pos _ _ _ _ _ _ q237 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q235
   have q239 := Oom.fuse_neg _ _ _ _ _ _ q220 rfl rfl rfl false false q238
   have q240 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q210 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R0) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
     (shield_eq 1000000000000000000)) q239
   have q241 := Oom.fuse_cancel _ _ _ _ _ _ q21 q150 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
   have q242 := Oom.fuse_cancel _ _ _ _ _ _ q241 q210 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q243 := Oom.fuse_both _ _ _ _ _ _ q242 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q244 := Oom.fuse_pos _ _ _ _ _ _ q243 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q240)
   have q245 := Oom.fuse_neg _ _ _ _ _ _ q216 rfl rfl rfl false false q244
   have q246 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q212 q245)
   have q247 := Oom.fuse_cancel _ _ _ _ _ _ q241 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q248 := Oom.fuse_both _ _ _ _ _ _ q247 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q249 := Oom.fuse_pos _ _ _ _ _ _ q248 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q246
   have q250 := Oom.fuse_neg _ _ _ _ _ _ q208 rfl rfl rfl false false q249
   have q251 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q198 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
     (shield_eq 1000000000000000000)) q250
   have q252 := Oom.fuse_cancel _ _ _ _ _ _ q21 q150 (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
   have q253 := Oom.fuse_cancel _ _ _ _ _ _ q252 q198 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q254 := Oom.fuse_both _ _ _ _ _ _ q253 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q255 := Oom.fuse_pos _ _ _ _ _ _ q254 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q251)
   have q256 := Oom.fuse_neg _ _ _ _ _ _ q204 rfl rfl rfl false false q255
   have q257 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q200 q256)
   have q258 := Oom.fuse_cancel _ _ _ _ _ _ q252 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q259 := Oom.fuse_both _ _ _ _ _ _ q258 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q260 := Oom.fuse_pos _ _ _ _ _ _ q259 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q257
   have q261 := Oom.fuse_neg _ _ _ _ _ _ q196 rfl rfl rfl false false q260
   have q262 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q186 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dS) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
     (shield_eq 1000000000000000000)) q261
   have q263 := Oom.fuse_cancel _ _ _ _ _ _ q21 q150 (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) rfl
   have q264 := Oom.fuse_cancel _ _ _ _ _ _ q263 q186 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q265 := Oom.fuse_both _ _ _ _ _ _ q264 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q266 := Oom.fuse_pos _ _ _ _ _ _ q265 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q262)
   have q267 := Oom.fuse_neg _ _ _ _ _ _ q192 rfl rfl rfl false false q266
   have q268 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q188 q267)
   have q269 := Oom.fuse_cancel _ _ _ _ _ _ q263 (Oom.V c.S) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q270 := Oom.fuse_both _ _ _ _ _ _ q269 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q271 := Oom.fuse_pos _ _ _ _ _ _ q270 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q268
   have q272 := Oom.fuse_neg _ _ _ _ _ _ q184 rfl rfl rfl false false q271
   have q273 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q173 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.S) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
     (shield_eq 1000000000000000000)) q272
   have q274 := Oom.fuse_cancel _ _ _ _ _ _ q21 q150 (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
   have q275 := Oom.fuse_cancel _ _ _ _ _ _ q274 q173 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q276 := Oom.fuse_both _ _ _ _ _ _ q275 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q277 := Oom.fuse_pos _ _ _ _ _ _ q276 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q273)
   have q278 := Oom.fuse_neg _ _ _ _ _ _ q179 rfl rfl rfl false false q277
   have q279 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q175 q278)
   have q280 := Oom.fuse_pos _ _ _ _ _ _ q153 rfl rfl rfl true _ q171 q279
   have q281 := Oom.fuse_cancel _ _ _ _ _ _ q10 q119 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q282 := Oom.fuse_both _ _ _ _ _ _ q281 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q283 := Oom.fuse_neg _ _ _ _ _ _ q282 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q280
   let q284 := Oom.dot (Int.negSucc 0) q119 Oom.dotZ
   let q285 := Oom.dot (Int.negSucc 0) Oom.dotU q284
   have q286 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q119 (Oom.dot (Int.ofNat 2001) q128 Oom.dotZ)))) (Oom.Miss false q285) _ q125 q148 q283
   have q287 := Oom.fuse_cancel _ _ _ _ _ _ q22 q119 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q288 := Oom.fuse_both _ _ _ _ _ _ q287 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q289 := Oom.fuse_pos _ _ _ _ _ _ q288 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q286)
   have q290 := Oom.fuse_neg _ _ _ _ _ _ q124 rfl rfl rfl false false q289
   have q293 := fun (q291 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q11 (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (@Format.started c f) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ _ q11 _ _ rfl) q291)
   have q294 := Oom.fuse_left _ _ _ _ _ _ q8 (Oom.L 1) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q295 := Oom.fuse_cancel _ _ _ _ _ _ q294 q11 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q296 := Oom.fuse_both _ _ _ _ _ _ q295 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q297 := Oom.fuse_cancel _ _ _ _ _ _ q21 (Oom.L 1) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q298 := Oom.fuse_both _ _ _ _ _ _ q297 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q299 := Oom.fuse_pos _ _ _ _ _ _ q298 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 1 rfl 0 (@Eq.refl Bool true)))
   have q300 := Oom.fuse_neg _ _ _ _ _ _ q296 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q299
   have q301 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q293 q300)
   have q302 := Oom.fuse_left _ _ _ _ _ _ q21 q9 (Int.negSucc 2000) (Int.negSucc 2000) rfl
   have q303 := Oom.fuse_cancel _ _ _ _ _ _ q302 q11 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q304 := Oom.fuse_both _ _ _ _ _ _ q303 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q305 := Oom.fuse_pos _ _ _ _ _ _ q304 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q280 q301
   have q306 := Oom.fuse_cancel _ _ _ _ _ _ q12 q122 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q307 := Oom.fuse_both _ _ _ _ _ _ q306 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q308 := Oom.fuse_neg _ _ _ _ _ _ q307 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q305
   have q309 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q122 (Oom.dot (Int.ofNat 1) q11 (Oom.dot (Int.ofNat 1) q119 Oom.dotZ))))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) q122 Oom.dotZ))) _ q118 q290 q308
   have q310 := Oom.fuse_cancel _ _ _ _ _ _ q23 q122 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q311 := Oom.fuse_both _ _ _ _ _ _ q310 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q312 := Oom.fuse_pos _ _ _ _ _ _ q311 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q309)
   have q313 := Oom.fuse_left _ _ _ _ _ _ q12 q122 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q314 := Oom.fuse_cancel _ _ _ _ _ _ q313 q56 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q315 := Oom.fuse_both _ _ _ _ _ _ q314 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q316 := Oom.fuse_neg _ _ _ _ _ _ q315 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q312
   have q317 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q56 (Oom.dot (Int.ofNat 1) q122 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) q316
   have q318 := Oom.fuse_pos _ _ _ _ _ _ q68 rfl rfl rfl true _ q116 (Oom.FM.Forward.toHolds _ _ q317)
   have q319 := Oom.fuse_neg _ _ _ _ _ _ q64 rfl rfl rfl false false q318
   have q320 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 1)
   have q321 := Oom.fuse_left _ _ _ _ _ _ q320 q9 (Int.negSucc 2000) (Int.negSucc 2000) rfl
   have q322 := Oom.fuse_left _ _ _ _ _ _ q321 q11 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q323 := Oom.fuse_cancel _ _ _ _ _ _ q322 q13 (Int.negSucc 1) (Int.ofNat 1) rfl
   have q324 := Oom.fuse_both _ _ _ _ _ _ q323 Oom.dotU (Int.negSucc 2) (Int.negSucc 18) (Int.negSucc 40) rfl
   have q325 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
     (Int.ofNat 2001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041)
   have q326 := Oom.fuse_cancel _ _ _ _ _ _ q325 q150 (Int.negSucc 2000999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q327 := @Eq.refl ℤ (Int.negSucc 2001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040)
   have q328 := Oom.fuse_both _ _ _ _ _ _ q326 Oom.dotU (Int.negSucc 40) (Int.negSucc 999999999999999999) (Int.negSucc 0) q327
   have q329 := Oom.fuse_pos _ _ _ _ _ _ q328 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q166
   have q330 := Oom.fuse_both _ _ _ _ _ _ q152 Oom.dotU (Int.negSucc 40) (Int.ofNat 0) (Int.negSucc 40) rfl
   have q331 := Oom.fuse_pos _ _ _ _ _ _ q330 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q329 q279
   have q332 := Oom.fuse_both _ _ _ _ _ _ q303 Oom.dotU (Int.negSucc 40) (Int.ofNat 0) (Int.negSucc 40) rfl
   have q333 := Oom.fuse_pos _ _ _ _ _ _ q332 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q331 q301
   have q334 := Oom.fuse_pos _ _ _ _ _ _ q324 rfl rfl rfl true _ q333 q98
   have q335 := Oom.fuse_cancel _ _ _ _ _ _ q49 q51 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q336 := Oom.fuse_both _ _ _ _ _ _ q335 Oom.dotU (Int.negSucc 0) (Int.ofNat 2) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
   have q337 := Oom.fuse_neg _ _ _ _ _ _ q336 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q334
   have q338 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q60 q319 q337)
   have q339 := Oom.fuse_cancel _ _ _ _ _ _ q23 q13 (Int.negSucc 1) (Int.ofNat 2) rfl
   have q340 := Oom.fuse_cancel _ _ _ _ _ _ q339 q51 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q341 := Oom.fuse_both _ _ _ _ _ _ q340 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q342 := Oom.fuse_pos _ _ _ _ _ _ q341 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q338
   have q343 := Oom.fuse_neg _ _ _ _ _ _ q54 rfl rfl rfl false false q342
   have q344 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q28 (Oom.dot (Int.ofNat 1) q51 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (peak_le q48)) q343
   have q345 := Oom.fuse_pos _ _ _ _ _ _ q40 rfl rfl rfl true _ q45 (Oom.FM.Forward.toHolds _ _ q344)
   have q346 := Oom.fuse_neg _ _ _ _ _ _ q36 rfl rfl rfl false false q345
   have q347 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 1)
   have q348 := Oom.fuse_left _ _ _ _ _ _ q347 q9 (Int.negSucc 2000) (Int.negSucc 2000) rfl
   have q349 := Oom.fuse_left _ _ _ _ _ _ q348 q11 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q350 := Oom.fuse_cancel _ _ _ _ _ _ q349 q13 (Int.negSucc 2) (Int.ofNat 1) rfl
   have q351 := Oom.fuse_both _ _ _ _ _ _ q350 Oom.dotU (Int.negSucc 2) (Int.negSucc 18) (Int.negSucc 59) rfl
   have q352 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 3)
   have q353 := Oom.fuse_left _ _ _ _ _ _ q352 q9 (Int.negSucc 2000) (Int.negSucc 666) rfl
   have q354 := Oom.fuse_cancel _ _ _ _ _ _ q353 q11 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q355 := Oom.fuse_both _ _ _ _ _ _ q354 Oom.dotU (Int.negSucc 59) (Int.ofNat 0) (Int.negSucc 19) rfl
   have q356 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 667) (Int.ofNat 20)
   have q357 := Oom.fuse_right _ _ _ _ _ _ q356 q150 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
     (Int.negSucc 33349999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
   have q358 := Oom.fuse_cancel _ _ _ _ _ _ q357 q9 (Int.negSucc 666) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q359 := Oom.fuse_both _ _ _ _ _ _ q358 Oom.dotU (Int.negSucc 19) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 19))
   have q360 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 33350000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
     (Int.ofNat 33350000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
   have q361 := Oom.fuse_cancel _ _ _ _ _ _ q360 q150 (Int.negSucc 33349999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q362 := @Eq.refl ℤ (Int.negSucc 33350000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
   have q363 := Oom.fuse_both _ _ _ _ _ _ q361 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q362
   have q364 := Oom.fuse_pos _ _ _ _ _ _ q363 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q166
   have q365 := Oom.fuse_pos _ _ _ _ _ _ q359 rfl rfl rfl true _ q364 q279
   have q366 := Oom.fuse_pos _ _ _ _ _ _ q355 rfl rfl rfl true _ q365 q301
   have q367 := Oom.fuse_pos _ _ _ _ _ _ q351 rfl rfl rfl true _ q366 q98
   have q368 := Oom.fuse_cancel _ _ _ _ _ _ q14 q16 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q369 := Oom.fuse_both _ _ _ _ _ _ q368 Oom.dotU (Int.negSucc 0) (Int.ofNat 2) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
   have q370 := Oom.fuse_neg _ _ _ _ _ _ q369 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q367
   have q371 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q32 q346 q370)
   have q372 := Oom.fuse_pos _ _ _ _ _ _ q26 rfl rfl rfl true _ Oom.miss_zero q371
   have q373 := Oom.fuse_neg _ _ _ _ _ _ q20 rfl rfl rfl false false q372
   have q374 := Oom.fuse_cancel _ _ _ _ _ _ q21 q9 (Int.ofNat 2001) (Int.negSucc 2000) rfl
   have q375 := Oom.fuse_cancel _ _ _ _ _ _ q374 q11 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q376 := Oom.fuse_both _ _ _ _ _ _ q375 q13 (Int.ofNat 3) (Int.negSucc 99) (Int.negSucc 96) rfl
   have q377 := Oom.fuse_cancel _ _ _ _ _ _ q376 q18 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q378 := Oom.fuse_both _ _ _ _ _ _ q377 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) rfl
   have q379 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 97) (Int.ofNat 1841)
   have q380 := Oom.fuse_cancel _ _ _ _ _ _ q379 q13 (Int.negSucc 96) (Int.ofNat 1) rfl
   have q381 := Oom.fuse_both _ _ _ _ _ _ q380 Oom.dotU (Int.ofNat 2) (Int.negSucc 18) (Int.negSucc 0) rfl
   have q382 := Oom.fuse_pos _ _ _ _ _ _ q381 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q98
   let q384 := Oom.L q5
   have q387 := Oom.fuse_right _ _ _ _ _ _ q8 q9 (Int.negSucc 2000) (Int.ofNat 2001) rfl
   have q388 := Oom.fuse_right _ _ _ _ _ _ q387 q11 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q389 := Oom.fuse_right _ _ _ _ _ _ q388 q13 (Int.negSucc 99) (Int.ofNat 100) rfl
   have q390 := Oom.fuse_left _ _ _ _ _ _ q389 q384 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q391 := Oom.fuse_cancel _ _ _ _ _ _ q390 q18 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q392 := Oom.fuse_both _ _ _ _ _ _ q391 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q393 := Oom.fuse_left _ _ _ _ _ _ q387 q119 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q394 := Oom.fuse_right _ _ _ _ _ _ q393 q11 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q395 := Oom.fuse_right _ _ _ _ _ _ q394 q13 (Int.negSucc 99) (Int.ofNat 100) (@Eq.refl ℤ (Int.ofNat 100))
   let q396 := Oom.L q3
   have q397 := Oom.fuse_left _ _ _ _ _ _ q395 q396 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q398 := Oom.fuse_cancel _ _ _ _ _ _ q397 q384 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q399 := Oom.fuse_both _ _ _ _ _ _ q398 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q400 := Oom.fuse_left _ _ _ _ _ _ q21 q9 (Int.ofNat 2001) (Int.ofNat 2001) rfl
   have q401 := Oom.fuse_left _ _ _ _ _ _ q400 q119 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q402 := Oom.fuse_cancel _ _ _ _ _ _ q401 q11 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q403 := Oom.fuse_cancel _ _ _ _ _ _ q402 q13 (Int.ofNat 100) (Int.negSucc 99) (@Eq.refl ℤ (Int.ofNat 0))
   have q404 := Oom.fuse_cancel _ _ _ _ _ _ q403 q396 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q405 := Oom.fuse_both _ _ _ _ _ _ q404 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q406 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ q4) _ (shield_eq 2001) (@Eq.refl Bool true)
   have q407 := Oom.fuse_right _ _ _ _ _ _ q126 q9 (Int.negSucc 2000) (Int.ofNat 1) rfl
   have q408 := Oom.fuse_left _ _ _ _ _ _ q407 q128 (Int.negSucc 2000) (Int.negSucc 0) rfl
   have q409 := Oom.fuse_cancel _ _ _ _ _ _ q408 q119 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q410 := Oom.fuse_both _ _ _ _ _ _ q409 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q413 := fun (q411 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q128 (Oom.dot (Int.negSucc 0) q134 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.p_eq c)))
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q134 q128 _ _ rfl) q411)
   have q414 := Oom.fuse_right _ _ _ _ _ _ q8 q9 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q415 := Oom.fuse_left _ _ _ _ _ _ q414 q134 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q416 := Oom.fuse_cancel _ _ _ _ _ _ q415 q128 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q417 := Oom.fuse_both _ _ _ _ _ _ q416 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q418 := Oom.fuse_cancel _ _ _ _ _ _ q21 q9 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q419 := Oom.fuse_cancel _ _ _ _ _ _ q418 q134 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q420 := Oom.fuse_both _ _ _ _ _ _ q419 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q421 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q134 (Oom.dot (Int.negSucc 0) q9 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dp)))
   have q422 := Oom.fuse_pos _ _ _ _ _ _ q420 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q421
   have q423 := Oom.fuse_neg _ _ _ _ _ _ q417 rfl rfl rfl false false q422
   have q424 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q413 q423)
   have q425 := Oom.fuse_cancel _ _ _ _ _ _ q418 q128 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q426 := Oom.fuse_both _ _ _ _ _ _ q425 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q427 := Oom.fuse_pos _ _ _ _ _ _ q426 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q424
   have q428 := Oom.fuse_neg _ _ _ _ _ _ q410 rfl rfl rfl false false q427
   have q429 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q119 (Oom.dot (Int.negSucc 2000) q128 Oom.dotZ)))) _ q406 q428
   have q430 := Oom.fuse_cancel _ _ _ _ _ _ q374 q119 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q431 := Oom.fuse_both _ _ _ _ _ _ q430 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q432 := Oom.fuse_pos _ _ _ _ _ _ q431 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q429)
   have q433 := Oom.fuse_cancel _ _ _ _ _ _ q8 q11 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q434 := Oom.fuse_right _ _ _ _ _ _ q433 q13 (Int.negSucc 99) (Int.ofNat 100) rfl
   let q435 := Oom.L q2
   have q436 := Oom.fuse_left _ _ _ _ _ _ q434 q435 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q437 := Oom.fuse_cancel _ _ _ _ _ _ q436 q396 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q438 := Oom.fuse_both _ _ _ _ _ _ q437 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q439 := Oom.fuse_cancel _ _ _ _ _ _ q21 q13 (Int.ofNat 100) (Int.negSucc 99) rfl
   have q440 := Oom.fuse_cancel _ _ _ _ _ _ q439 q435 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q441 := Oom.fuse_both _ _ _ _ _ _ q440 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q442 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ q2) _ (shield_eq 100) (@Eq.refl Bool true)
   have q443 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q435 (Oom.dot (Int.negSucc 99) q13 Oom.dotZ))) q442
   have q444 := Oom.fuse_pos _ _ _ _ _ _ q441 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q443
   have q445 := Oom.fuse_neg _ _ _ _ _ _ q438 rfl rfl rfl false false q444
   have q446 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 100) (Int.ofNat 1901)
   have q447 := Oom.fuse_cancel _ _ _ _ _ _ q446 q13 (Int.negSucc 99) (Int.ofNat 1) rfl
   have q448 := Oom.fuse_both _ _ _ _ _ _ q447 Oom.dotU (Int.negSucc 0) (Int.negSucc 18) (Int.negSucc 0) rfl
   have q449 := Oom.fuse_pos _ _ _ _ _ _ q448 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q98
   have q450 := Oom.fuse_right _ _ _ _ _ _ q21 q13 (Int.negSucc 99) (Int.negSucc 99) rfl
   have q451 := Oom.fuse_cancel _ _ _ _ _ _ q450 q435 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q452 := Oom.fuse_both _ _ _ _ _ _ q451 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q453 := Oom.fuse_pos _ _ _ _ _ _ q452 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q449 q443
   let q454 := Oom.dot (Int.negSucc 0) q11 Oom.dotZ
   let q455 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q396 (Oom.dot (Int.negSucc 99) q13 q454))
   have q456 := Oom.FM.Forward.constImp (Oom.Miss false q455) _ q453
   have q457 := Oom.fuse_cancel _ _ _ _ _ _ q21 q11 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q458 := Oom.fuse_both _ _ _ _ _ _ q457 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q459 := Oom.fuse_pos _ _ _ _ _ _ q458 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q301
   have q460 := Oom.FM.Forward.constImp (Oom.Miss false q455) _ q459
   have q461 := Oom.FM.Forward.lift3 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q396 (Oom.dot (Int.negSucc 0) q435 q454)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q435 Oom.dotZ))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q454)) _ (Oom.Laws.L_mulRow_lo _ _ _ (@Eq.refl ℕ q3)) q445 q456 q460
   have q462 := Oom.fuse_pos _ _ _ _ _ _ q405 rfl rfl rfl true _ q432 (Oom.FM.Forward.toHolds _ _ q461)
   have q463 := Oom.fuse_neg _ _ _ _ _ _ q399 rfl rfl rfl false false q462
   have q464 := Oom.fuse_right _ _ _ _ _ _ q21 q11 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q465 := Oom.fuse_right _ _ _ _ _ _ q464 q13 (Int.negSucc 99) (Int.negSucc 99) rfl
   have q466 := Oom.fuse_cancel _ _ _ _ _ _ q465 q396 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q467 := Oom.fuse_both _ _ _ _ _ _ q466 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q468 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 100) (Int.ofNat 1)
   have q469 := Oom.fuse_left _ _ _ _ _ _ q468 q11 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q470 := Oom.fuse_cancel _ _ _ _ _ _ q469 q13 (Int.negSucc 99) (Int.ofNat 1) rfl
   have q471 := Oom.fuse_both _ _ _ _ _ _ q470 Oom.dotU (Int.negSucc 0) (Int.negSucc 18) (Int.negSucc 1900) rfl
   have q472 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1901)
   have q473 := Oom.fuse_cancel _ _ _ _ _ _ q472 q11 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q474 := Oom.fuse_both _ _ _ _ _ _ q473 Oom.dotU (Int.negSucc 1900) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q475 := Oom.fuse_pos _ _ _ _ _ _ q474 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q301
   have q476 := Oom.fuse_pos _ _ _ _ _ _ q471 rfl rfl rfl false _ q475 q98
   have q477 := Oom.fuse_pos _ _ _ _ _ _ q467 rfl rfl rfl false _ q476 (Oom.FM.Forward.toHolds _ _ q461)
   let q478 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q384 (Oom.dot (Int.negSucc 99) q13 (Oom.dot (Int.negSucc 0) q11 (Oom.dot (Int.negSucc 2000) q9 Oom.dotZ))))
   have q479 := Oom.FM.Forward.constImp (Oom.Miss false q478) _ q477
   have q480 := Oom.fuse_right _ _ _ _ _ _ q21 q9 (Int.negSucc 2000) (Int.negSucc 2000) rfl
   have q481 := Oom.fuse_cancel _ _ _ _ _ _ q480 q119 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q482 := Oom.fuse_both _ _ _ _ _ _ q481 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q483 := Oom.fuse_pos _ _ _ _ _ _ q170 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q166
   have q484 := Oom.fuse_pos _ _ _ _ _ _ q153 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q483 q279
   have q485 := Oom.fuse_pos _ _ _ _ _ _ q482 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q484 (Oom.FM.Forward.toHolds _ _ q429)
   have q486 := Oom.FM.Forward.constImp (Oom.Miss false q478) _ q485
   have q487 := Oom.FM.Forward.lift3 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q384 (Oom.dot (Int.negSucc 0) q396 q284)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q396 Oom.dotZ))) (Oom.Miss false q285) _ (Oom.Laws.L_mulRow_lo _ _ _ (@Eq.refl ℕ q5)) q463 q479 q486
   have q488 := Oom.fuse_cancel _ _ _ _ _ _ q375 q13 (Int.ofNat 100) (Int.negSucc 99) rfl
   have q489 := Oom.fuse_cancel _ _ _ _ _ _ q488 q384 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q490 := Oom.fuse_both _ _ _ _ _ _ q489 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q491 := Oom.fuse_pos _ _ _ _ _ _ q490 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q487)
   have q492 := Oom.fuse_neg _ _ _ _ _ _ q392 rfl rfl rfl true true q491
   have q496 := fun (q1 : Nat.lt q5 q7) => have q386 := (fun (q383 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q18 (Oom.dot (Int.negSucc 0) q384 Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q1)
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q384 q18 _ _ rfl) q383) :); have q493 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q386 q492) :);
     have q494 := (Oom.fuse_pos _ _ _ _ _ _ q378 rfl rfl rfl false _ q382 q493 :); (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q18 (Oom.dot (Int.ofNat 1) q16 Oom.dotZ)))) _
                                                                                      (@Oom.Laws.L_leRow q7 _ (@Oom.sum_bound _ _ _)) q373 q494 :)
   exact Nat.le_of_not_gt q496)

lemma digits (z) (hz : x.auction.accepts z) (w) :
    ((x.swap z).batch w).pile * 2 < cap c := by (set_option backward.isDefEq.respectTransparency false in
                                                 have q2 := @Nat.instNeZeroSucc 1
                                                 let q3 := Batch.pile (Exchange.batch (swap x z) w) * 2
                                                 let q5 := Oom.L q3
                                                 let q6 := Oom.L (Batch.pile (Exchange.batch (swap x z) w))
                                                 have q9 := fun (q4 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q5 (Oom.dot (Int.ofNat 1) (Oom.L 2) (Oom.dot (Int.ofNat 1) q6 Oom.dotZ))))) (q7 : Oom.Miss false
                                                   (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q5 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q3)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q5 _ _ _
                                                   (@Oom.Order.step _ _ q6 _ _ _ rfl) rfl) q4) q7
                                                 have q10 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                 let q11 := Oom.V c.dp
                                                 have q12 := Oom.fuse_right _ _ _ _ _ _ q10 q11 (Int.ofNat 2002) (Int.negSucc 2001) rfl
                                                 have q13 := Oom.fuse_left _ _ _ _ _ _ q12 q6 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q14 := Oom.fuse_left _ _ _ _ _ _ q13 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q15 := Oom.fuse_cancel _ _ _ _ _ _ q14 q5 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q16 := Oom.fuse_both _ _ _ _ _ _ q15 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                 have q17 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                 have q18 := Oom.fuse_left _ _ _ _ _ _ q17 q11 (Int.negSucc 2001) (Int.negSucc 2001) rfl
                                                 have q19 := Oom.fuse_left _ _ _ _ _ _ q18 q6 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q20 := Oom.fuse_cancel _ _ _ _ _ _ q19 (Oom.L 2) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                 have q21 := Oom.fuse_both _ _ _ _ _ _ q20 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                 let q23 := c.p ^ shield 2001
                                                 let q24 := Oom.L ((next t).progress * q23)
                                                 let q25 := Oom.L q23
                                                 let q26 := Oom.L (next t).progress
                                                 have q29 := fun (q22 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q24 (Oom.dot (Int.ofNat 1) q25 (Oom.dot (Int.ofNat 1) q26 Oom.dotZ))))) (q27 : Oom.Miss false
                                                   (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q24 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ q23 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q24 _ _ _
                                                   (@Oom.Order.step _ _ q26 q25 _ _ rfl) rfl) q22) q27
                                                 have q30 := Oom.fuse_left _ _ _ _ _ _ q12 q26 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q31 := Oom.fuse_left _ _ _ _ _ _ q30 q25 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q32 := Oom.fuse_cancel _ _ _ _ _ _ q31 q24 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q33 := Oom.fuse_both _ _ _ _ _ _ q32 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q34 := Oom.fuse_both _ _ _ _ _ _ q17 q11 (Int.negSucc 2001) (Int.ofNat 2001) (Int.negSucc 0) rfl
                                                 have q35 := Oom.fuse_left _ _ _ _ _ _ q34 q26 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q36 := Oom.fuse_cancel _ _ _ _ _ _ q35 q25 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                 have q37 := Oom.fuse_both _ _ _ _ _ _ q36 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q38 := Oom.fuse_right _ _ _ _ _ _ q10 q11 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                 let q39 := Oom.L c.p
                                                 have q40 := Oom.fuse_left _ _ _ _ _ _ q38 q39 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q41 := Oom.fuse_cancel _ _ _ _ _ _ q40 q26 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q42 := Oom.fuse_both _ _ _ _ _ _ q41 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q43 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.p_eq c))
                                                 have q44 := Oom.fuse_cancel _ _ _ _ _ _ q17 q11 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 let q45 := Oom.L (2 ^ c.dp)
                                                 have q46 := Oom.fuse_cancel _ _ _ _ _ _ q44 q45 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                 have q47 := Oom.fuse_both _ _ _ _ _ _ q46 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                 have q48 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q45 (Oom.dot (Int.ofNat 1) q11 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dp)))
                                                 have q49 := Oom.fuse_pos _ _ _ _ _ _ q47 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q48
                                                 have q50 := Oom.fuse_left _ _ _ _ _ _ q38 q45 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q51 := Oom.fuse_cancel _ _ _ _ _ _ q50 q39 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q52 := Oom.fuse_both _ _ _ _ _ _ q51 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q53 := Oom.fuse_neg _ _ _ _ _ _ q52 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q49
                                                 have q54 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q39 (Oom.dot (Int.ofNat 1) q45 Oom.dotZ)))) _ q43 q53
                                                 have q55 := Oom.fuse_cancel _ _ _ _ _ _ q44 q39 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                 have q56 := Oom.fuse_both _ _ _ _ _ _ q55 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                 have q57 := Oom.fuse_pos _ _ _ _ _ _ q56 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q54)
                                                 have q58 := Oom.fuse_neg _ _ _ _ _ _ q42 rfl rfl rfl false false q57
                                                 have q59 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q26 (Oom.dot (Int.ofNat 1) q39 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (@Format.early c
                                                   (next t))) q58
                                                 have q60 := Oom.fuse_cancel _ _ _ _ _ _ q44 q26 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                 have q61 := Oom.fuse_both _ _ _ _ _ _ q60 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                 have q62 := Oom.fuse_pos _ _ _ _ _ _ q61 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q59)
                                                 have q63 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ q23) _ (shield_eq 2001) (@Eq.refl Bool true)
                                                 have q64 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2001)
                                                 have q65 := Oom.fuse_right _ _ _ _ _ _ q64 q11 (Int.ofNat 2001) (Int.negSucc 0) rfl
                                                 have q66 := Oom.fuse_left _ _ _ _ _ _ q65 q39 (Int.ofNat 2001) (Int.ofNat 1) rfl
                                                 have q67 := Oom.fuse_cancel _ _ _ _ _ _ q66 q25 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q68 := Oom.fuse_both _ _ _ _ _ _ q67 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                 have q69 := Oom.fuse_neg _ _ _ _ _ _ q68 rfl rfl rfl false false q57
                                                 let q71 := Oom.V (shield 1000000000000000000 * c.S)
                                                 have q73 := fun (q70 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q11 (Oom.dot (Int.negSucc 0) q71 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dp_lower c)
                                                   (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q71 q11 _ _ rfl) q70)
                                                 have q74 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                                                 have q75 := Oom.fuse_left _ _ _ _ _ _ q74 (Oom.V c.S) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                 have q76 := Oom.fuse_cancel _ _ _ _ _ _ q75 q71 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q77 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                 have q78 := Oom.fuse_both _ _ _ _ _ _ q76 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                   (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q77
                                                 let q80 := Oom.V (shield 1000000000000000000 * c.dS)
                                                 have q82 := fun (q79 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.S) (Oom.dot (Int.negSucc 0) q80 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.S_lower c)
                                                   (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q80 _ _ _ rfl) q79)
                                                 let q84 := Oom.V (shield 1000000000000000000 * c.R)
                                                 have q86 := fun (q83 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) q84 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dS_lower c)
                                                   (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q84 _ _ _ rfl) q83)
                                                 let q88 := Oom.V (shield 1000000000000000000 * c.R0)
                                                 have q90 := fun (q87 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) q88 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R_lower c)
                                                   (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q88 _ _ _ rfl) q87)
                                                 have q91 := Oom.fuse_cancel _ _ _ _ _ _ q17 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q92 := Oom.fuse_both _ _ _ _ _ _ q91 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                 let q94 := Oom.V (shield 1000000000000000000 * c.M)
                                                 have q96 := fun (q93 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) q94 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R0_lower c)
                                                   (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q94 _ _ _ rfl) q93)
                                                 have q97 := Oom.fuse_cancel _ _ _ _ _ _ q17 (Oom.V c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q98 := Oom.fuse_both _ _ _ _ _ _ q97 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                                 have q101 := fun (q99 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.M) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) =>
                                                   Oom.Laws.V_le _ _ (Scale.M_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q99)
                                                 have q102 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                                                 have q103 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q102)
                                                 have q104 := Oom.fuse_cancel _ _ _ _ _ _ q17 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q105 := Oom.fuse_both _ _ _ _ _ _ q104 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                                 have q106 := Oom.fuse_pos _ _ _ _ _ _ q105 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q103
                                                 have q107 := Oom.fuse_left _ _ _ _ _ _ q10 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q108 := Oom.fuse_cancel _ _ _ _ _ _ q107 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q109 := Oom.fuse_both _ _ _ _ _ _ q108 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
                                                 have q110 := Oom.fuse_neg _ _ _ _ _ _ q109 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q106
                                                 have q111 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q101 q110)
                                                 have q112 := Oom.fuse_pos _ _ _ _ _ _ q98 rfl rfl rfl true _ Oom.miss_zero q111
                                                 have q113 := Oom.fuse_left _ _ _ _ _ _ q74 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                 have q114 := Oom.fuse_cancel _ _ _ _ _ _ q113 q94 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q115 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000)
                                                 have q116 := Oom.fuse_both _ _ _ _ _ _ q114 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) q115
                                                 have q117 := Oom.fuse_neg _ _ _ _ _ _ q116 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q112
                                                 have q118 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q94 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.M) Oom.dotZ)))) _
                                                   (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q117
                                                 have q119 := Oom.fuse_cancel _ _ _ _ _ _ q17 q94 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q120 := Oom.fuse_both _ _ _ _ _ _ q119 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                 have q121 := Oom.fuse_pos _ _ _ _ _ _ q120 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q118)
                                                 have q122 := Oom.fuse_left _ _ _ _ _ _ q10 q94 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q123 := Oom.fuse_cancel _ _ _ _ _ _ q122 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q124 := Oom.fuse_both _ _ _ _ _ _ q123 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q115
                                                 have q125 := Oom.fuse_neg _ _ _ _ _ _ q124 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q121
                                                 have q126 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q96 q125)
                                                 have q127 := Oom.fuse_pos _ _ _ _ _ _ q92 rfl rfl rfl true _ Oom.miss_zero q126
                                                 have q128 := Oom.fuse_left _ _ _ _ _ _ q74 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                 have q129 := Oom.fuse_cancel _ _ _ _ _ _ q128 q88 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q130 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                 have q131 := Oom.fuse_both _ _ _ _ _ _ q129 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q130
                                                 have q132 := Oom.fuse_neg _ _ _ _ _ _ q131 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q127
                                                 have q133 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q88 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R0) Oom.dotZ)))) _
                                                   (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q132
                                                 have q134 := Oom.fuse_cancel _ _ _ _ _ _ q17 q88 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q135 := Oom.fuse_both _ _ _ _ _ _ q134 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                   (Int.ofNat 0) rfl
                                                 have q136 := Oom.fuse_pos _ _ _ _ _ _ q135 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q133)
                                                 have q137 := Oom.fuse_left _ _ _ _ _ _ q10 q88 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q138 := Oom.fuse_cancel _ _ _ _ _ _ q137 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q139 := Oom.fuse_both _ _ _ _ _ _ q138 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                   (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q130
                                                 have q140 := Oom.fuse_neg _ _ _ _ _ _ q139 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q136
                                                 have q141 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q90 q140)
                                                 have q142 := Oom.fuse_cancel _ _ _ _ _ _ q17 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q143 := Oom.fuse_both _ _ _ _ _ _ q142 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                   (Int.ofNat 0) rfl
                                                 have q144 := Oom.fuse_pos _ _ _ _ _ _ q143 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q141
                                                 have q145 := Oom.fuse_left _ _ _ _ _ _ q74 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                 have q146 := Oom.fuse_cancel _ _ _ _ _ _ q145 q84 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q147 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                                 have q148 := Oom.fuse_both _ _ _ _ _ _ q146 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                   (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q147
                                                 have q149 := Oom.fuse_neg _ _ _ _ _ _ q148 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q144
                                                 have q150 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q84 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R) Oom.dotZ)))) _
                                                   (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q149
                                                 have q151 := Oom.fuse_cancel _ _ _ _ _ _ q17 q84 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q152 := Oom.fuse_both _ _ _ _ _ _ q151 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                                   (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                 have q153 := Oom.fuse_pos _ _ _ _ _ _ q152 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q150)
                                                 have q154 := Oom.fuse_left _ _ _ _ _ _ q10 q84 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q155 := Oom.fuse_cancel _ _ _ _ _ _ q154 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q156 := Oom.fuse_both _ _ _ _ _ _ q155 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                   (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q147
                                                 have q157 := Oom.fuse_neg _ _ _ _ _ _ q156 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q153
                                                 have q158 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q86 q157)
                                                 have q159 := Oom.fuse_cancel _ _ _ _ _ _ q17 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q160 := Oom.fuse_both _ _ _ _ _ _ q159 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                                   (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                 have q161 := Oom.fuse_pos _ _ _ _ _ _ q160 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q158
                                                 have q162 := Oom.fuse_left _ _ _ _ _ _ q74 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                 have q163 := Oom.fuse_cancel _ _ _ _ _ _ q162 q80 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q164 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                 have q165 := Oom.fuse_both _ _ _ _ _ _ q163 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                   (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q164
                                                 have q166 := Oom.fuse_neg _ _ _ _ _ _ q165 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q161
                                                 have q167 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q80 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dS) Oom.dotZ)))) _
                                                   (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q166
                                                 have q168 := Oom.fuse_cancel _ _ _ _ _ _ q17 q80 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q169 := Oom.fuse_both _ _ _ _ _ _ q168 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                   (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                 have q170 := Oom.fuse_pos _ _ _ _ _ _ q169 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q167)
                                                 have q171 := Oom.fuse_left _ _ _ _ _ _ q10 q80 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q172 := Oom.fuse_cancel _ _ _ _ _ _ q171 (Oom.V c.S) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q173 := Oom.fuse_both _ _ _ _ _ _ q172 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                   (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q164
                                                 have q174 := Oom.fuse_neg _ _ _ _ _ _ q173 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q170
                                                 have q175 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q82 q174)
                                                 have q176 := Oom.fuse_cancel _ _ _ _ _ _ q17 (Oom.V c.S) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q177 := Oom.fuse_both _ _ _ _ _ _ q176 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                   (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                 have q178 := Oom.fuse_pos _ _ _ _ _ _ q177 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q175
                                                 have q179 := Oom.fuse_neg _ _ _ _ _ _ q78 rfl rfl rfl false false q178
                                                 have q180 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q71 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.S) Oom.dotZ)))) _
                                                   (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q179
                                                 have q181 := Oom.fuse_cancel _ _ _ _ _ _ q17 q71 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q182 := Oom.fuse_both _ _ _ _ _ _ q181 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                   (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                 have q183 := Oom.fuse_pos _ _ _ _ _ _ q182 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q180)
                                                 have q184 := Oom.fuse_left _ _ _ _ _ _ q10 q71 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q185 := Oom.fuse_cancel _ _ _ _ _ _ q184 q11 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q186 := Oom.fuse_both _ _ _ _ _ _ q185 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                   (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q77
                                                 have q187 := Oom.fuse_neg _ _ _ _ _ _ q186 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q183
                                                 have q188 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q73 q187)
                                                 have q189 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2001) (Int.ofNat 2001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                 have q190 := Oom.fuse_cancel _ _ _ _ _ _ q189 q11 (Int.negSucc 2000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q191 := @Eq.refl ℤ (Int.negSucc 2001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                 have q192 := Oom.fuse_both _ _ _ _ _ _ q190 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                   (Int.negSucc 0) q191
                                                 have q193 := Oom.fuse_pos _ _ _ _ _ _ q192 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q188
                                                 have q194 := Oom.fuse_right _ _ _ _ _ _ q10 q11 (Int.ofNat 2001) (Int.negSucc 2000) rfl
                                                 have q195 := Oom.fuse_cancel _ _ _ _ _ _ q194 q25 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q196 := Oom.fuse_both _ _ _ _ _ _ q195 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                 have q197 := Oom.fuse_neg _ _ _ _ _ _ q196 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q193
                                                 have q198 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q25 (Oom.dot (Int.ofNat 2001) q39 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                   (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q25 Oom.dotZ))) _ q63 q69 q197
                                                 have q199 := Oom.fuse_pos _ _ _ _ _ _ q37 rfl rfl rfl true _ q62 (Oom.FM.Forward.toHolds _ _ q198)
                                                 have q200 := Oom.fuse_neg _ _ _ _ _ _ q33 rfl rfl rfl false false q199
                                                 have q201 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2002) (Int.ofNat 2002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                 have q202 := Oom.fuse_cancel _ _ _ _ _ _ q201 q11 (Int.negSucc 2001) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q203 := @Eq.refl ℤ (Int.negSucc 2002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                 have q204 := Oom.fuse_both _ _ _ _ _ _ q202 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                   (Int.negSucc 0) q203
                                                 have q205 := Oom.fuse_pos _ _ _ _ _ _ q204 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q188
                                                 have q206 := Oom.fuse_cancel _ _ _ _ _ _ q12 q24 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q207 := Oom.fuse_both _ _ _ _ _ _ q206 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                 have q208 := Oom.fuse_neg _ _ _ _ _ _ q207 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q205
                                                 have q209 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q29 q200 q208)
                                                 have q210 := Oom.fuse_cancel _ _ _ _ _ _ q17 q11 (Int.negSucc 2001) (Int.ofNat 2002) rfl
                                                 have q211 := Oom.fuse_cancel _ _ _ _ _ _ q210 q24 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                 have q212 := Oom.fuse_both _ _ _ _ _ _ q211 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                 have q213 := Oom.fuse_pos _ _ _ _ _ _ q212 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q209
                                                 have q214 := Oom.fuse_left _ _ _ _ _ _ q12 q24 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 let q215 := Oom.L (Format.loadCap (next t))
                                                 have q216 := Oom.fuse_cancel _ _ _ _ _ _ q214 q215 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q217 := Oom.fuse_both _ _ _ _ _ _ q216 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q218 := Oom.fuse_neg _ _ _ _ _ _ q217 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q213
                                                 have q219 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q215 (Oom.dot (Int.ofNat 1) q24 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _
                                                   (@Oom.eq_le _ _ rfl)) q218
                                                 have q220 := Oom.fuse_cancel _ _ _ _ _ _ q210 q215 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                 have q221 := Oom.fuse_both _ _ _ _ _ _ q220 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                 have q222 := Oom.fuse_pos _ _ _ _ _ _ q221 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q219)
                                                 have q223 := Oom.fuse_left _ _ _ _ _ _ q12 q215 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q224 := Oom.fuse_cancel _ _ _ _ _ _ q223 q6 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q225 := Oom.fuse_both _ _ _ _ _ _ q224 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q226 := Oom.fuse_neg _ _ _ _ _ _ q225 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q222
                                                 have q227 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q6 (Oom.dot (Int.ofNat 1) q215 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
                                                   (pile _ _ hz w)) q226
                                                 have q228 := Oom.fuse_cancel _ _ _ _ _ _ q210 q6 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                 have q229 := Oom.fuse_both _ _ _ _ _ _ q228 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                 have q230 := Oom.fuse_pos _ _ _ _ _ _ q229 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q227)
                                                 have q231 := Oom.fuse_pos _ _ _ _ _ _ q21 rfl rfl rfl true _ q230 (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 2 rfl 1 (@Eq.refl Bool true)))
                                                 have q232 := Oom.fuse_neg _ _ _ _ _ _ q16 rfl rfl rfl false false q231
                                                 have q233 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2)
                                                 have q234 := Oom.fuse_right _ _ _ _ _ _ q233 q11 (Int.ofNat 2002) (Int.negSucc 1000) rfl
                                                 have q235 := Oom.fuse_cancel _ _ _ _ _ _ q234 q5 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q236 := Oom.fuse_both _ _ _ _ _ _ q235 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                 have q237 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1001) (Int.ofNat 1001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                 have q238 := Oom.fuse_cancel _ _ _ _ _ _ q237 q11 (Int.negSucc 1000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q239 := @Eq.refl ℤ (Int.negSucc 1001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                 have q240 := Oom.fuse_both _ _ _ _ _ _ q238 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                   (Int.negSucc 0) q239
                                                 have q241 := Oom.fuse_pos _ _ _ _ _ _ q240 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q188
                                                 have q242 := Oom.fuse_neg _ _ _ _ _ _ q236 rfl rfl rfl false false q241
                                                 have q243 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 38) (Int.ofNat 37999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                 have q244 := Oom.fuse_cancel _ _ _ _ _ _ q243 q11 (Int.negSucc 37) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q245 := @Eq.refl ℤ (Int.negSucc 37999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998)
                                                 have q246 := Oom.fuse_both _ _ _ _ _ _ q244 Oom.dotU (Int.ofNat 1) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                   (Int.negSucc 0) q245
                                                 have q247 := Oom.fuse_pos _ _ _ _ _ _ q246 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q188
                                                 have q251 := Oom.fuse_right _ _ _ _ _ _ q10 q11 (Int.negSucc 2039) (Int.ofNat 2040) rfl
                                                 have q252 := Oom.fuse_left _ _ _ _ _ _ q251 (Oom.L (cap c)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q253 := Oom.fuse_cancel _ _ _ _ _ _ q252 q5 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q254 := Oom.fuse_both _ _ _ _ _ _ q253 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 let q256 := Oom.L (c.p ^ shield 2040)
                                                 have q257 := Oom.eq_le _ (cap c) (@Eq.refl ℕ (c.p ^ shield 2040))
                                                 have q259 := fun (q255 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (cap c)) (Oom.dot (Int.negSucc 0) q256 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ q257
                                                   (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q256 _ _ _ rfl) q255)
                                                 have q260 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.p ^ shield 2040)) _ (shield_eq 2040) (@Eq.refl Bool true)
                                                 have q261 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2040)
                                                 have q262 := Oom.fuse_right _ _ _ _ _ _ q261 q11 (Int.negSucc 2039) (Int.ofNat 1) rfl
                                                 have q263 := Oom.fuse_left _ _ _ _ _ _ q262 q39 (Int.negSucc 2039) (Int.negSucc 0) rfl
                                                 have q264 := Oom.fuse_cancel _ _ _ _ _ _ q263 q256 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q265 := Oom.fuse_both _ _ _ _ _ _ q264 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                 have q268 := fun (q266 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q39 (Oom.dot (Int.negSucc 0) q45 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                                                   (Oom.eq_bwd _ _ (Scale.p_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q45 q39 _ _ rfl) q266)
                                                 have q269 := Oom.fuse_right _ _ _ _ _ _ q10 q11 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q270 := Oom.fuse_left _ _ _ _ _ _ q269 q45 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q271 := Oom.fuse_cancel _ _ _ _ _ _ q270 q39 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q272 := Oom.fuse_both _ _ _ _ _ _ q271 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q273 := Oom.fuse_cancel _ _ _ _ _ _ q17 q11 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                 have q274 := Oom.fuse_cancel _ _ _ _ _ _ q273 q45 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q275 := Oom.fuse_both _ _ _ _ _ _ q274 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                 have q276 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q45 (Oom.dot (Int.negSucc 0) q11 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dp)))
                                                 have q277 := Oom.fuse_pos _ _ _ _ _ _ q275 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q276
                                                 have q278 := Oom.fuse_neg _ _ _ _ _ _ q272 rfl rfl rfl false false q277
                                                 have q279 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q268 q278)
                                                 have q280 := Oom.fuse_cancel _ _ _ _ _ _ q273 q39 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q281 := Oom.fuse_both _ _ _ _ _ _ q280 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                 have q282 := Oom.fuse_pos _ _ _ _ _ _ q281 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q279
                                                 have q283 := Oom.fuse_neg _ _ _ _ _ _ q265 rfl rfl rfl false false q282
                                                 have q284 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q256 (Oom.dot (Int.negSucc 2039) q39 Oom.dotZ)))) _ q260 q283
                                                 have q285 := Oom.fuse_cancel _ _ _ _ _ _ q17 q11 (Int.ofNat 2040) (Int.negSucc 2039) rfl
                                                 have q286 := Oom.fuse_cancel _ _ _ _ _ _ q285 q256 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q287 := Oom.fuse_both _ _ _ _ _ _ q286 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                 have q288 := Oom.fuse_pos _ _ _ _ _ _ q287 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q284)
                                                 have q289 := Oom.fuse_left _ _ _ _ _ _ q251 q256 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q290 := Oom.fuse_cancel _ _ _ _ _ _ q289 (Oom.L (cap c)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q291 := Oom.fuse_both _ _ _ _ _ _ q290 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q292 := Oom.fuse_neg _ _ _ _ _ _ q291 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q288
                                                 have q293 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q259 q292)
                                                 have q294 := Oom.fuse_cancel _ _ _ _ _ _ q285 (Oom.L (cap c)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q295 := Oom.fuse_both _ _ _ _ _ _ q294 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                 have q296 := Oom.fuse_pos _ _ _ _ _ _ q295 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q293
                                                 have q297 := Oom.fuse_neg _ _ _ _ _ _ q254 rfl rfl rfl false false q296
                                                 have q299 := Oom.fuse_both _ _ _ _ _ _ q17 q11 (Int.ofNat 2002) (Int.negSucc 2039) (Int.negSucc 37) rfl
                                                 have q300 := Oom.fuse_cancel _ _ _ _ _ _ q299 q5 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q301 := Oom.fuse_both _ _ _ _ _ _ q300 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                                                 have q303 := fun (q1 : Nat.le (cap c) q3) => have q250 := (fun (q248 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q5 (Oom.dot (Int.negSucc 0) (Oom.L
                                                   (cap c)) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ q1 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q5 _ _ rfl) q248) :); have q298 := (Oom.FM.Forward.toHolds _ _
                                                   (Oom.FM.Forward.lift1 _ _ q250 q297) :); have q302 := (Oom.fuse_pos _ _ _ _ _ _ q301 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q247 q298 :);
                                                   (Oom.FM.Forward.lift2 _ _ _ q9 q232 q242 q302 :)
                                                 exact Nat.lt_of_not_ge q303)

lemma load_next (z) (hz : x.auction.accepts z) (w) :
    (x.swap z).raw.web.load w ≤ t.next.loadCap :=
  ((x.swap z).outcome.load w).trans (x.pile z hz w)

/-- Thus potential maintained on winning branches. -/
lemma safe_next (z) (hz : x.wins z) :
    (x.swap z).raw.web.potential P.after ≤ P.next := by
  have h := P.bound x.row.web (x.swap z).fee (x.swap z).raw.web x.good x.mixed x.safe
  rw [← x.net_eq] at h
  refine h (x.fair z hz.1) ?_ (x.swap z).outcome
  change (∑ b, ((z b).lo.val + (z b).hi.val)) ≤ _
  rw [sum_add_distrib, two_mul]
  exact Nat.add_le_add hz.2.1 hz.2.2

end Point

/-- Window to keep term for expansion (else `Stock.Valid.far`). -/
def Protocol.window (P : t.Protocol) (a : Header f) : Prop :=
  a.exponent.val.natAbs ≤ aim c + P.limit

namespace Point

variable {t : Turn f} {P : t.Protocol} {s : Stock f} (x : Point P s)

/-- New exponent. -/
def shift (z : t.Tickets) (j : t.Digits) : ℤ :=
  x.a.exponent.val + (Auction.change z + ↑(∑ w, (j w).val))

/-- Old socket data reordered. -/
def ext (e : c.Exterior) := x.a.lines.ext (air e) ∘ sendPos (t.mix x.i).get

/-- Intended new term. -/
def term (e : c.Exterior) (z : t.Tickets) (j : t.Digits) : ℚ :=
  2 ^ x.shift z j *
    (((x.swap z).raw.digit j).eval ((x.swap z).nextExt (x.ext e)) : ℚ)

/-- Intended expansion within window (implemented in `Branch`). -/
lemma near (e : c.Exterior) (hw : P.window x.a) :
    Near (aim c) (s.value x.a x.b e) (∑ z, ∑ j, if x.wins z then x.term e z j else 0) := by
  have risk_le : risk P.N x.auction.row.web.W ≤ risk P.N P.limit := by
    unfold risk; gcongr <;> exact x.W
  have h := (x.auction.cut x.backed (x.ext e) P.budget (goal c P.limit) x.digits
    (le_trans (Nat.add_le_add le_rfl risk_le) P.low)
    (le_trans (Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ risk_le)) P.high)).shift
    x.a.exponent.val (show aim c + _ ≤ _ from Nat.add_le_add (Nat.le_refl (aim c))
      (show _ ≤ aim c + P.limit from hw))
  have eq : x.auction.row.eval (x.ext e) = (s.row x.a x.b).eval (x.a.lines.ext (air e)) :=
    (s.row x.a x.b).eval_pack (t.mix x.i).get (x.a.lines.ext (air e))
  rw [eq, mul_sum] at h
  refine Eq.mp (congrArg (Near _ _) (sum_congr (congrArg _ (Subsingleton.elim _ _)) ?_)) h
  intro z _
  unfold wins
  split
  next hz =>
    rw [mul_sum]
    refine sum_congr (congrArg _ (Subsingleton.elim _ _)) fun j _ => ?_
    symm
    rw [term, shift, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), mul_assoc]
    rfl
  next hz => simp

end OAI.NumberTheory.HeckeWeil.Flats.Press.Turn.Point
