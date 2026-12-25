-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Buses
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Score

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

open scoped Circuit

/-- Row format: high bits, growth factor `progress`, bases, directions, socket names. -/
structure Format (c : Scale) where
  n : ℕ
  high : n ≤ hi c
  progress : ℕ
  started : progress ≥ 1
  early : progress ≤ c.p
  B : Type
  [fin : Fintype B]
  [bus : Bus B]
  [pins : Finite (Pin B)]
  bases : Nat.card B ≤ progress * c.graphSize
  bus_size : width B ≤ progress * c.h ^ 2
  D : Alphabet
  dirs : Nat.card D.ty ≤ c.M
  J : Alphabet
  slots : Nat.card J.ty ≤ progress

attribute [instance] Format.fin Format.bus Format.pins

namespace Format

variable {c : Scale} (f : Format c)

/-- Per-position load bound. -/
def loadCap := f.progress * c.p ^ ⌜2001⌝

/-- Bits for encoding a gate. -/
def codeBits := f.progress * c.p ^ 20

/-- Lane. -/
abbrev X := Lane f.n (lo c)

/-- Public wiring in this format. -/
abbrev Graph := Frame f.D f.B f.X

/-- Exterior line routing in this format. -/
abbrev Lines := Press.Lines c.Outer f.B f.J f.n (lo c)

/-- Row in this format. -/
abbrev Row := Press.Row f.D f.B f.X f.J

end Format

variable {c : Scale}

/-- Layer's geometry instruction. `τ` is a large structural constant. -/
structure Turn (f : Format c) where
  τ : ℕ
  ample : τ ≥ ⌜1000000⌝
  small : τ ≤ c.M
  room : τ ^ ⌜100⌝ * f.progress ≤ c.p
  g : Shape
  sites : Nat.card g.S.ty ≤ τ
  edges : Nat.card g.A.ty ≤ τ
  copies : Nat.card g.R.ty ≤ τ
  hosts : Nat.card g.L.ty ≤ τ
  seats : Nat.card g.C.ty ≤ τ
  labels : Nat.card g.T.ty ≤ τ
  /-- New directions. -/
  D : Alphabet
  dirs : Nat.card D.ty ≤ c.M
  k : ℕ
  pack : 2 ^ k ≤ τ
  /-- Remaining high bits after splitting off `k` pack bits. -/
  h : ℕ
  eqn : f.n = h + k
  stencil : Stencil g k f.D D
  paths : Nat.card stencil.H.ty ≤ τ
  length (i) : (stencil.path i).length ≤ τ


namespace Turn

variable {f : Format c} (t : Turn f)

lemma high : t.h ≤ f.n := by have := t.eqn; omega

lemma k_le : t.k ≤ t.τ := Nat.lt_two_pow_self.le.trans t.pack

/-- New lane. -/
abbrev Y := Lane t.h (lo c)

/-- Packed old lane. -/
abbrev Z := t.Y × Vec t.k

/-- Old row in packed coordinates. -/
abbrev Packed := Row f.D f.B t.Z f.J

/-- Box bases. -/
abbrev Boxes := BoxBase t.g f.B

/-- Cell bases. -/
abbrev Cells := CellBase t.g f.B

/-- Individual box. -/
abbrev Box := t.Boxes × t.Y

/-- Individual cell. -/
abbrev Cell := t.Cells × t.Y

/-- New socket names. -/
abbrev Slots := More t.g t.k f.J

/-- Pattern type for the move. -/
abbrev Pat := Pattern t.g t.k f.D t.D f.B t.Y

/-- Short-deck mixer index. -/
abbrev Index := Fin (Mix.rounds f.n t.k (lo c))

/-- Mixer by deck index. -/
def mix (i : t.Index) := Mix.deck t.eqn (lo c) i

set_option maxHeartbeats 4000000 in
/-- One step in growth accounting. -/
def next : Format c where
  n := t.h
  high := by (set_option backward.isDefEq.respectTransparency false in
              have q2 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
              have q3 := Oom.fuse_right _ _ _ _ _ _ q2 (Oom.L 20) (Int.ofNat 1) (Int.negSucc 0) rfl
              let q4 := Oom.L c.M
              have q5 := Oom.fuse_right _ _ _ _ _ _ q3 q4 (Int.ofNat 1) (Int.negSucc 0) rfl
              let q6 := Oom.V c.dS
              have q7 := Oom.fuse_right _ _ _ _ _ _ q5 q6 (Int.ofNat 1) (Int.negSucc 0) rfl
              have q8 := Oom.fuse_left _ _ _ _ _ _ q7 (Oom.L f.n) (Int.ofNat 1) (Int.ofNat 1) rfl
              have q9 := Oom.fuse_cancel _ _ _ _ _ _ q8 (Oom.L t.h) (Int.negSucc 0) (Int.negSucc 0) rfl
              have q10 := Oom.fuse_both _ _ _ _ _ _ q9 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
              have q11 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
              have q12 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L 20) (Int.negSucc 0) (Int.ofNat 1) rfl
              have q13 := Oom.fuse_cancel _ _ _ _ _ _ q12 q4 (Int.negSucc 0) (Int.ofNat 1) rfl
              have q14 := Oom.fuse_cancel _ _ _ _ _ _ q13 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
              have q15 := Oom.fuse_cancel _ _ _ _ _ _ q14 (Oom.L f.n) (Int.ofNat 1) (Int.negSucc 0) rfl
              have q16 := Oom.fuse_both _ _ _ _ _ _ q15 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
              have q17 := Oom.Laws.L_leRow _ _ (Oom.eq_le (hi c) _ (@Eq.refl ℕ (20 * c.dp)))
              let q19 := Oom.L (20 * c.dp)
              let q20 := Oom.L c.dp
              let q22 := Oom.dot (Int.negSucc 0) q19 Oom.dotZ
              have q23 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (20 * c.dp))
              have q25 := fun (q18 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q19 (Oom.dot (Int.ofNat 1) q20 (Oom.dot (Int.ofNat 1) (Oom.L 20) Oom.dotZ))))) (q21 : Oom.Miss false (Oom.dot
                (Int.negSucc 0) Oom.dotU q22)) => And.left q23 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q19 _ _ _ (@Oom.Order.step _ _ _ q20 _ _ rfl) rfl) q18) q21
              have q26 := Oom.fuse_cancel _ _ _ _ _ _ q2 (Oom.L 20) (Int.ofNat 1) (Int.ofNat 1) rfl
              have q27 := Oom.fuse_right _ _ _ _ _ _ q26 q4 (Int.ofNat 1) (Int.negSucc 0) rfl
              have q28 := Oom.fuse_right _ _ _ _ _ _ q27 q6 (Int.ofNat 1) (Int.negSucc 0) rfl
              have q29 := Oom.fuse_left _ _ _ _ _ _ q28 q20 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
              have q30 := Oom.fuse_cancel _ _ _ _ _ _ q29 q19 (Int.negSucc 0) (Int.negSucc 0) rfl
              have q31 := Oom.fuse_both _ _ _ _ _ _ q30 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
              have q32 := Oom.fuse_cancel _ _ _ _ _ _ q11 q4 (Int.negSucc 0) (Int.ofNat 1) rfl
              have q33 := Oom.fuse_cancel _ _ _ _ _ _ q32 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
              have q34 := Oom.fuse_cancel _ _ _ _ _ _ q33 q20 (Int.ofNat 1) (Int.negSucc 0) rfl
              have q35 := Oom.fuse_both _ _ _ _ _ _ q34 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
              have q36 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.dp_eq c))
              have q37 := Oom.fuse_right _ _ _ _ _ _ q2 q4 (Int.ofNat 1) (Int.negSucc 0) rfl
              have q38 := Oom.fuse_right _ _ _ _ _ _ q37 q6 (Int.ofNat 1) (Int.negSucc 0) rfl
              let q39 := Oom.L (c.M * c.S)
              have q40 := Oom.fuse_left _ _ _ _ _ _ q38 q39 (Int.ofNat 1) (Int.ofNat 1) rfl
              have q41 := Oom.fuse_cancel _ _ _ _ _ _ q40 q20 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
              have q42 := Oom.fuse_both _ _ _ _ _ _ q41 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
              let q44 := Oom.L c.S
              let q46 := Oom.dot (Int.negSucc 0) q39 Oom.dotZ
              have q47 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (c.M * c.S))
              have q49 := fun (q43 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q39 (Oom.dot (Int.ofNat 1) q44 (Oom.dot (Int.ofNat 1) q4 Oom.dotZ))))) (q45 : Oom.Miss false (Oom.dot
                (Int.negSucc 0) Oom.dotU q46)) => And.left q47 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q39 _ _ _ (@Oom.Order.step _ _ q4 q44 _ _ rfl) rfl) q43) q45
              have q50 := Oom.fuse_cancel _ _ _ _ _ _ q2 q4 (Int.ofNat 1) (Int.ofNat 1) rfl
              have q51 := Oom.fuse_right _ _ _ _ _ _ q50 q6 (Int.ofNat 1) (Int.negSucc 0) rfl
              have q52 := Oom.fuse_left _ _ _ _ _ _ q51 q44 (Int.ofNat 1) (Int.ofNat 1) rfl
              have q53 := Oom.fuse_cancel _ _ _ _ _ _ q52 q39 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
              have q54 := Oom.fuse_both _ _ _ _ _ _ q53 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
              have q55 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.S_eq c))
              have q56 := Oom.fuse_right _ _ _ _ _ _ q2 q6 (Int.ofNat 1) (Int.negSucc 0) rfl
              let q57 := Oom.L (2 ^ c.dS)
              have q58 := Oom.fuse_left _ _ _ _ _ _ q56 q57 (Int.ofNat 1) (Int.ofNat 1) rfl
              have q59 := Oom.fuse_cancel _ _ _ _ _ _ q58 q44 (Int.negSucc 0) (Int.negSucc 0) rfl
              have q60 := Oom.fuse_both _ _ _ _ _ _ q59 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
              have q61 := Oom.fuse_cancel _ _ _ _ _ _ q11 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
              have q62 := Oom.fuse_cancel _ _ _ _ _ _ q61 q57 (Int.ofNat 1) (Int.negSucc 0) rfl
              have q63 := Oom.fuse_both _ _ _ _ _ _ q62 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
              have q64 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q57 (Oom.dot (Int.ofNat 1) q6 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dS)))
              have q65 := Oom.fuse_pos _ _ _ _ _ _ q63 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q64
              have q66 := Oom.fuse_neg _ _ _ _ _ _ q60 rfl rfl rfl false false q65
              have q67 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q44 (Oom.dot (Int.ofNat 1) q57 Oom.dotZ)))) _ q55 q66
              have q68 := Oom.fuse_cancel _ _ _ _ _ _ q61 q44 (Int.ofNat 1) (Int.negSucc 0) rfl
              have q69 := Oom.fuse_both _ _ _ _ _ _ q68 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
              have q70 := Oom.fuse_pos _ _ _ _ _ _ q69 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q67)
              have q71 := Oom.fuse_neg _ _ _ _ _ _ q54 rfl rfl rfl false false q70
              let q72 := Oom.V c.M
              have q73 := Oom.fuse_right _ _ _ _ _ _ q11 q72 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
              have q74 := Oom.fuse_left _ _ _ _ _ _ q73 q4 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
              have q75 := Oom.fuse_cancel _ _ _ _ _ _ q74 q6 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
              have q76 := Oom.fuse_both _ _ _ _ _ _ q75 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
              have q77 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 20)
              have q78 := Oom.fuse_left _ _ _ _ _ _ q77 q72 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 49999999999999999999999999999999999999999999999999999) rfl
              have q79 := Oom.fuse_cancel _ _ _ _ _ _ q78 q4 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
              have q80 := Oom.fuse_both _ _ _ _ _ _ q79 Oom.dotU (Int.negSucc 0) (Int.negSucc 58) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 59))
              have q83 := fun (q81 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q72 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.M_lower c)
                (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q72 _ _ rfl) q81)
              have q84 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
              have q85 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q84)
              have q86 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
              have q87 := Oom.fuse_both _ _ _ _ _ _ q86 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
              have q88 := Oom.fuse_pos _ _ _ _ _ _ q87 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q85
              have q89 := Oom.fuse_left _ _ _ _ _ _ q2 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
              have q90 := Oom.fuse_cancel _ _ _ _ _ _ q89 q72 (Int.ofNat 1) (Int.ofNat 1) rfl
              have q91 := Oom.fuse_both _ _ _ _ _ _ q90 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
              have q92 := Oom.fuse_neg _ _ _ _ _ _ q91 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q88
              have q93 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q83 q92)
              have q94 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 50000000000000000000000000000000000000000000000000000) (Int.ofNat 50000000000000000000000000000000000000000000000000000000000000000000003)
              have q95 := Oom.fuse_cancel _ _ _ _ _ _ q94 q72 (Int.negSucc 49999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
              have q96 := @Eq.refl ℤ (Int.negSucc 50000000000000000000000000000000000000000000000000000000000000000000002)
              have q97 := Oom.fuse_both _ _ _ _ _ _ q95 Oom.dotU (Int.negSucc 2) (Int.negSucc 999999999999999999) (Int.negSucc 0) q96
              have q98 := Oom.fuse_pos _ _ _ _ _ _ q97 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q93
              have q101 := fun (q99 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q4 (Oom.dot (Int.negSucc 0) (Oom.L (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Scale.M_lower c)
                (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q4 _ _ rfl) q99)
              have q102 := Oom.fuse_left _ _ _ _ _ _ q2 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
              have q103 := Oom.fuse_cancel _ _ _ _ _ _ q102 q4 (Int.ofNat 1) (Int.ofNat 1) rfl
              have q104 := Oom.fuse_both _ _ _ _ _ _ q103 Oom.dotU (Int.ofNat 0) (Int.negSucc 58) (Int.ofNat 59) (@Eq.refl ℤ (Int.ofNat 59))
              have q105 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
              have q106 := Oom.fuse_both _ _ _ _ _ _ q105 Oom.dotU (Int.ofNat 59) (Int.negSucc 58) (Int.ofNat 0) rfl
              have q107 := Oom.Laws.L_num_lo _ _ (shield_eq 1000000000000000000) 59 rfl
              have q108 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 58) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 1000000000000000000)) Oom.dotZ)) q107
              have q109 := Oom.fuse_pos _ _ _ _ _ _ q106 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q108
              have q110 := Oom.fuse_neg _ _ _ _ _ _ q104 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q109
              have q111 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q101 q110)
              have q112 := Oom.fuse_pos _ _ _ _ _ _ q80 rfl rfl rfl true _ q98 q111
              let q114 := Oom.V (shield 1000000000000000000 * c.R)
              have q116 := fun (q113 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q6 (Oom.dot (Int.negSucc 0) q114 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dS_lower c) (@Oom.Order.restore _ _ _ _
                (@Oom.Order.step _ _ q114 q6 _ _ rfl) q113)
              have q117 := Oom.fuse_right _ _ _ _ _ _ q2 q72 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) rfl
              have q118 := Oom.fuse_left _ _ _ _ _ _ q117 q114 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
              have q119 := Oom.fuse_cancel _ _ _ _ _ _ q118 q6 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
              have q120 := Oom.fuse_both _ _ _ _ _ _ q119 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
              have q121 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
              have q122 := Oom.fuse_right _ _ _ _ _ _ q121 q72 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
              have q123 := Oom.fuse_left _ _ _ _ _ _ q122 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
              have q124 := Oom.fuse_cancel _ _ _ _ _ _ q123 q114 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
              have q125 := Oom.fuse_both _ _ _ _ _ _ q124 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
              let q127 := Oom.V (shield 1000000000000000000 * c.R0)
              have q129 := fun (q126 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) q127 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R_lower c) (@Oom.Order.restore _ _ _ _
                (@Oom.Order.step _ _ q127 _ _ _ rfl) q126)
              have q130 := Oom.fuse_right _ _ _ _ _ _ q2 q72 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
              have q131 := Oom.fuse_left _ _ _ _ _ _ q130 q127 (Int.negSucc 0) (Int.negSucc 0) rfl
              have q132 := Oom.fuse_cancel _ _ _ _ _ _ q131 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
              have q133 := Oom.fuse_both _ _ _ _ _ _ q132 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
              have q134 := Oom.fuse_right _ _ _ _ _ _ q121 q72 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
              have q135 := Oom.fuse_left _ _ _ _ _ _ q134 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
              have q136 := Oom.fuse_cancel _ _ _ _ _ _ q135 q127 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
              have q137 := Oom.fuse_both _ _ _ _ _ _ q136 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
              let q139 := Oom.V (shield 1000000000000000000 * c.M)
              have q141 := fun (q138 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) q139 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R0_lower c) (@Oom.Order.restore _ _ _ _
                (@Oom.Order.step _ _ q139 _ _ _ rfl) q138)
              have q142 := Oom.fuse_right _ _ _ _ _ _ q2 q72 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
              have q143 := Oom.fuse_left _ _ _ _ _ _ q142 q139 (Int.negSucc 0) (Int.negSucc 0) rfl
              have q144 := Oom.fuse_cancel _ _ _ _ _ _ q143 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
              have q145 := Oom.fuse_both _ _ _ _ _ _ q144 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
              have q146 := Oom.fuse_cancel _ _ _ _ _ _ q11 q72 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
              have q147 := Oom.fuse_cancel _ _ _ _ _ _ q146 q139 (Int.negSucc 0) (Int.ofNat 1) rfl
              have q148 := Oom.fuse_both _ _ _ _ _ _ q147 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
              have q149 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q139 (Oom.dot (Int.negSucc 999999999999999999) q72 Oom.dotZ))) (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
                (shield_eq 1000000000000000000))
              have q150 := Oom.fuse_pos _ _ _ _ _ _ q148 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q149
              have q151 := Oom.fuse_neg _ _ _ _ _ _ q145 rfl rfl rfl false false q150
              have q152 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q141 q151)
              have q153 := Oom.fuse_cancel _ _ _ _ _ _ q146 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
              have q154 := Oom.fuse_both _ _ _ _ _ _ q153 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
              have q155 := Oom.fuse_pos _ _ _ _ _ _ q154 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q152
              have q156 := Oom.fuse_neg _ _ _ _ _ _ q137 rfl rfl rfl false false q155
              have q157 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q127 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R0) Oom.dotZ)))) _
                (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q156
              have q158 := Oom.fuse_cancel _ _ _ _ _ _ q11 q72 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
              have q159 := Oom.fuse_cancel _ _ _ _ _ _ q158 q127 (Int.negSucc 0) (Int.ofNat 1) rfl
              have q160 := Oom.fuse_both _ _ _ _ _ _ q159 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
              have q161 := Oom.fuse_pos _ _ _ _ _ _ q160 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q157)
              have q162 := Oom.fuse_neg _ _ _ _ _ _ q133 rfl rfl rfl false false q161
              have q163 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q129 q162)
              have q164 := Oom.fuse_cancel _ _ _ _ _ _ q158 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
              have q165 := Oom.fuse_both _ _ _ _ _ _ q164 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
              have q166 := Oom.fuse_pos _ _ _ _ _ _ q165 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q163
              have q167 := Oom.fuse_neg _ _ _ _ _ _ q125 rfl rfl rfl false false q166
              have q168 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q114 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R) Oom.dotZ)))) _
                (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q167
              have q169 := Oom.fuse_cancel _ _ _ _ _ _ q11 q72 (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
              have q170 := Oom.fuse_cancel _ _ _ _ _ _ q169 q114 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
              have q171 := Oom.fuse_both _ _ _ _ _ _ q170 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
              have q172 := Oom.fuse_pos _ _ _ _ _ _ q171 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q168)
              have q173 := Oom.fuse_neg _ _ _ _ _ _ q120 rfl rfl rfl false false q172
              have q174 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q116 q173)
              have q175 := Oom.fuse_pos _ _ _ _ _ _ q76 rfl rfl rfl true _ q112 q174
              have q176 := Oom.fuse_cancel _ _ _ _ _ _ q38 q39 (Int.negSucc 0) (Int.negSucc 0) rfl
              have q177 := Oom.fuse_both _ _ _ _ _ _ q176 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
              have q178 := Oom.fuse_neg _ _ _ _ _ _ q177 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q175
              have q179 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q49 q71 q178)
              have q180 := Oom.fuse_cancel _ _ _ _ _ _ q33 q39 (Int.ofNat 1) (Int.negSucc 0) rfl
              have q181 := Oom.fuse_both _ _ _ _ _ _ q180 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
              have q182 := Oom.fuse_pos _ _ _ _ _ _ q181 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q179
              have q183 := Oom.fuse_neg _ _ _ _ _ _ q42 rfl rfl rfl false false q182
              have q184 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q20 (Oom.dot (Int.ofNat 1) q39 Oom.dotZ)))) _ q36 q183
              have q185 := Oom.fuse_pos _ _ _ _ _ _ q35 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q184)
              have q186 := Oom.fuse_neg _ _ _ _ _ _ q31 rfl rfl rfl false false q185
              have q187 := Oom.fuse_left _ _ _ _ _ _ q11 (Oom.L 20) (Int.negSucc 0) (Int.negSucc 0) rfl
              have q188 := Oom.fuse_right _ _ _ _ _ _ q187 q72 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
              have q189 := Oom.fuse_left _ _ _ _ _ _ q188 q4 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
              have q190 := Oom.fuse_cancel _ _ _ _ _ _ q189 q6 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
              have q191 := Oom.fuse_both _ _ _ _ _ _ q190 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
              have q192 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
              have q193 := Oom.fuse_left _ _ _ _ _ _ q192 (Oom.L 20) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
              have q194 := Oom.fuse_cancel _ _ _ _ _ _ q193 q72 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
              have q195 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000059)
              have q196 := Oom.fuse_both _ _ _ _ _ _ q194 Oom.dotU (Int.negSucc 59) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000059) q195
              have q197 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000064)
              have q198 := Oom.fuse_cancel _ _ _ _ _ _ q197 (Oom.L 20) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
              have q199 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000063)
              have q200 := Oom.fuse_both _ _ _ _ _ _ q198 Oom.dotU (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000059) (Int.negSucc 3) (Int.negSucc 0) q199
              have q201 := Oom.Laws.L_num_lo _ _ (@Eq.refl ℕ 20) 4 (@Eq.refl Bool true)
              have q202 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 3) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 20) Oom.dotZ)) q201
              have q203 := Oom.fuse_pos _ _ _ _ _ _ q200 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q202
              have q204 := Oom.fuse_pos _ _ _ _ _ _ q196 rfl rfl rfl true _ q203 q93
              have q205 := Oom.fuse_left _ _ _ _ _ _ q187 q72 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
              have q206 := Oom.fuse_cancel _ _ _ _ _ _ q205 q4 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
              have q207 := Oom.fuse_both _ _ _ _ _ _ q206 Oom.dotU (Int.negSucc 0) (Int.negSucc 58) (Int.negSucc 59) (@Eq.refl ℤ (Int.negSucc 59))
              have q208 := Oom.fuse_pos _ _ _ _ _ _ q207 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q204 q111
              have q209 := Oom.fuse_pos _ _ _ _ _ _ q191 rfl rfl rfl true _ q208 q174
              have q210 := Oom.fuse_cancel _ _ _ _ _ _ q7 q19 (Int.negSucc 0) (Int.negSucc 0) rfl
              have q211 := Oom.fuse_both _ _ _ _ _ _ q210 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
              have q212 := Oom.fuse_neg _ _ _ _ _ _ q211 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q209
              have q213 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q25 q186 q212)
              have q214 := Oom.fuse_cancel _ _ _ _ _ _ q14 q19 (Int.ofNat 1) (Int.negSucc 0) rfl
              have q215 := Oom.fuse_both _ _ _ _ _ _ q214 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
              have q216 := Oom.fuse_pos _ _ _ _ _ _ q215 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q213
              have q217 := Oom.fuse_left _ _ _ _ _ _ q7 q19 (Int.ofNat 1) (Int.ofNat 1) rfl
              let q218 := Oom.L (hi c)
              have q219 := Oom.fuse_cancel _ _ _ _ _ _ q217 q218 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
              have q220 := Oom.fuse_both _ _ _ _ _ _ q219 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
              have q221 := Oom.fuse_neg _ _ _ _ _ _ q220 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q216
              have q222 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q218 (Oom.dot (Int.ofNat 1) q19 Oom.dotZ)))) _ q17 q221
              have q223 := Oom.fuse_cancel _ _ _ _ _ _ q14 q218 (Int.ofNat 1) (Int.negSucc 0) rfl
              have q224 := Oom.fuse_both _ _ _ _ _ _ q223 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
              have q225 := Oom.fuse_pos _ _ _ _ _ _ q224 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q222)
              have q226 := Oom.fuse_left _ _ _ _ _ _ q7 q218 (Int.ofNat 1) (Int.ofNat 1) rfl
              have q227 := Oom.fuse_cancel _ _ _ _ _ _ q226 (Oom.L f.n) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
              have q228 := Oom.fuse_both _ _ _ _ _ _ q227 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
              have q229 := Oom.fuse_neg _ _ _ _ _ _ q228 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q225
              have q230 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L f.n) (Oom.dot (Int.ofNat 1) q218 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (@Format.high c f)) q229
              have q231 := Oom.fuse_pos _ _ _ _ _ _ q16 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q230)
              have q232 := Oom.fuse_neg _ _ _ _ _ _ q10 rfl rfl rfl false false q231
              have q233 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L 20) (Int.ofNat 1) (Int.negSucc 0) rfl
              have q234 := Oom.fuse_cancel _ _ _ _ _ _ q233 q4 (Int.ofNat 1) (Int.negSucc 0) rfl
              have q235 := Oom.fuse_cancel _ _ _ _ _ _ q234 q6 (Int.ofNat 1) (Int.negSucc 0) rfl
              have q236 := Oom.fuse_cancel _ _ _ _ _ _ q235 (Oom.L t.h) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
              have q237 := Oom.fuse_both _ _ _ _ _ _ q236 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
              have q241 := Oom.fuse_right _ _ _ _ _ _ q2 (Oom.L 20) (Int.negSucc 0) (Int.ofNat 1) rfl
              have q242 := Oom.fuse_right _ _ _ _ _ _ q241 q4 (Int.negSucc 0) (Int.ofNat 1) rfl
              have q243 := Oom.fuse_right _ _ _ _ _ _ q242 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
              have q244 := Oom.fuse_left _ _ _ _ _ _ q243 q218 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
              have q245 := Oom.fuse_cancel _ _ _ _ _ _ q244 (Oom.L t.h) (Int.ofNat 1) (Int.ofNat 1) rfl
              have q246 := Oom.fuse_both _ _ _ _ _ _ q245 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
              have q249 := fun (q247 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q218 q22))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ (hi c) (@Eq.refl ℕ (20 * c.dp))) (@Oom.Order.restore _ _ _ _
                (@Oom.Order.step _ _ q19 q218 _ q22 rfl) q247)
              have q254 := fun (q250 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q19 (Oom.dot (Int.negSucc 0) q20 (Oom.dot (Int.negSucc 0) (Oom.L 20) Oom.dotZ))))) (q251 : Oom.Miss false (Oom.dot
                (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 20) Oom.dotZ))) (q252 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q20 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl
                (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q19 _ _ _ (@Oom.Order.step _ _ _ q20 _ _ rfl) rfl) q250) q251 q252
              have q255 := Oom.fuse_cancel _ _ _ _ _ _ q2 (Oom.L 20) (Int.negSucc 0) (Int.negSucc 0) rfl
              have q256 := Oom.fuse_right _ _ _ _ _ _ q255 q4 (Int.negSucc 0) (Int.ofNat 1) rfl
              have q257 := Oom.fuse_right _ _ _ _ _ _ q256 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
              have q258 := Oom.fuse_left _ _ _ _ _ _ q257 q20 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
              have q259 := Oom.fuse_cancel _ _ _ _ _ _ q258 q19 (Int.ofNat 1) (Int.ofNat 1) rfl
              have q260 := Oom.fuse_both _ _ _ _ _ _ q259 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
              have q261 := Oom.fuse_cancel _ _ _ _ _ _ q11 q4 (Int.ofNat 1) (Int.negSucc 0) rfl
              have q262 := Oom.fuse_cancel _ _ _ _ _ _ q261 q6 (Int.ofNat 1) (Int.negSucc 0) rfl
              have q263 := Oom.fuse_cancel _ _ _ _ _ _ q262 q20 (Int.negSucc 0) (Int.ofNat 1) rfl
              have q264 := Oom.fuse_both _ _ _ _ _ _ q263 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
              have q267 := fun (q265 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q20 q46))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.dp_eq c))) (@Oom.Order.restore _ _ _ _
                (@Oom.Order.step _ _ q39 q20 _ q46 rfl) q265)
              have q268 := Oom.fuse_right _ _ _ _ _ _ q2 q4 (Int.negSucc 0) (Int.ofNat 1) rfl
              have q269 := Oom.fuse_right _ _ _ _ _ _ q268 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
              have q270 := Oom.fuse_left _ _ _ _ _ _ q269 q39 (Int.negSucc 0) (Int.negSucc 0) rfl
              have q271 := Oom.fuse_cancel _ _ _ _ _ _ q270 q20 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
              have q272 := Oom.fuse_both _ _ _ _ _ _ q271 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
              let q274 := Oom.dot (Int.negSucc 0) q4 Oom.dotZ
              have q278 := fun (q273 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q39 (Oom.dot (Int.negSucc 0) q44 q274)))) (q275 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q274)) (q276 : Oom.Miss false
                (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q44 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q39 _ _ _
                (@Oom.Order.step _ _ q4 q44 _ q274 rfl) rfl) q273) q275 q276
              have q279 := Oom.fuse_cancel _ _ _ _ _ _ q2 q4 (Int.negSucc 0) (Int.negSucc 0) rfl
              have q280 := Oom.fuse_right _ _ _ _ _ _ q279 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
              have q281 := Oom.fuse_left _ _ _ _ _ _ q280 q44 (Int.negSucc 0) (Int.negSucc 0) rfl
              have q282 := Oom.fuse_cancel _ _ _ _ _ _ q281 q39 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
              have q283 := Oom.fuse_both _ _ _ _ _ _ q282 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
              have q286 := fun (q284 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q44 (Oom.dot (Int.negSucc 0) q57 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.S_eq c)))
                (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q57 q44 _ _ rfl) q284)
              have q287 := Oom.fuse_right _ _ _ _ _ _ q2 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
              have q288 := Oom.fuse_left _ _ _ _ _ _ q287 q57 (Int.negSucc 0) (Int.negSucc 0) rfl
              have q289 := Oom.fuse_cancel _ _ _ _ _ _ q288 q44 (Int.ofNat 1) (Int.ofNat 1) rfl
              have q290 := Oom.fuse_both _ _ _ _ _ _ q289 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
              have q291 := Oom.fuse_cancel _ _ _ _ _ _ q11 q6 (Int.ofNat 1) (Int.negSucc 0) rfl
              have q292 := Oom.fuse_cancel _ _ _ _ _ _ q291 q57 (Int.negSucc 0) (Int.ofNat 1) rfl
              have q293 := Oom.fuse_both _ _ _ _ _ _ q292 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
              have q294 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q57 (Oom.dot (Int.negSucc 0) q6 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dS)))
              have q295 := Oom.fuse_pos _ _ _ _ _ _ q293 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q294
              have q296 := Oom.fuse_neg _ _ _ _ _ _ q290 rfl rfl rfl false false q295
              have q297 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q286 q296)
              have q298 := Oom.fuse_cancel _ _ _ _ _ _ q291 q44 (Int.negSucc 0) (Int.ofNat 1) rfl
              have q299 := Oom.fuse_both _ _ _ _ _ _ q298 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
              have q300 := Oom.fuse_pos _ _ _ _ _ _ q299 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q297
              have q301 := Oom.fuse_neg _ _ _ _ _ _ q283 rfl rfl rfl false false q300
              have q302 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 60)
              have q303 := Oom.fuse_cancel _ _ _ _ _ _ q302 q4 (Int.negSucc 0) (Int.ofNat 1) rfl
              have q304 := Oom.fuse_both _ _ _ _ _ _ q303 Oom.dotU (Int.negSucc 0) (Int.negSucc 58) (Int.negSucc 0) rfl
              have q305 := Oom.fuse_pos _ _ _ _ _ _ q304 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q111
              let q306 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q39 (Oom.dot (Int.negSucc 0) q6 q274))
              have q307 := Oom.FM.Forward.constImp (Oom.Miss false q306) _ q305
              have q308 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000001)
              have q309 := Oom.fuse_cancel _ _ _ _ _ _ q308 q72 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
              have q310 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000000)
              have q311 := Oom.fuse_both _ _ _ _ _ _ q309 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q310
              have q312 := Oom.fuse_pos _ _ _ _ _ _ q311 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q93
              have q313 := Oom.fuse_cancel _ _ _ _ _ _ q73 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
              have q314 := Oom.fuse_both _ _ _ _ _ _ q313 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
              have q315 := Oom.fuse_pos _ _ _ _ _ _ q314 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q312 q174
              have q316 := Oom.fuse_right _ _ _ _ _ _ q11 q6 (Int.negSucc 0) (Int.negSucc 0) rfl
              have q317 := Oom.fuse_cancel _ _ _ _ _ _ q316 q44 (Int.negSucc 0) (Int.ofNat 1) rfl
              have q318 := Oom.fuse_both _ _ _ _ _ _ q317 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
              have q319 := Oom.fuse_pos _ _ _ _ _ _ q318 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q315 q297
              have q320 := Oom.FM.Forward.constImp (Oom.Miss false q306) _ q319
              have q321 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q278 q301 q307 q320)
              have q322 := Oom.fuse_cancel _ _ _ _ _ _ q262 q39 (Int.negSucc 0) (Int.ofNat 1) rfl
              have q323 := Oom.fuse_both _ _ _ _ _ _ q322 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
              have q324 := Oom.fuse_pos _ _ _ _ _ _ q323 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q321
              have q325 := Oom.fuse_neg _ _ _ _ _ _ q272 rfl rfl rfl false false q324
              have q326 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q267 q325)
              have q327 := Oom.fuse_pos _ _ _ _ _ _ q264 rfl rfl rfl true _ Oom.miss_zero q326
              have q328 := Oom.fuse_neg _ _ _ _ _ _ q260 rfl rfl rfl false false q327
              have q329 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 5)
              have q330 := Oom.fuse_cancel _ _ _ _ _ _ q329 (Oom.L 20) (Int.negSucc 0) (Int.ofNat 1) rfl
              have q331 := Oom.fuse_both _ _ _ _ _ _ q330 Oom.dotU (Int.negSucc 0) (Int.negSucc 3) (Int.negSucc 0) rfl
              have q332 := Oom.fuse_pos _ _ _ _ _ _ q331 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q202
              let q333 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q19 (Oom.dot (Int.negSucc 0) q6 (Oom.dot (Int.negSucc 0) q4 (Oom.dot (Int.negSucc 0) (Oom.L 20) Oom.dotZ))))
              have q334 := Oom.FM.Forward.constImp (Oom.Miss false q333) _ q332
              have q335 := Oom.fuse_right _ _ _ _ _ _ q11 q4 (Int.negSucc 0) (Int.negSucc 0) rfl
              have q336 := Oom.fuse_right _ _ _ _ _ _ q335 q6 (Int.negSucc 0) (Int.negSucc 0) rfl
              have q337 := Oom.fuse_cancel _ _ _ _ _ _ q336 q20 (Int.negSucc 0) (Int.ofNat 1) rfl
              have q338 := Oom.fuse_both _ _ _ _ _ _ q337 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
              have q339 := Oom.fuse_pos _ _ _ _ _ _ q97 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q93
              have q340 := Oom.fuse_pos _ _ _ _ _ _ q80 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q339 q111
              have q341 := Oom.fuse_pos _ _ _ _ _ _ q76 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q340 q174
              have q342 := Oom.fuse_pos _ _ _ _ _ _ q338 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q341 q326
              have q343 := Oom.FM.Forward.constImp (Oom.Miss false q333) _ q342
              have q344 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q254 q328 q334 q343)
              have q345 := Oom.fuse_cancel _ _ _ _ _ _ q235 q19 (Int.negSucc 0) (Int.ofNat 1) rfl
              have q346 := Oom.fuse_both _ _ _ _ _ _ q345 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
              have q347 := Oom.fuse_pos _ _ _ _ _ _ q346 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q344
              have q348 := Oom.fuse_left _ _ _ _ _ _ q243 q19 (Int.negSucc 0) (Int.negSucc 0) rfl
              have q349 := Oom.fuse_cancel _ _ _ _ _ _ q348 q218 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
              have q350 := Oom.fuse_both _ _ _ _ _ _ q349 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
              have q351 := Oom.fuse_neg _ _ _ _ _ _ q350 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q347
              have q352 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q249 q351)
              have q353 := Oom.fuse_cancel _ _ _ _ _ _ q235 q218 (Int.negSucc 0) (Int.ofNat 1) rfl
              have q354 := Oom.fuse_both _ _ _ _ _ _ q353 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
              have q355 := Oom.fuse_pos _ _ _ _ _ _ q354 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q352
              have q356 := Oom.fuse_neg _ _ _ _ _ _ q246 rfl rfl rfl true true q355
              have q360 := fun (q1 : Nat.lt (hi c) t.h) => have q240 := (fun (q238 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L t.h) (Oom.dot (Int.negSucc 0) q218 Oom.dotZ)))) => And.left
                (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q218 _ _ _ rfl) q238) :); have q357 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q240 q356) :);
                have q358 := (Oom.fuse_pos _ _ _ _ _ _ q237 rfl rfl rfl false _ Oom.miss_zero q357 :);
                (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L t.h) (Oom.dot (Int.ofNat 1) (Oom.L f.n) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (@high c f t)) q232 q358 :)
              exact Nat.le_of_not_gt q360)
  progress := t.τ ^ ⌜100⌝ * f.progress
  started := by (set_option backward.isDefEq.respectTransparency false in
                 let q2 := t.τ ^ shield 100
                 let q3 := q2 * f.progress
                 have q4 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                 have q5 := Oom.fuse_left _ _ _ _ _ _ q4 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                 let q6 := Oom.L q3
                 have q7 := Oom.fuse_cancel _ _ _ _ _ _ q5 q6 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q8 := Oom.fuse_both _ _ _ _ _ _ q7 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q9 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                 have q10 := Oom.fuse_cancel _ _ _ _ _ _ q9 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q11 := Oom.fuse_both _ _ _ _ _ _ q10 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q12 := Oom.fuse_pos _ _ _ _ _ _ q11 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 1 rfl 0 rfl))
                 have q13 := Oom.fuse_neg _ _ _ _ _ _ q8 rfl rfl rfl true true q12
                 let q15 := Oom.L f.progress
                 let q16 := Oom.L q2
                 let q17 := Oom.dot (Int.negSucc 0) q16 Oom.dotZ
                 have q21 := fun (q14 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q6 (Oom.dot (Int.negSucc 0) q15 q17)))) (q18 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q17)) (q19 : Oom.Miss false
                   (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q15 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q6 _ _ _ (@Oom.Order.step _ _ q16 q15 _ q17 rfl) rfl) q14) q18 q19
                 have q22 := Oom.fuse_left _ _ _ _ _ _ q4 q16 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q23 := Oom.fuse_left _ _ _ _ _ _ q22 q15 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q24 := Oom.fuse_cancel _ _ _ _ _ _ q23 q6 (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q25 := Oom.fuse_both _ _ _ _ _ _ q24 Oom.dotU (Int.ofNat 0) (Int.negSucc 1899) (Int.ofNat 1900) (@Eq.refl ℤ (Int.ofNat 1900))
                 have q26 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ q2) _ (shield_eq 100) (@Eq.refl Bool true)
                 have q27 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 100)
                 have q28 := Oom.fuse_left _ _ _ _ _ _ q27 (Oom.L t.τ) (Int.negSucc 99) (Int.negSucc 0) rfl
                 have q29 := Oom.fuse_cancel _ _ _ _ _ _ q28 q16 (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q30 := Oom.fuse_both _ _ _ _ _ _ q29 Oom.dotU (Int.ofNat 0) (Int.negSucc 1899) (Int.ofNat 19) rfl
                 have q31 := Oom.fuse_cancel _ _ _ _ _ _ q9 (Oom.L t.τ) (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q32 := Oom.fuse_both _ _ _ _ _ _ q31 Oom.dotU (Int.ofNat 19) (Int.negSucc 18) (Int.ofNat 0) rfl
                 have q35 := fun (q33 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L t.τ) (Oom.dot (Int.negSucc 0) (Oom.L (shield 1000000)) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (@ample c f t)
                   (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q33)
                 have q36 := Oom.fuse_cancel _ _ _ _ _ _ q9 (Oom.L (shield 1000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q37 := Oom.fuse_both _ _ _ _ _ _ q36 Oom.dotU (Int.ofNat 19) (Int.negSucc 18) (Int.ofNat 0) rfl
                 have q38 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 18) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 1000000)) Oom.dotZ)) (Oom.Laws.L_num_lo _ _ (shield_eq 1000000) 19 rfl)
                 have q39 := Oom.fuse_pos _ _ _ _ _ _ q37 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q38
                 have q40 := Oom.fuse_left _ _ _ _ _ _ q4 (Oom.L (shield 1000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q41 := Oom.fuse_cancel _ _ _ _ _ _ q40 (Oom.L t.τ) (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q42 := Oom.fuse_both _ _ _ _ _ _ q41 Oom.dotU (Int.ofNat 0) (Int.negSucc 18) (Int.ofNat 19) (@Eq.refl ℤ (Int.ofNat 19))
                 have q43 := Oom.fuse_neg _ _ _ _ _ _ q42 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q39
                 have q44 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q35 q43)
                 have q45 := Oom.fuse_pos _ _ _ _ _ _ q32 rfl rfl rfl true _ Oom.miss_zero q44
                 have q46 := Oom.fuse_neg _ _ _ _ _ _ q30 rfl rfl rfl false false q45
                 have q47 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q16 (Oom.dot (Int.negSucc 99) (Oom.L t.τ) Oom.dotZ)))) _ q26 q46
                 have q48 := Oom.fuse_cancel _ _ _ _ _ _ q9 q16 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q49 := Oom.fuse_both _ _ _ _ _ _ q48 Oom.dotU (Int.ofNat 1900) (Int.negSucc 1899) (Int.ofNat 0) rfl
                 have q50 := Oom.fuse_pos _ _ _ _ _ _ q49 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q47)
                 have q53 := fun (q51 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q15 (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (@Format.started c f) (@Oom.Order.restore _ _ _ _
                   (@Oom.Order.step _ _ _ q15 _ _ rfl) q51)
                 have q54 := Oom.fuse_left _ _ _ _ _ _ q4 (Oom.L 1) (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q55 := Oom.fuse_cancel _ _ _ _ _ _ q54 q15 (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q56 := Oom.fuse_both _ _ _ _ _ _ q55 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q57 := Oom.fuse_cancel _ _ _ _ _ _ q9 (Oom.L 1) (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q58 := Oom.fuse_both _ _ _ _ _ _ q57 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q59 := Oom.fuse_pos _ _ _ _ _ _ q58 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 1 rfl 0 (@Eq.refl Bool true)))
                 have q60 := Oom.fuse_neg _ _ _ _ _ _ q56 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q59
                 have q61 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q53 q60)
                 have q62 := Oom.fuse_left _ _ _ _ _ _ q9 q16 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q63 := Oom.fuse_cancel _ _ _ _ _ _ q62 q15 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q64 := Oom.fuse_both _ _ _ _ _ _ q63 Oom.dotU (Int.ofNat 1900) (Int.ofNat 0) (Int.ofNat 1900) rfl
                 have q65 := Oom.fuse_pos _ _ _ _ _ _ q64 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q50 q61
                 have q66 := Oom.fuse_neg _ _ _ _ _ _ q25 rfl rfl rfl false false q65
                 have q67 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1901)
                 have q68 := Oom.fuse_cancel _ _ _ _ _ _ q67 q16 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q69 := Oom.fuse_both _ _ _ _ _ _ q68 Oom.dotU (Int.negSucc 0) (Int.negSucc 1899) (Int.negSucc 0) rfl
                 have q70 := Oom.fuse_pos _ _ _ _ _ _ q69 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q47)
                 let q71 := Oom.dot (Int.negSucc 1899) Oom.dotU (Oom.dot (Int.ofNat 1) q6 Oom.dotZ)
                 have q72 := Oom.FM.Forward.constImp (Oom.Miss false q71) _ q70
                 have q73 := Oom.fuse_cancel _ _ _ _ _ _ q9 q15 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q74 := Oom.fuse_both _ _ _ _ _ _ q73 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                 have q75 := Oom.fuse_pos _ _ _ _ _ _ q74 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q61
                 have q76 := Oom.FM.Forward.constImp (Oom.Miss false q71) _ q75
                 have q77 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q21 q66 q72 q76)
                 have q78 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1900)
                 have q79 := Oom.fuse_cancel _ _ _ _ _ _ q78 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q80 := Oom.fuse_both _ _ _ _ _ _ q79 Oom.dotU (Int.ofNat 0) (Int.negSucc 1899) (Int.negSucc 0) rfl
                 have q81 := Oom.fuse_pos _ _ _ _ _ _ q80 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q77
                 have q83 := fun (q1 : Nat.lt q3 1) => Oom.FM.Forward.lift1 (Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q6 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ (And.left
                   (Oom.Laws.L_ltRow _ _ q1)) q13 q81
                 exact Nat.le_of_not_gt q83)
  early := t.room
  B := t.Cells
  bases := by (set_option backward.isDefEq.respectTransparency false in
               let q2 := t.τ ^ shield 100
               let q3 := q2 * f.progress
               let q4 := Scale.graphSize c
               let q5 := q3 * q4
               have q6 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
               let q7 := Oom.V c.S
               have q8 := Oom.fuse_right _ _ _ _ _ _ q6 q7 (Int.ofNat 396) (Int.negSucc 395) rfl
               let q9 := Oom.V c.dp
               have q10 := Oom.fuse_right _ _ _ _ _ _ q8 q9 (Int.ofNat 10000) (Int.negSucc 9999) rfl
               let q11 := Oom.V c.dJ
               have q12 := Oom.fuse_right _ _ _ _ _ _ q10 q11 (Int.negSucc 9) (Int.ofNat 10) rfl
               let q13 := Oom.V c.dT
               have q14 := Oom.fuse_right _ _ _ _ _ _ q12 q13 (Int.ofNat 1) (Int.negSucc 0) rfl
               let q15 := Oom.V c.h
               have q16 := Oom.fuse_right _ _ _ _ _ _ q14 q15 (Int.ofNat 1) (Int.negSucc 0) rfl
               let q17 := Oom.L f.progress
               have q18 := Oom.fuse_right _ _ _ _ _ _ q16 q17 (Int.ofNat 1) (Int.negSucc 0) rfl
               let q19 := Oom.L t.τ
               have q20 := Oom.fuse_right _ _ _ _ _ _ q18 q19 (Int.ofNat 1) (Int.negSucc 0) rfl
               let q21 := Nat.card t.g.L.ty
               let q22 := Oom.L (Nat.card f.B * q21)
               have q23 := Oom.fuse_left _ _ _ _ _ _ q20 q22 (Int.ofNat 1) (Int.ofNat 1) rfl
               let q24 := Oom.L (Nat.card (f.B × t.g.L.ty))
               have q25 := Oom.fuse_cancel _ _ _ _ _ _ q23 q24 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q26 := Oom.fuse_both _ _ _ _ _ _ q25 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q27 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
               have q28 := Oom.fuse_cancel _ _ _ _ _ _ q27 q7 (Int.negSucc 395) (Int.ofNat 396) rfl
               have q29 := Oom.fuse_cancel _ _ _ _ _ _ q28 q9 (Int.negSucc 9999) (Int.ofNat 10000) rfl
               have q30 := Oom.fuse_cancel _ _ _ _ _ _ q29 q11 (Int.ofNat 10) (Int.negSucc 9) rfl
               have q31 := Oom.fuse_cancel _ _ _ _ _ _ q30 q13 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q32 := Oom.fuse_cancel _ _ _ _ _ _ q31 q15 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q33 := Oom.fuse_cancel _ _ _ _ _ _ q32 q17 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q34 := Oom.fuse_cancel _ _ _ _ _ _ q33 q19 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q35 := Oom.fuse_cancel _ _ _ _ _ _ q34 q22 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q36 := Oom.fuse_both _ _ _ _ _ _ q35 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               let q38 := Oom.L q21
               let q39 := Oom.L (Nat.card f.B)
               have q42 := fun (q37 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q22 (Oom.dot (Int.ofNat 1) q38 (Oom.dot (Int.ofNat 1) q39 Oom.dotZ))))) (q40 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
                 (Oom.dot (Int.negSucc 0) q22 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ q21 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q22 _ _ _ (@Oom.Order.step _ _ q39 q38 _ _ rfl) rfl) q37) q40
               have q43 := Oom.fuse_left _ _ _ _ _ _ q20 q39 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q44 := Oom.fuse_left _ _ _ _ _ _ q43 q38 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
               have q45 := Oom.fuse_cancel _ _ _ _ _ _ q44 q22 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q46 := Oom.fuse_both _ _ _ _ _ _ q45 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q47 := Oom.fuse_left _ _ _ _ _ _ q27 q7 (Int.negSucc 395) (Int.negSucc 395) rfl
               have q48 := Oom.fuse_left _ _ _ _ _ _ q47 q9 (Int.negSucc 9999) (Int.negSucc 9999) rfl
               have q49 := Oom.fuse_left _ _ _ _ _ _ q48 q11 (Int.ofNat 10) (Int.ofNat 10) rfl
               have q50 := Oom.fuse_left _ _ _ _ _ _ q49 q13 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q51 := Oom.fuse_left _ _ _ _ _ _ q50 q15 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q52 := Oom.fuse_left _ _ _ _ _ _ q51 q17 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q53 := Oom.fuse_cancel _ _ _ _ _ _ q52 q19 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q54 := Oom.fuse_left _ _ _ _ _ _ q53 q39 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q55 := Oom.fuse_cancel _ _ _ _ _ _ q54 q38 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q56 := Oom.fuse_both _ _ _ _ _ _ q55 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q57 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (f.progress * q4))
               let q58 := Oom.L q4
               have q59 := Oom.fuse_left _ _ _ _ _ _ q16 q58 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q60 := Oom.fuse_cancel _ _ _ _ _ _ q59 q17 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               let q61 := Oom.L (f.progress * q4)
               have q62 := Oom.fuse_cancel _ _ _ _ _ _ q60 q61 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q63 := Oom.fuse_both _ _ _ _ _ _ q62 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q64 := Oom.eq_le q4 _ (@Eq.refl ℕ (Scale.graphExp c / c.H))
               let q66 := Oom.L (Scale.graphExp c / c.H)
               let q67 := Oom.L c.H
               let q68 := Oom.L (Scale.graphExp c)
               let q70 := Oom.dot (Int.negSucc 0) q66 Oom.dotZ
               have q71 := Oom.Laws.L_div_up _ _ _ (@Eq.refl ℕ (Scale.graphExp c / c.H))
               have q73 := fun (q65 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q66 (Oom.dot (Int.negSucc 0) q67 (Oom.dot (Int.ofNat 1) q68 Oom.dotZ))))) (q69 : Oom.Miss false (Oom.dot
                 (Int.negSucc 0) Oom.dotU q70)) => And.left q71 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q66 _ _ _ (@Oom.Order.step _ _ q68 q67 _ _ rfl) rfl) q65) q69
               have q74 := Oom.fuse_left _ _ _ _ _ _ q16 q68 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q75 := Oom.fuse_left _ _ _ _ _ _ q74 q67 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q76 := Oom.fuse_cancel _ _ _ _ _ _ q75 q66 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q77 := Oom.fuse_both _ _ _ _ _ _ q76 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q78 := Oom.fuse_cancel _ _ _ _ _ _ q48 q11 (Int.ofNat 10) (Int.negSucc 9) rfl
               have q79 := Oom.fuse_left _ _ _ _ _ _ q78 q13 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q80 := Oom.fuse_left _ _ _ _ _ _ q79 q15 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q81 := Oom.fuse_left _ _ _ _ _ _ q80 q68 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
               have q82 := Oom.fuse_cancel _ _ _ _ _ _ q81 q67 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q83 := Oom.fuse_both _ _ _ _ _ _ q82 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q84 := Oom.fuse_cancel _ _ _ _ _ _ q29 q13 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q85 := Oom.fuse_cancel _ _ _ _ _ _ q84 q15 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q86 := Oom.fuse_cancel _ _ _ _ _ _ q85 q68 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q87 := Oom.fuse_both _ _ _ _ _ _ q86 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q88 := Oom.fuse_right _ _ _ _ _ _ q10 q13 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q89 := Oom.fuse_right _ _ _ _ _ _ q88 q15 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               let q90 := c.s ^ shield 400
               let q91 := Oom.L (c.E * q90)
               have q92 := Oom.fuse_left _ _ _ _ _ _ q89 q91 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
               have q93 := Oom.fuse_cancel _ _ _ _ _ _ q92 q68 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q94 := Oom.fuse_both _ _ _ _ _ _ q93 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               let q96 := Oom.L q90
               let q97 := Oom.L c.E
               let q99 := Oom.dot (Int.negSucc 0) q91 Oom.dotZ
               have q101 := fun (q95 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q91 (Oom.dot (Int.ofNat 1) q96 (Oom.dot (Int.ofNat 1) q97 Oom.dotZ))))) (q98 : Oom.Miss false (Oom.dot
                 (Int.negSucc 0) Oom.dotU q99)) => And.left (@Oom.Laws.L_mulRow_up _ q90 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q91 _ _ _ (@Oom.Order.step _ _ q97 q96 _ _ rfl) rfl) q95) q98
               have q102 := Oom.fuse_left _ _ _ _ _ _ q89 q97 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q103 := Oom.fuse_left _ _ _ _ _ _ q102 q96 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
               have q104 := Oom.fuse_cancel _ _ _ _ _ _ q103 q91 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q105 := Oom.fuse_both _ _ _ _ _ _ q104 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q106 := Oom.fuse_both _ _ _ _ _ _ q27 q7 (Int.negSucc 395) (Int.ofNat 400) (Int.ofNat 4) rfl
               have q107 := Oom.fuse_left _ _ _ _ _ _ q106 q9 (Int.negSucc 9999) (Int.negSucc 9999) rfl
               have q108 := Oom.fuse_left _ _ _ _ _ _ q107 q13 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q109 := Oom.fuse_left _ _ _ _ _ _ q108 q15 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q110 := Oom.fuse_left _ _ _ _ _ _ q109 q97 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q111 := Oom.fuse_cancel _ _ _ _ _ _ q110 q96 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q112 := Oom.fuse_both _ _ _ _ _ _ q111 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q113 := Oom.fuse_cancel _ _ _ _ _ _ q27 q7 (Int.ofNat 4) (Int.negSucc 3) rfl
               have q114 := Oom.fuse_cancel _ _ _ _ _ _ q113 q9 (Int.negSucc 9999) (Int.ofNat 10000) rfl
               have q115 := Oom.fuse_cancel _ _ _ _ _ _ q114 q13 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q116 := Oom.fuse_cancel _ _ _ _ _ _ q115 q15 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q117 := Oom.fuse_cancel _ _ _ _ _ _ q116 q97 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q118 := Oom.fuse_both _ _ _ _ _ _ q117 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q119 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.E_eq c))
               have q120 := Oom.fuse_right _ _ _ _ _ _ q6 q7 (Int.negSucc 3) (Int.ofNat 4) rfl
               have q121 := Oom.fuse_right _ _ _ _ _ _ q120 q9 (Int.ofNat 10000) (Int.negSucc 9999) rfl
               have q122 := Oom.fuse_right _ _ _ _ _ _ q121 q13 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q123 := Oom.fuse_right _ _ _ _ _ _ q122 q15 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               let q124 := Oom.L (c.T * c.P)
               have q125 := Oom.fuse_left _ _ _ _ _ _ q123 q124 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q126 := Oom.fuse_cancel _ _ _ _ _ _ q125 q97 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q127 := Oom.fuse_both _ _ _ _ _ _ q126 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               let q129 := Oom.L c.P
               let q130 := Oom.L c.T
               let q132 := Oom.dot (Int.negSucc 0) q124 Oom.dotZ
               have q133 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (c.T * c.P))
               have q135 := fun (q128 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q124 (Oom.dot (Int.ofNat 1) q129 (Oom.dot (Int.ofNat 1) q130 Oom.dotZ))))) (q131 : Oom.Miss false (Oom.dot
                 (Int.negSucc 0) Oom.dotU q132)) => And.left q133 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q124 _ _ _ (@Oom.Order.step _ _ q130 q129 _ _ rfl) rfl) q128) q131
               have q136 := Oom.fuse_left _ _ _ _ _ _ q122 q130 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q137 := Oom.fuse_right _ _ _ _ _ _ q136 q15 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q138 := Oom.fuse_left _ _ _ _ _ _ q137 q129 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
               have q139 := Oom.fuse_cancel _ _ _ _ _ _ q138 q124 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q140 := Oom.fuse_both _ _ _ _ _ _ q139 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q141 := Oom.fuse_left _ _ _ _ _ _ q114 q13 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q142 := Oom.fuse_left _ _ _ _ _ _ q141 q130 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
               have q143 := Oom.fuse_cancel _ _ _ _ _ _ q142 q15 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q144 := Oom.fuse_cancel _ _ _ _ _ _ q143 q129 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q145 := Oom.fuse_both _ _ _ _ _ _ q144 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q146 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.T_eq c))
               have q147 := Oom.fuse_right _ _ _ _ _ _ q6 q13 (Int.ofNat 1) (Int.negSucc 0) rfl
               let q148 := Oom.L (2 ^ c.dT)
               have q149 := Oom.fuse_left _ _ _ _ _ _ q147 q148 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q150 := Oom.fuse_cancel _ _ _ _ _ _ q149 q130 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q151 := Oom.fuse_both _ _ _ _ _ _ q150 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q152 := Oom.fuse_cancel _ _ _ _ _ _ q27 q13 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q153 := Oom.fuse_cancel _ _ _ _ _ _ q152 q148 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q154 := Oom.fuse_both _ _ _ _ _ _ q153 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q155 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q148 (Oom.dot (Int.ofNat 1) q13 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dT)))
               have q156 := Oom.fuse_pos _ _ _ _ _ _ q154 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q155
               have q157 := Oom.fuse_neg _ _ _ _ _ _ q151 rfl rfl rfl false false q156
               have q158 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q130 (Oom.dot (Int.ofNat 1) q148 Oom.dotZ)))) _ q146 q157
               have q159 := Oom.fuse_cancel _ _ _ _ _ _ q152 q130 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q160 := Oom.fuse_both _ _ _ _ _ _ q159 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q161 := Oom.fuse_pos _ _ _ _ _ _ q160 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q158)
               have q162 := Oom.fuse_right _ _ _ _ _ _ q121 q15 (Int.ofNat 1) (Int.negSucc 0) rfl
               let q163 := 2 ^ c.h
               let q164 := q163 * c.h
               let q165 := Oom.L (q164 / c.s ^ 4)
               have q166 := Oom.fuse_left _ _ _ _ _ _ q162 q165 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
               have q167 := Oom.fuse_cancel _ _ _ _ _ _ q166 q129 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q168 := Oom.fuse_both _ _ _ _ _ _ q167 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               let q170 := Oom.L (c.s ^ 4)
               let q171 := Oom.L q164
               let q173 := Oom.dot (Int.negSucc 0) q165 Oom.dotZ
               have q175 := fun (q169 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q165 (Oom.dot (Int.negSucc 0) q170 (Oom.dot (Int.ofNat 1) q171 Oom.dotZ))))) (q172 : Oom.Miss false (Oom.dot
                 (Int.negSucc 0) Oom.dotU q173)) => And.left (@Oom.Laws.L_div_up q164 _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q165 _ _ _ (@Oom.Order.step _ _ q171 q170 _ _ rfl) rfl) q169) q172
               have q176 := Oom.fuse_left _ _ _ _ _ _ q162 q171 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q177 := Oom.fuse_left _ _ _ _ _ _ q176 q170 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q178 := Oom.fuse_cancel _ _ _ _ _ _ q177 q165 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q179 := Oom.fuse_both _ _ _ _ _ _ q178 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q180 := Oom.fuse_left _ _ _ _ _ _ q113 q9 (Int.negSucc 9999) (Int.negSucc 9999) rfl
               have q181 := Oom.fuse_left _ _ _ _ _ _ q180 q15 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q182 := Oom.fuse_left _ _ _ _ _ _ q181 q171 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
               have q183 := Oom.fuse_cancel _ _ _ _ _ _ q182 q170 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q184 := Oom.fuse_both _ _ _ _ _ _ q183 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q185 := Oom.fuse_cancel _ _ _ _ _ _ q27 q9 (Int.negSucc 9999) (Int.ofNat 10000) rfl
               have q186 := Oom.fuse_cancel _ _ _ _ _ _ q185 q15 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q187 := Oom.fuse_cancel _ _ _ _ _ _ q186 q171 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q188 := Oom.fuse_both _ _ _ _ _ _ q187 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               let q190 := Oom.L c.h
               let q191 := Oom.L q163
               let q193 := Oom.dot (Int.negSucc 0) q171 Oom.dotZ
               have q195 := fun (q189 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q171 (Oom.dot (Int.ofNat 1) q190 (Oom.dot (Int.ofNat 1) q191 Oom.dotZ))))) (q192 : Oom.Miss false (Oom.dot
                 (Int.negSucc 0) Oom.dotU q193)) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q164)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q171 _ _ _ (@Oom.Order.step _ _ q191 q190 _ _ rfl) rfl) q189) q192
               have q196 := Oom.fuse_right _ _ _ _ _ _ q6 q9 (Int.ofNat 10000) (Int.negSucc 9999) rfl
               have q197 := Oom.fuse_right _ _ _ _ _ _ q196 q15 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q198 := Oom.fuse_left _ _ _ _ _ _ q197 q191 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q199 := Oom.fuse_left _ _ _ _ _ _ q198 q190 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
               have q200 := Oom.fuse_cancel _ _ _ _ _ _ q199 q171 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q201 := Oom.fuse_both _ _ _ _ _ _ q200 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q202 := Oom.fuse_left _ _ _ _ _ _ q185 q15 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q203 := Oom.fuse_left _ _ _ _ _ _ q202 q191 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q204 := Oom.fuse_cancel _ _ _ _ _ _ q203 q190 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q205 := Oom.fuse_both _ _ _ _ _ _ q204 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q206 := Oom.fuse_cancel _ _ _ _ _ _ q27 q15 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q207 := Oom.fuse_cancel _ _ _ _ _ _ q206 q191 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q208 := Oom.fuse_both _ _ _ _ _ _ q207 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q209 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q191 (Oom.dot (Int.ofNat 1) q15 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ q163))
               have q210 := Oom.fuse_pos _ _ _ _ _ _ q208 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q209
               have q211 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.h_eq c))
               have q212 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.p ^ shield 10000)) _ (shield_eq 10000) (@Eq.refl Bool true)
               have q213 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 10000)
               have q214 := Oom.fuse_right _ _ _ _ _ _ q213 q9 (Int.ofNat 10000) (Int.negSucc 0) rfl
               let q215 := Oom.L c.p
               have q216 := Oom.fuse_left _ _ _ _ _ _ q214 q215 (Int.ofNat 10000) (Int.ofNat 1) rfl
               let q217 := Oom.L (c.p ^ shield 10000)
               have q218 := Oom.fuse_cancel _ _ _ _ _ _ q216 q217 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q219 := Oom.fuse_both _ _ _ _ _ _ q218 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q220 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.p_eq c))
               have q221 := Oom.fuse_right _ _ _ _ _ _ q6 q9 (Int.ofNat 1) (Int.negSucc 0) rfl
               let q222 := Oom.L (2 ^ c.dp)
               have q223 := Oom.fuse_left _ _ _ _ _ _ q221 q222 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q224 := Oom.fuse_cancel _ _ _ _ _ _ q223 q215 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q225 := Oom.fuse_both _ _ _ _ _ _ q224 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q226 := Oom.fuse_cancel _ _ _ _ _ _ q27 q9 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q227 := Oom.fuse_cancel _ _ _ _ _ _ q226 q222 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q228 := Oom.fuse_both _ _ _ _ _ _ q227 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q229 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q222 (Oom.dot (Int.ofNat 1) q9 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dp)))
               have q230 := Oom.fuse_pos _ _ _ _ _ _ q228 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q229
               have q231 := Oom.fuse_neg _ _ _ _ _ _ q225 rfl rfl rfl false false q230
               have q232 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q215 (Oom.dot (Int.ofNat 1) q222 Oom.dotZ)))) _ q220 q231
               have q233 := Oom.fuse_cancel _ _ _ _ _ _ q226 q215 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q234 := Oom.fuse_both _ _ _ _ _ _ q233 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q235 := Oom.fuse_pos _ _ _ _ _ _ q234 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q232)
               have q236 := Oom.fuse_neg _ _ _ _ _ _ q219 rfl rfl rfl false false q235
               have q237 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000) (Int.ofNat 1)
               have q238 := Oom.fuse_right _ _ _ _ _ _ q237 q7 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999) rfl
               have q239 := Oom.fuse_cancel _ _ _ _ _ _ q238 q9 (Int.negSucc 9999) (Int.ofNat 1) rfl
               have q240 := Oom.fuse_both _ _ _ _ _ _ q239 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q241 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000) (Int.ofNat 1)
               let q242 := Oom.V c.M
               have q243 := Oom.fuse_right _ _ _ _ _ _ q241 q242 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                 (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
               have q244 := Oom.fuse_cancel _ _ _ _ _ _ q243 q7 (Int.negSucc 9999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q245 := Oom.fuse_both _ _ _ _ _ _ q244 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q248 := fun (q246 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q242 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.M_lower c)
                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q242 _ _ rfl) q246)
               have q249 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
               have q250 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q249)
               have q251 := Oom.fuse_cancel _ _ _ _ _ _ q27 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
               have q252 := Oom.fuse_both _ _ _ _ _ _ q251 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
               have q253 := Oom.fuse_pos _ _ _ _ _ _ q252 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q250
               have q254 := Oom.fuse_left _ _ _ _ _ _ q6 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
               have q255 := Oom.fuse_cancel _ _ _ _ _ _ q254 q242 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q256 := Oom.fuse_both _ _ _ _ _ _ q255 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
               have q257 := Oom.fuse_neg _ _ _ _ _ _ q256 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q253
               have q258 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q248 q257)
               have q259 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                 (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
               have q260 := Oom.fuse_cancel _ _ _ _ _ _ q259 q242 (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q261 := @Eq.refl ℤ (Int.negSucc 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
               have q262 := Oom.fuse_both _ _ _ _ _ _ q260 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q261
               have q263 := Oom.fuse_pos _ _ _ _ _ _ q262 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q258
               let q265 := Oom.V (shield 1000000000000000000 * c.dS)
               have q267 := fun (q264 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q7 (Oom.dot (Int.negSucc 0) q265 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.S_lower c) (@Oom.Order.restore _ _ _ _
                 (@Oom.Order.step _ _ q265 q7 _ _ rfl) q264)
               have q268 := Oom.fuse_right _ _ _ _ _ _ q6 q242 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) rfl
               have q269 := Oom.fuse_left _ _ _ _ _ _ q268 q265 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q270 := Oom.fuse_cancel _ _ _ _ _ _ q269 q7 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q271 := Oom.fuse_both _ _ _ _ _ _ q270 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q272 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
               have q273 := Oom.fuse_right _ _ _ _ _ _ q272 q242 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) rfl
               have q274 := Oom.fuse_left _ _ _ _ _ _ q273 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
               have q275 := Oom.fuse_cancel _ _ _ _ _ _ q274 q265 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q276 := Oom.fuse_both _ _ _ _ _ _ q275 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               let q278 := Oom.V (shield 1000000000000000000 * c.R)
               have q280 := fun (q277 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) q278 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dS_lower c) (@Oom.Order.restore _ _ _ _
                 (@Oom.Order.step _ _ q278 _ _ _ rfl) q277)
               have q281 := Oom.fuse_right _ _ _ _ _ _ q6 q242 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) rfl
               have q282 := Oom.fuse_left _ _ _ _ _ _ q281 q278 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q283 := Oom.fuse_cancel _ _ _ _ _ _ q282 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q284 := Oom.fuse_both _ _ _ _ _ _ q283 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q285 := Oom.fuse_right _ _ _ _ _ _ q272 q242 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
               have q286 := Oom.fuse_left _ _ _ _ _ _ q285 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
               have q287 := Oom.fuse_cancel _ _ _ _ _ _ q286 q278 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q288 := Oom.fuse_both _ _ _ _ _ _ q287 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               let q290 := Oom.V (shield 1000000000000000000 * c.R0)
               have q292 := fun (q289 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) q290 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R_lower c) (@Oom.Order.restore _ _ _ _
                 (@Oom.Order.step _ _ q290 _ _ _ rfl) q289)
               have q293 := Oom.fuse_right _ _ _ _ _ _ q6 q242 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
               have q294 := Oom.fuse_left _ _ _ _ _ _ q293 q290 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q295 := Oom.fuse_cancel _ _ _ _ _ _ q294 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q296 := Oom.fuse_both _ _ _ _ _ _ q295 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q297 := Oom.fuse_right _ _ _ _ _ _ q272 q242 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
               have q298 := Oom.fuse_left _ _ _ _ _ _ q297 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
               have q299 := Oom.fuse_cancel _ _ _ _ _ _ q298 q290 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q300 := Oom.fuse_both _ _ _ _ _ _ q299 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               let q302 := Oom.V (shield 1000000000000000000 * c.M)
               have q304 := fun (q301 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) q302 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R0_lower c) (@Oom.Order.restore _ _ _ _
                 (@Oom.Order.step _ _ q302 _ _ _ rfl) q301)
               have q305 := Oom.fuse_right _ _ _ _ _ _ q6 q242 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
               have q306 := Oom.fuse_left _ _ _ _ _ _ q305 q302 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q307 := Oom.fuse_cancel _ _ _ _ _ _ q306 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q308 := Oom.fuse_both _ _ _ _ _ _ q307 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q309 := Oom.fuse_cancel _ _ _ _ _ _ q27 q242 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
               have q310 := Oom.fuse_cancel _ _ _ _ _ _ q309 q302 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q311 := Oom.fuse_both _ _ _ _ _ _ q310 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q312 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q302 (Oom.dot (Int.negSucc 999999999999999999) q242 Oom.dotZ))) (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
                 (shield_eq 1000000000000000000))
               have q313 := Oom.fuse_pos _ _ _ _ _ _ q311 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q312
               have q314 := Oom.fuse_neg _ _ _ _ _ _ q308 rfl rfl rfl false false q313
               have q315 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q304 q314)
               have q316 := Oom.fuse_cancel _ _ _ _ _ _ q309 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
               have q317 := Oom.fuse_both _ _ _ _ _ _ q316 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q318 := Oom.fuse_pos _ _ _ _ _ _ q317 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q315
               have q319 := Oom.fuse_neg _ _ _ _ _ _ q300 rfl rfl rfl false false q318
               have q320 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q290 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R0) Oom.dotZ)))) _
                 (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q319
               have q321 := Oom.fuse_cancel _ _ _ _ _ _ q27 q242 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
               have q322 := Oom.fuse_cancel _ _ _ _ _ _ q321 q290 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q323 := Oom.fuse_both _ _ _ _ _ _ q322 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q324 := Oom.fuse_pos _ _ _ _ _ _ q323 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q320)
               have q325 := Oom.fuse_neg _ _ _ _ _ _ q296 rfl rfl rfl false false q324
               have q326 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q292 q325)
               have q327 := Oom.fuse_cancel _ _ _ _ _ _ q321 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
               have q328 := Oom.fuse_both _ _ _ _ _ _ q327 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q329 := Oom.fuse_pos _ _ _ _ _ _ q328 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q326
               have q330 := Oom.fuse_neg _ _ _ _ _ _ q288 rfl rfl rfl false false q329
               have q331 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q278 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R) Oom.dotZ)))) _
                 (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q330
               have q332 := Oom.fuse_cancel _ _ _ _ _ _ q27 q242 (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
               have q333 := Oom.fuse_cancel _ _ _ _ _ _ q332 q278 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q334 := Oom.fuse_both _ _ _ _ _ _ q333 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q335 := Oom.fuse_pos _ _ _ _ _ _ q334 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q331)
               have q336 := Oom.fuse_neg _ _ _ _ _ _ q284 rfl rfl rfl false false q335
               have q337 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q280 q336)
               have q338 := Oom.fuse_cancel _ _ _ _ _ _ q332 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
               have q339 := Oom.fuse_both _ _ _ _ _ _ q338 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q340 := Oom.fuse_pos _ _ _ _ _ _ q339 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q337
               have q341 := Oom.fuse_neg _ _ _ _ _ _ q276 rfl rfl rfl false false q340
               have q342 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q265 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dS) Oom.dotZ)))) _
                 (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q341
               have q343 := Oom.fuse_cancel _ _ _ _ _ _ q27 q242 (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) rfl
               have q344 := Oom.fuse_cancel _ _ _ _ _ _ q343 q265 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q345 := Oom.fuse_both _ _ _ _ _ _ q344 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q346 := Oom.fuse_pos _ _ _ _ _ _ q345 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q342)
               have q347 := Oom.fuse_neg _ _ _ _ _ _ q271 rfl rfl rfl false false q346
               have q348 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q267 q347)
               have q349 := Oom.fuse_pos _ _ _ _ _ _ q245 rfl rfl rfl true _ q263 q348
               let q351 := Oom.V (shield 1000000000000000000 * c.S)
               have q353 := fun (q350 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q9 (Oom.dot (Int.negSucc 0) q351 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dp_lower c) (@Oom.Order.restore _ _ _ _
                 (@Oom.Order.step _ _ q351 q9 _ _ rfl) q350)
               have q354 := Oom.fuse_right _ _ _ _ _ _ q6 q7 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
               have q355 := Oom.fuse_left _ _ _ _ _ _ q354 q351 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q356 := Oom.fuse_cancel _ _ _ _ _ _ q355 q9 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q357 := Oom.fuse_both _ _ _ _ _ _ q356 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q358 := Oom.fuse_cancel _ _ _ _ _ _ q27 q7 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
               have q359 := Oom.fuse_cancel _ _ _ _ _ _ q358 q351 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q360 := Oom.fuse_both _ _ _ _ _ _ q359 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q361 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q351 (Oom.dot (Int.negSucc 999999999999999999) q7 Oom.dotZ))) (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
                 (shield_eq 1000000000000000000))
               have q362 := Oom.fuse_pos _ _ _ _ _ _ q360 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q361
               have q363 := Oom.fuse_neg _ _ _ _ _ _ q357 rfl rfl rfl false false q362
               have q364 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q353 q363)
               have q365 := Oom.fuse_pos _ _ _ _ _ _ q240 rfl rfl rfl true _ q349 q364
               have q366 := Oom.fuse_cancel _ _ _ _ _ _ q196 q217 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q367 := Oom.fuse_both _ _ _ _ _ _ q366 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
               have q368 := Oom.fuse_neg _ _ _ _ _ _ q367 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q365
               let q369 := Oom.dot (Int.negSucc 0) q217 Oom.dotZ
               have q370 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q217 (Oom.dot (Int.ofNat 10000) q215 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                 (Int.negSucc 0) Oom.dotU q369)) _ q212 q236 q368
               have q371 := Oom.fuse_cancel _ _ _ _ _ _ q185 q217 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q372 := Oom.fuse_both _ _ _ _ _ _ q371 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q373 := Oom.fuse_pos _ _ _ _ _ _ q372 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q370)
               have q374 := Oom.fuse_left _ _ _ _ _ _ q196 q217 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q375 := Oom.fuse_cancel _ _ _ _ _ _ q374 q190 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q376 := Oom.fuse_both _ _ _ _ _ _ q375 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q377 := Oom.fuse_neg _ _ _ _ _ _ q376 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q373
               have q378 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q190 (Oom.dot (Int.ofNat 1) q217 Oom.dotZ)))) _ q211 q377
               have q379 := Oom.fuse_pos _ _ _ _ _ _ q205 rfl rfl rfl true _ q210 (Oom.FM.Forward.toHolds _ _ q378)
               have q380 := Oom.fuse_neg _ _ _ _ _ _ q201 rfl rfl rfl false false q379
               have q381 := Oom.fuse_left _ _ _ _ _ _ q27 q9 (Int.negSucc 9999) (Int.negSucc 9999) rfl
               have q382 := Oom.fuse_right _ _ _ _ _ _ q381 q13 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
               have q383 := Oom.fuse_cancel _ _ _ _ _ _ q382 q15 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q384 := Oom.fuse_both _ _ _ _ _ _ q383 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q385 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000) (Int.ofNat 1)
               have q386 := Oom.fuse_left _ _ _ _ _ _ q385 q9 (Int.negSucc 9999) (Int.negSucc 9999) rfl
               have q387 := Oom.fuse_right _ _ _ _ _ _ q386 q11 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
               have q388 := Oom.fuse_cancel _ _ _ _ _ _ q387 q13 (Int.negSucc 999999999999999999) (Int.ofNat 1) rfl
               have q389 := Oom.fuse_both _ _ _ _ _ _ q388 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
               have q390 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000) (Int.ofNat 1)
               have q391 := Oom.fuse_both _ _ _ _ _ _ q390 q9 (Int.negSucc 9999) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999) rfl
               have q392 := Oom.fuse_cancel _ _ _ _ _ _ q391 q11 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q393 := Oom.fuse_both _ _ _ _ _ _ q392 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q394 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000010000) (Int.ofNat 1)
               have q395 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999)
               have q396 := Oom.fuse_right _ _ _ _ _ _ q394 q7 (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999) q395
               have q397 := Oom.fuse_cancel _ _ _ _ _ _ q396 q9 (Int.negSucc 1000000000000000000000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q398 := Oom.fuse_both _ _ _ _ _ _ q397 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q399 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000010000000000000000000000) (Int.ofNat 1)
               have q400 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
               have q401 := Oom.fuse_right _ _ _ _ _ _ q399 q242 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q400
               have q402 := Oom.fuse_cancel _ _ _ _ _ _ q401 q7 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q403 := Oom.fuse_both _ _ _ _ _ _ q402 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q404 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                 (Int.ofNat 1000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
               have q405 := Oom.fuse_cancel _ _ _ _ _ _ q404 q242 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1)
                 (@Eq.refl ℤ (Int.ofNat 0))
               have q406 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
               have q407 := Oom.fuse_both _ _ _ _ _ _ q405 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q406
               have q408 := Oom.fuse_pos _ _ _ _ _ _ q407 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q258
               have q409 := Oom.fuse_pos _ _ _ _ _ _ q403 rfl rfl rfl true _ q408 q348
               have q410 := Oom.fuse_pos _ _ _ _ _ _ q398 rfl rfl rfl true _ q409 q364
               let q412 := Oom.V (shield 1000000000000000000 * c.dp)
               have q414 := fun (q411 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q11 (Oom.dot (Int.negSucc 0) q412 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dJ_lower c) (@Oom.Order.restore _ _ _ _
                 (@Oom.Order.step _ _ q412 q11 _ _ rfl) q411)
               have q415 := Oom.fuse_right _ _ _ _ _ _ q6 q9 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
               have q416 := Oom.fuse_left _ _ _ _ _ _ q415 q412 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q417 := Oom.fuse_cancel _ _ _ _ _ _ q416 q11 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q418 := Oom.fuse_both _ _ _ _ _ _ q417 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q419 := Oom.fuse_cancel _ _ _ _ _ _ q27 q9 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
               have q420 := Oom.fuse_cancel _ _ _ _ _ _ q419 q412 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q421 := Oom.fuse_both _ _ _ _ _ _ q420 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q422 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q412 (Oom.dot (Int.negSucc 999999999999999999) q9 Oom.dotZ))) (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
                 (shield_eq 1000000000000000000))
               have q423 := Oom.fuse_pos _ _ _ _ _ _ q421 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q422
               have q424 := Oom.fuse_neg _ _ _ _ _ _ q418 rfl rfl rfl false false q423
               have q425 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q414 q424)
               have q426 := Oom.fuse_pos _ _ _ _ _ _ q393 rfl rfl rfl true _ q410 q425
               let q428 := Oom.V (shield 1000000000000000000 * c.dJ)
               have q430 := fun (q427 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q13 (Oom.dot (Int.negSucc 0) q428 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dT_lower c) (@Oom.Order.restore _ _ _ _
                 (@Oom.Order.step _ _ q428 q13 _ _ rfl) q427)
               have q431 := Oom.fuse_right _ _ _ _ _ _ q6 q11 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
               have q432 := Oom.fuse_left _ _ _ _ _ _ q431 q428 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q433 := Oom.fuse_cancel _ _ _ _ _ _ q432 q13 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q434 := Oom.fuse_both _ _ _ _ _ _ q433 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q435 := Oom.fuse_cancel _ _ _ _ _ _ q27 q11 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
               have q436 := Oom.fuse_cancel _ _ _ _ _ _ q435 q428 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q437 := Oom.fuse_both _ _ _ _ _ _ q436 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q438 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q428 (Oom.dot (Int.negSucc 999999999999999999) q11 Oom.dotZ))) (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
                 (shield_eq 1000000000000000000))
               have q439 := Oom.fuse_pos _ _ _ _ _ _ q437 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q438
               have q440 := Oom.fuse_neg _ _ _ _ _ _ q434 rfl rfl rfl false false q439
               have q441 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q430 q440)
               have q442 := Oom.fuse_pos _ _ _ _ _ _ q389 rfl rfl rfl true _ q426 q441
               let q444 := Oom.V (shield 1000000000000000000 * c.dT)
               have q446 := fun (q443 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q15 (Oom.dot (Int.negSucc 0) q444 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.h_lower c) (@Oom.Order.restore _ _ _ _
                 (@Oom.Order.step _ _ q444 q15 _ _ rfl) q443)
               have q447 := Oom.fuse_right _ _ _ _ _ _ q6 q13 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
               have q448 := Oom.fuse_left _ _ _ _ _ _ q447 q444 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q449 := Oom.fuse_cancel _ _ _ _ _ _ q448 q15 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q450 := Oom.fuse_both _ _ _ _ _ _ q449 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q451 := Oom.fuse_cancel _ _ _ _ _ _ q27 q13 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
               have q452 := Oom.fuse_cancel _ _ _ _ _ _ q451 q444 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q453 := Oom.fuse_both _ _ _ _ _ _ q452 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q454 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q444 (Oom.dot (Int.negSucc 999999999999999999) q13 Oom.dotZ))) (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
                 (shield_eq 1000000000000000000))
               have q455 := Oom.fuse_pos _ _ _ _ _ _ q453 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q454
               have q456 := Oom.fuse_neg _ _ _ _ _ _ q450 rfl rfl rfl false false q455
               have q457 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q446 q456)
               have q458 := Oom.fuse_pos _ _ _ _ _ _ q384 rfl rfl rfl true _ q442 q457
               have q459 := Oom.fuse_cancel _ _ _ _ _ _ q197 q171 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q460 := Oom.fuse_both _ _ _ _ _ _ q459 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q461 := Oom.fuse_neg _ _ _ _ _ _ q460 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q458
               have q462 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q195 q380 q461)
               have q463 := Oom.fuse_pos _ _ _ _ _ _ q188 rfl rfl rfl true _ Oom.miss_zero q462
               have q464 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.s ^ 4)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
               have q465 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 4)
               have q466 := Oom.fuse_right _ _ _ _ _ _ q465 q7 (Int.negSucc 3) (Int.ofNat 1) rfl
               let q467 := Oom.L c.s
               have q468 := Oom.fuse_left _ _ _ _ _ _ q466 q467 (Int.negSucc 3) (Int.negSucc 0) rfl
               have q469 := Oom.fuse_cancel _ _ _ _ _ _ q468 q170 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q470 := Oom.fuse_both _ _ _ _ _ _ q469 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               let q472 := Oom.L (2 ^ c.S)
               have q474 := fun (q471 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q467 (Oom.dot (Int.negSucc 0) q472 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.s_eq c)))
                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q472 q467 _ _ rfl) q471)
               have q475 := Oom.fuse_right _ _ _ _ _ _ q6 q7 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q476 := Oom.fuse_left _ _ _ _ _ _ q475 q472 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q477 := Oom.fuse_cancel _ _ _ _ _ _ q476 q467 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q478 := Oom.fuse_both _ _ _ _ _ _ q477 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q479 := Oom.fuse_cancel _ _ _ _ _ _ q27 q7 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q480 := Oom.fuse_cancel _ _ _ _ _ _ q479 q472 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q481 := Oom.fuse_both _ _ _ _ _ _ q480 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q482 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q472 (Oom.dot (Int.negSucc 0) q7 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.S)))
               have q483 := Oom.fuse_pos _ _ _ _ _ _ q481 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q482
               have q484 := Oom.fuse_neg _ _ _ _ _ _ q478 rfl rfl rfl false false q483
               have q485 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q474 q484)
               have q486 := Oom.fuse_cancel _ _ _ _ _ _ q479 q467 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q487 := Oom.fuse_both _ _ _ _ _ _ q486 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q488 := Oom.fuse_pos _ _ _ _ _ _ q487 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q485
               have q489 := Oom.fuse_neg _ _ _ _ _ _ q470 rfl rfl rfl false false q488
               have q490 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q170 (Oom.dot (Int.negSucc 3) q467 Oom.dotZ)))) _ q464 q489
               have q491 := Oom.fuse_pos _ _ _ _ _ _ q184 rfl rfl rfl true _ q463 (Oom.FM.Forward.toHolds _ _ q490)
               have q492 := Oom.fuse_neg _ _ _ _ _ _ q179 rfl rfl rfl false false q491
               have q493 := Oom.fuse_left _ _ _ _ _ _ q27 q7 (Int.ofNat 4) (Int.ofNat 4) rfl
               have q494 := Oom.fuse_left _ _ _ _ _ _ q493 q9 (Int.negSucc 9999) (Int.negSucc 9999) rfl
               have q495 := Oom.fuse_right _ _ _ _ _ _ q494 q13 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
               have q496 := Oom.fuse_cancel _ _ _ _ _ _ q495 q15 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q497 := Oom.fuse_both _ _ _ _ _ _ q496 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
               have q498 := Oom.fuse_left _ _ _ _ _ _ q385 q7 (Int.ofNat 4) (Int.ofNat 4) rfl
               have q499 := Oom.fuse_left _ _ _ _ _ _ q498 q9 (Int.negSucc 9999) (Int.negSucc 9999) rfl
               have q500 := Oom.fuse_right _ _ _ _ _ _ q499 q11 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
               have q501 := Oom.fuse_cancel _ _ _ _ _ _ q500 q13 (Int.negSucc 999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q502 := Oom.fuse_both _ _ _ _ _ _ q501 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
               have q503 := Oom.fuse_left _ _ _ _ _ _ q390 q7 (Int.ofNat 4) (Int.ofNat 4) rfl
               have q504 := Oom.fuse_both _ _ _ _ _ _ q503 q9 (Int.negSucc 9999) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999) rfl
               have q505 := Oom.fuse_cancel _ _ _ _ _ _ q504 q11 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q506 := Oom.fuse_both _ _ _ _ _ _ q505 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q507 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996) (Int.ofNat 1)
               have q508 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999)
               have q509 := Oom.fuse_right _ _ _ _ _ _ q507 q242 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999) q508
               have q510 := Oom.fuse_cancel _ _ _ _ _ _ q509 q7 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q511 := Oom.fuse_both _ _ _ _ _ _ q510 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q512 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000)
                 (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
               have q513 := Oom.fuse_cancel _ _ _ _ _ _ q512 q242 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1)
                 (@Eq.refl ℤ (Int.ofNat 0))
               have q514 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
               have q515 := Oom.fuse_both _ _ _ _ _ _ q513 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q514
               have q516 := Oom.fuse_pos _ _ _ _ _ _ q515 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q258
               have q517 := Oom.fuse_pos _ _ _ _ _ _ q511 rfl rfl rfl true _ q516 q348
               have q518 := Oom.fuse_both _ _ _ _ _ _ q394 q7 (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995) rfl
               have q519 := Oom.fuse_cancel _ _ _ _ _ _ q518 q9 (Int.negSucc 1000000000000000000000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q520 := Oom.fuse_both _ _ _ _ _ _ q519 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q521 := Oom.fuse_pos _ _ _ _ _ _ q520 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q517 q364
               have q522 := Oom.fuse_pos _ _ _ _ _ _ q506 rfl rfl rfl true _ q521 q425
               have q523 := Oom.fuse_pos _ _ _ _ _ _ q502 rfl rfl rfl true _ q522 q441
               have q524 := Oom.fuse_pos _ _ _ _ _ _ q497 rfl rfl rfl true _ q523 q457
               have q525 := Oom.fuse_cancel _ _ _ _ _ _ q162 q165 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q526 := Oom.fuse_both _ _ _ _ _ _ q525 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q527 := Oom.fuse_neg _ _ _ _ _ _ q526 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q524
               have q528 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q175 q492 q527)
               have q529 := Oom.fuse_cancel _ _ _ _ _ _ q114 q15 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q530 := Oom.fuse_cancel _ _ _ _ _ _ q529 q165 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q531 := Oom.fuse_both _ _ _ _ _ _ q530 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q532 := Oom.fuse_pos _ _ _ _ _ _ q531 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q528
               have q533 := Oom.fuse_neg _ _ _ _ _ _ q168 rfl rfl rfl false false q532
               have q534 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q129 (Oom.dot (Int.ofNat 1) q165 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@Scale.P_eq c))) q533
               have q535 := Oom.fuse_pos _ _ _ _ _ _ q145 rfl rfl rfl true _ q161 (Oom.FM.Forward.toHolds _ _ q534)
               have q536 := Oom.fuse_neg _ _ _ _ _ _ q140 rfl rfl rfl false false q535
               have q537 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001) (Int.ofNat 1)
               have q538 := Oom.fuse_left _ _ _ _ _ _ q537 q7 (Int.ofNat 4) (Int.ofNat 4) rfl
               have q539 := Oom.fuse_left _ _ _ _ _ _ q538 q9 (Int.negSucc 9999) (Int.negSucc 9999) rfl
               have q540 := Oom.fuse_right _ _ _ _ _ _ q539 q11 (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999999) rfl
               have q541 := Oom.fuse_cancel _ _ _ _ _ _ q540 q13 (Int.negSucc 1000000000000000000) (Int.ofNat 1) rfl
               have q542 := Oom.fuse_both _ _ _ _ _ _ q541 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
               have q543 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000) (Int.ofNat 1)
               have q544 := Oom.fuse_left _ _ _ _ _ _ q543 q7 (Int.ofNat 4) (Int.ofNat 4) rfl
               have q545 := Oom.fuse_both _ _ _ _ _ _ q544 q9 (Int.negSucc 9999) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000001000000000000000000000000000000009999) rfl
               have q546 := Oom.fuse_cancel _ _ _ _ _ _ q545 q11 (Int.negSucc 1000000000000000000999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q547 := Oom.fuse_both _ _ _ _ _ _ q546 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
               have q548 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000010000) (Int.ofNat 1)
               have q549 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995)
               have q550 := Oom.fuse_both _ _ _ _ _ _ q548 q7 (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) q549
               have q551 := Oom.fuse_cancel _ _ _ _ _ _ q550 q9 (Int.negSucc 1000000000000000001000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q552 := Oom.fuse_both _ _ _ _ _ _ q551 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q553 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996) (Int.ofNat 1)
               have q554 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999)
               have q555 := Oom.fuse_right _ _ _ _ _ _ q553 q242 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                 (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999) q554
               have q556 := Oom.fuse_cancel _ _ _ _ _ _ q555 q7 (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q557 := Oom.fuse_both _ _ _ _ _ _ q556 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q558 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000)
                 (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
               have q559 := Oom.fuse_cancel _ _ _ _ _ _ q558 q242 (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1)
                 (@Eq.refl ℤ (Int.ofNat 0))
               have q560 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
               have q561 := Oom.fuse_both _ _ _ _ _ _ q559 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q560
               have q562 := Oom.fuse_pos _ _ _ _ _ _ q561 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q258
               have q563 := Oom.fuse_pos _ _ _ _ _ _ q557 rfl rfl rfl true _ q562 q348
               have q564 := Oom.fuse_pos _ _ _ _ _ _ q552 rfl rfl rfl true _ q563 q364
               have q565 := Oom.fuse_pos _ _ _ _ _ _ q547 rfl rfl rfl true _ q564 q425
               have q566 := Oom.fuse_pos _ _ _ _ _ _ q542 rfl rfl rfl true _ q565 q441
               have q567 := Oom.fuse_both _ _ _ _ _ _ q494 q13 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000) rfl
               have q568 := Oom.fuse_cancel _ _ _ _ _ _ q567 q15 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q569 := Oom.fuse_both _ _ _ _ _ _ q568 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q570 := Oom.fuse_pos _ _ _ _ _ _ q569 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q566 q457
               have q571 := Oom.fuse_cancel _ _ _ _ _ _ q123 q124 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q572 := Oom.fuse_both _ _ _ _ _ _ q571 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q573 := Oom.fuse_neg _ _ _ _ _ _ q572 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q570
               have q574 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q135 q536 q573)
               have q575 := Oom.fuse_cancel _ _ _ _ _ _ q116 q124 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q576 := Oom.fuse_both _ _ _ _ _ _ q575 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q577 := Oom.fuse_pos _ _ _ _ _ _ q576 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q574
               have q578 := Oom.fuse_neg _ _ _ _ _ _ q127 rfl rfl rfl false false q577
               have q579 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q97 (Oom.dot (Int.ofNat 1) q124 Oom.dotZ)))) _ q119 q578
               have q580 := Oom.fuse_pos _ _ _ _ _ _ q118 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q579)
               have q581 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ q90) _ (shield_eq 400) (@Eq.refl Bool true)
               have q582 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 400)
               have q583 := Oom.fuse_right _ _ _ _ _ _ q582 q7 (Int.ofNat 400) (Int.negSucc 0) rfl
               have q584 := Oom.fuse_left _ _ _ _ _ _ q583 q467 (Int.ofNat 400) (Int.ofNat 1) rfl
               have q585 := Oom.fuse_cancel _ _ _ _ _ _ q584 q96 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q586 := Oom.fuse_both _ _ _ _ _ _ q585 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q587 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.s_eq c))
               have q588 := Oom.fuse_right _ _ _ _ _ _ q6 q7 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q589 := Oom.fuse_left _ _ _ _ _ _ q588 q472 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q590 := Oom.fuse_cancel _ _ _ _ _ _ q589 q467 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q591 := Oom.fuse_both _ _ _ _ _ _ q590 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q592 := Oom.fuse_cancel _ _ _ _ _ _ q27 q7 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q593 := Oom.fuse_cancel _ _ _ _ _ _ q592 q472 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q594 := Oom.fuse_both _ _ _ _ _ _ q593 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q595 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q472 (Oom.dot (Int.ofNat 1) q7 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.S)))
               have q596 := Oom.fuse_pos _ _ _ _ _ _ q594 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q595
               have q597 := Oom.fuse_neg _ _ _ _ _ _ q591 rfl rfl rfl false false q596
               have q598 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q467 (Oom.dot (Int.ofNat 1) q472 Oom.dotZ)))) _ q587 q597
               have q599 := Oom.fuse_cancel _ _ _ _ _ _ q592 q467 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q600 := Oom.fuse_both _ _ _ _ _ _ q599 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q601 := Oom.fuse_pos _ _ _ _ _ _ q600 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q598)
               have q602 := Oom.fuse_neg _ _ _ _ _ _ q586 rfl rfl rfl false false q601
               have q603 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 400) (Int.ofNat 1)
               have q604 := Oom.fuse_right _ _ _ _ _ _ q603 q242 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                 (Int.negSucc 399999999999999999999999999999999999999999999999999999999999999999999999999) rfl
               have q605 := Oom.fuse_cancel _ _ _ _ _ _ q604 q7 (Int.negSucc 399) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q606 := Oom.fuse_both _ _ _ _ _ _ q605 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q607 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 400000000000000000000000000000000000000000000000000000000000000000000000000)
                 (Int.ofNat 400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
               have q608 := Oom.fuse_cancel _ _ _ _ _ _ q607 q242 (Int.negSucc 399999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q609 := @Eq.refl ℤ (Int.negSucc 400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
               have q610 := Oom.fuse_both _ _ _ _ _ _ q608 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q609
               have q611 := Oom.fuse_pos _ _ _ _ _ _ q610 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q258
               have q612 := Oom.fuse_pos _ _ _ _ _ _ q606 rfl rfl rfl true _ q611 q348
               have q613 := Oom.fuse_right _ _ _ _ _ _ q6 q7 (Int.ofNat 400) (Int.negSucc 399) rfl
               have q614 := Oom.fuse_cancel _ _ _ _ _ _ q613 q96 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q615 := Oom.fuse_both _ _ _ _ _ _ q614 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
               have q616 := Oom.fuse_neg _ _ _ _ _ _ q615 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q612
               let q617 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q96 Oom.dotZ)
               have q618 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q96 (Oom.dot (Int.ofNat 400) q467 Oom.dotZ)))) (Oom.Miss false q617) _ q581 q602 q616
               have q619 := Oom.fuse_pos _ _ _ _ _ _ q112 rfl rfl rfl true _ q580 (Oom.FM.Forward.toHolds _ _ q618)
               have q620 := Oom.fuse_neg _ _ _ _ _ _ q105 rfl rfl rfl false false q619
               have q621 := Oom.fuse_left _ _ _ _ _ _ q537 q7 (Int.negSucc 395) (Int.negSucc 395) rfl
               have q622 := Oom.fuse_left _ _ _ _ _ _ q621 q9 (Int.negSucc 9999) (Int.negSucc 9999) rfl
               have q623 := Oom.fuse_right _ _ _ _ _ _ q622 q11 (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999999) rfl
               have q624 := Oom.fuse_cancel _ _ _ _ _ _ q623 q13 (Int.negSucc 1000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q625 := Oom.fuse_both _ _ _ _ _ _ q624 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
               have q626 := Oom.fuse_left _ _ _ _ _ _ q543 q7 (Int.negSucc 395) (Int.negSucc 395) rfl
               have q627 := Oom.fuse_both _ _ _ _ _ _ q626 q9 (Int.negSucc 9999) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000001000000000000000000000000000000009999) rfl
               have q628 := Oom.fuse_cancel _ _ _ _ _ _ q627 q11 (Int.negSucc 1000000000000000000999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q629 := Oom.fuse_both _ _ _ _ _ _ q628 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q630 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000010000000000000000000396) (Int.ofNat 1)
               have q631 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000010000000000000000000395999999999999999999999999999999999999999999999999999999999999999999999999)
               have q632 := Oom.fuse_right _ _ _ _ _ _ q630 q242 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                 (Int.negSucc 1000000000000000001000000000000000000000000000000010000000000000000000395999999999999999999999999999999999999999999999999999999999999999999999999) q631
               have q633 := Oom.fuse_cancel _ _ _ _ _ _ q632 q7 (Int.negSucc 1000000000000000001000000000000000000000000000000010000000000000000000395) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q634 := Oom.fuse_both _ _ _ _ _ _ q633 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q635 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000010000000000000000000396000000000000000000000000000000000000000000000000000000000000000000000000)
                 (Int.ofNat 1000000000000000001000000000000000000000000000000010000000000000000000396000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
               have q636 := Oom.fuse_cancel _ _ _ _ _ _ q635 q242 (Int.negSucc 1000000000000000001000000000000000000000000000000010000000000000000000395999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1)
                 (@Eq.refl ℤ (Int.ofNat 0))
               have q637 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000010000000000000000000396000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
               have q638 := Oom.fuse_both _ _ _ _ _ _ q636 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q637
               have q639 := Oom.fuse_pos _ _ _ _ _ _ q638 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q258
               have q640 := Oom.fuse_pos _ _ _ _ _ _ q634 rfl rfl rfl true _ q639 q348
               have q641 := Oom.fuse_both _ _ _ _ _ _ q548 q7 (Int.negSucc 395) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000001000000000000000000000000000000010000000000000000000395) rfl
               have q642 := Oom.fuse_cancel _ _ _ _ _ _ q641 q9 (Int.negSucc 1000000000000000001000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q643 := Oom.fuse_both _ _ _ _ _ _ q642 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q644 := Oom.fuse_pos _ _ _ _ _ _ q643 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q640 q364
               have q645 := Oom.fuse_pos _ _ _ _ _ _ q629 rfl rfl rfl true _ q644 q425
               have q646 := Oom.fuse_pos _ _ _ _ _ _ q625 rfl rfl rfl true _ q645 q441
               have q647 := Oom.fuse_both _ _ _ _ _ _ q48 q13 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000) rfl
               have q648 := Oom.fuse_cancel _ _ _ _ _ _ q647 q15 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q649 := Oom.fuse_both _ _ _ _ _ _ q648 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q650 := Oom.fuse_pos _ _ _ _ _ _ q649 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q646 q457
               have q651 := Oom.fuse_cancel _ _ _ _ _ _ q89 q91 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q652 := Oom.fuse_both _ _ _ _ _ _ q651 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q653 := Oom.fuse_neg _ _ _ _ _ _ q652 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q650
               have q654 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q101 q620 q653)
               have q655 := Oom.fuse_cancel _ _ _ _ _ _ q85 q91 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q656 := Oom.fuse_both _ _ _ _ _ _ q655 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q657 := Oom.fuse_pos _ _ _ _ _ _ q656 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q654
               have q658 := Oom.fuse_neg _ _ _ _ _ _ q94 rfl rfl rfl false false q657
               have q659 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q68 (Oom.dot (Int.ofNat 1) q91 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) q658
               have q660 := Oom.fuse_pos _ _ _ _ _ _ q87 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q659)
               let q662 := Oom.L (2 ^ c.dH)
               have q664 := fun (q661 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q67 (Oom.dot (Int.negSucc 0) q662 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.H_eq c)))
                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q662 q67 _ _ rfl) q661)
               have q665 := Oom.fuse_right _ _ _ _ _ _ q6 q11 (Int.negSucc 9) (Int.ofNat 10) rfl
               have q666 := Oom.fuse_left _ _ _ _ _ _ q665 q662 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q667 := Oom.fuse_cancel _ _ _ _ _ _ q666 q67 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q668 := Oom.fuse_both _ _ _ _ _ _ q667 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               let q670 := Oom.V c.dH
               let q671 := Oom.V (10 * c.dJ)
               have q673 := fun (q669 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q670 (Oom.dot (Int.negSucc 0) q671 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.dH_eq c)))
                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q671 q670 _ _ rfl) q669)
               have q674 := Oom.fuse_cancel _ _ _ _ _ _ q27 q11 (Int.ofNat 10) (Int.negSucc 9) rfl
               have q675 := Oom.fuse_cancel _ _ _ _ _ _ q674 q671 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q676 := Oom.fuse_both _ _ _ _ _ _ q675 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q677 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ (10 * c.dJ)) _ (@Eq.refl ℕ 10)
               have q678 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q671 (Oom.dot (Int.negSucc 9) q11 Oom.dotZ))) q677
               have q679 := Oom.fuse_pos _ _ _ _ _ _ q676 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q678
               have q680 := Oom.fuse_left _ _ _ _ _ _ q665 q671 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q681 := Oom.fuse_cancel _ _ _ _ _ _ q680 q670 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q682 := Oom.fuse_both _ _ _ _ _ _ q681 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q683 := Oom.fuse_neg _ _ _ _ _ _ q682 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q679
               have q684 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q673 q683)
               have q685 := Oom.fuse_cancel _ _ _ _ _ _ q674 q670 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q686 := Oom.fuse_both _ _ _ _ _ _ q685 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q687 := Oom.fuse_pos _ _ _ _ _ _ q686 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q684
               have q688 := Oom.fuse_left _ _ _ _ _ _ q665 q670 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q689 := Oom.fuse_cancel _ _ _ _ _ _ q688 q662 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q690 := Oom.fuse_both _ _ _ _ _ _ q689 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q691 := Oom.fuse_neg _ _ _ _ _ _ q690 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q687
               have q692 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q662 (Oom.dot (Int.negSucc 0) q670 Oom.dotZ)))) _ (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dH))) q691
               have q693 := Oom.fuse_cancel _ _ _ _ _ _ q674 q662 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q694 := Oom.fuse_both _ _ _ _ _ _ q693 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q695 := Oom.fuse_pos _ _ _ _ _ _ q694 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q692)
               have q696 := Oom.fuse_neg _ _ _ _ _ _ q668 rfl rfl rfl false false q695
               have q697 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q664 q696)
               have q698 := Oom.fuse_pos _ _ _ _ _ _ q83 rfl rfl rfl true _ q660 q697
               have q699 := Oom.fuse_neg _ _ _ _ _ _ q77 rfl rfl rfl false false q698
               have q700 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990) (Int.ofNat 1)
               have q701 := Oom.fuse_left _ _ _ _ _ _ q700 q7 (Int.negSucc 395) (Int.negSucc 395) rfl
               have q702 := Oom.fuse_both _ _ _ _ _ _ q701 q9 (Int.negSucc 9999) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999990000000000000009999) rfl
               have q703 := Oom.fuse_cancel _ _ _ _ _ _ q702 q11 (Int.negSucc 1000000000000000000999999999999999989) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q704 := Oom.fuse_both _ _ _ _ _ _ q703 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
               have q705 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990000000000000010000) (Int.ofNat 1)
               have q706 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999990000000000000010000000000000000000395)
               have q707 := Oom.fuse_both _ _ _ _ _ _ q705 q7 (Int.negSucc 395) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999990000000000000010000000000000000000395) q706
               have q708 := Oom.fuse_cancel _ _ _ _ _ _ q707 q9 (Int.negSucc 1000000000000000000999999999999999990000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q709 := Oom.fuse_both _ _ _ _ _ _ q708 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q710 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990000000000000010000000000000000000396) (Int.ofNat 1)
               have q711 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999990000000000000010000000000000000000395999999999999999999999999999999999999999999999999999999999999999999999999)
               have q712 := Oom.fuse_right _ _ _ _ _ _ q710 q242 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                 (Int.negSucc 1000000000000000000999999999999999990000000000000010000000000000000000395999999999999999999999999999999999999999999999999999999999999999999999999) q711
               have q713 := Oom.fuse_cancel _ _ _ _ _ _ q712 q7 (Int.negSucc 1000000000000000000999999999999999990000000000000010000000000000000000395) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q714 := Oom.fuse_both _ _ _ _ _ _ q713 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q715 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990000000000000010000000000000000000396000000000000000000000000000000000000000000000000000000000000000000000000)
                 (Int.ofNat 1000000000000000000999999999999999990000000000000010000000000000000000396000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
               have q716 := Oom.fuse_cancel _ _ _ _ _ _ q715 q242 (Int.negSucc 1000000000000000000999999999999999990000000000000010000000000000000000395999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1)
                 (@Eq.refl ℤ (Int.ofNat 0))
               have q717 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999990000000000000010000000000000000000396000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
               have q718 := Oom.fuse_both _ _ _ _ _ _ q716 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q717
               have q719 := Oom.fuse_pos _ _ _ _ _ _ q718 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q258
               have q720 := Oom.fuse_pos _ _ _ _ _ _ q714 rfl rfl rfl true _ q719 q348
               have q721 := Oom.fuse_pos _ _ _ _ _ _ q709 rfl rfl rfl true _ q720 q364
               have q722 := Oom.fuse_pos _ _ _ _ _ _ q704 rfl rfl rfl true _ q721 q425
               have q723 := Oom.fuse_both _ _ _ _ _ _ q622 q11 (Int.ofNat 10) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999989) rfl
               have q724 := Oom.fuse_cancel _ _ _ _ _ _ q723 q13 (Int.negSucc 1000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q725 := Oom.fuse_both _ _ _ _ _ _ q724 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q726 := Oom.fuse_pos _ _ _ _ _ _ q725 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q722 q441
               have q727 := Oom.fuse_both _ _ _ _ _ _ q49 q13 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000) rfl
               have q728 := Oom.fuse_cancel _ _ _ _ _ _ q727 q15 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q729 := Oom.fuse_both _ _ _ _ _ _ q728 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q730 := Oom.fuse_pos _ _ _ _ _ _ q729 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q726 q457
               have q731 := Oom.fuse_cancel _ _ _ _ _ _ q16 q66 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q732 := Oom.fuse_both _ _ _ _ _ _ q731 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q733 := Oom.fuse_neg _ _ _ _ _ _ q732 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q730
               have q734 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q73 q699 q733)
               have q735 := Oom.fuse_cancel _ _ _ _ _ _ q32 q66 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q736 := Oom.fuse_both _ _ _ _ _ _ q735 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q737 := Oom.fuse_pos _ _ _ _ _ _ q736 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q734
               have q738 := Oom.fuse_left _ _ _ _ _ _ q16 q66 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q739 := Oom.fuse_cancel _ _ _ _ _ _ q738 q58 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q740 := Oom.fuse_both _ _ _ _ _ _ q739 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q741 := Oom.fuse_neg _ _ _ _ _ _ q740 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q737
               have q742 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q58 (Oom.dot (Int.ofNat 1) q66 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q64) q741
               have q743 := Oom.fuse_cancel _ _ _ _ _ _ q32 q58 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q744 := Oom.fuse_both _ _ _ _ _ _ q743 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q745 := Oom.fuse_pos _ _ _ _ _ _ q744 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q742)
               have q746 := Oom.fuse_neg _ _ _ _ _ _ q63 rfl rfl rfl false false q745
               have q749 := fun (q747 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q17 (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (@Format.started c f) (@Oom.Order.restore _ _ _ _
                 (@Oom.Order.step _ _ _ q17 _ _ rfl) q747)
               have q750 := Oom.fuse_left _ _ _ _ _ _ q6 (Oom.L 1) (Int.negSucc 0) (Int.negSucc 0) rfl
               have q751 := Oom.fuse_cancel _ _ _ _ _ _ q750 q17 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q752 := Oom.fuse_both _ _ _ _ _ _ q751 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q753 := Oom.fuse_cancel _ _ _ _ _ _ q27 (Oom.L 1) (Int.negSucc 0) (Int.ofNat 1) rfl
               have q754 := Oom.fuse_both _ _ _ _ _ _ q753 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q755 := Oom.fuse_pos _ _ _ _ _ _ q754 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 1 rfl 0 (@Eq.refl Bool true)))
               have q756 := Oom.fuse_neg _ _ _ _ _ _ q752 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q755
               have q757 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q749 q756)
               have q758 := Oom.fuse_cancel _ _ _ _ _ _ q51 q17 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q759 := Oom.fuse_both _ _ _ _ _ _ q758 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q760 := Oom.fuse_pos _ _ _ _ _ _ q759 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q730 q757
               have q761 := Oom.fuse_cancel _ _ _ _ _ _ q18 q61 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q762 := Oom.fuse_both _ _ _ _ _ _ q761 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q763 := Oom.fuse_neg _ _ _ _ _ _ q762 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q760
               have q764 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q61 (Oom.dot (Int.ofNat 1) q17 (Oom.dot (Int.ofNat 1) q58 Oom.dotZ))))) (Oom.Miss false (Oom.dot
                 (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q61 Oom.dotZ))) _ (And.left q57) q746 q763
               have q765 := Oom.fuse_cancel _ _ _ _ _ _ q33 q61 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q766 := Oom.fuse_both _ _ _ _ _ _ q765 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q767 := Oom.fuse_pos _ _ _ _ _ _ q766 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q764)
               have q768 := Oom.fuse_left _ _ _ _ _ _ q18 q61 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q769 := Oom.fuse_cancel _ _ _ _ _ _ q768 q39 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q770 := Oom.fuse_both _ _ _ _ _ _ q769 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q771 := Oom.fuse_neg _ _ _ _ _ _ q770 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q767
               have q772 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q39 (Oom.dot (Int.ofNat 1) q61 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (@Format.bases c f)) q771
               have q773 := Oom.fuse_cancel _ _ _ _ _ _ q33 q39 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q774 := Oom.fuse_both _ _ _ _ _ _ q773 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q775 := Oom.fuse_pos _ _ _ _ _ _ q774 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q772)
               have q776 := Oom.fuse_pos _ _ _ _ _ _ q56 rfl rfl rfl true _ q775 (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_leRow q21 _ (@hosts c f t)))
               have q777 := Oom.fuse_neg _ _ _ _ _ _ q46 rfl rfl rfl false false q776
               have q778 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001) (Int.ofNat 2)
               have q779 := Oom.fuse_left _ _ _ _ _ _ q778 q7 (Int.negSucc 395) (Int.negSucc 197) rfl
               have q780 := Oom.fuse_left _ _ _ _ _ _ q779 q9 (Int.negSucc 9999) (Int.negSucc 4999) rfl
               have q781 := Oom.fuse_both _ _ _ _ _ _ q780 q11 (Int.ofNat 10) (Int.negSucc 999999999999999999) (Int.negSucc 500000000000000000499999999999999994) rfl
               have q782 := Oom.fuse_cancel _ _ _ _ _ _ q781 q13 (Int.negSucc 1000000000000000000) (Int.ofNat 1) rfl
               have q783 := Oom.fuse_both _ _ _ _ _ _ q782 Oom.dotU (Int.negSucc 19) (Int.ofNat 0) (Int.negSucc 9) rfl
               have q784 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 500000000000000000499999999999999995) (Int.ofNat 2)
               have q785 := Oom.fuse_left _ _ _ _ _ _ q784 q7 (Int.negSucc 197) (Int.negSucc 98) rfl
               have q786 := Oom.fuse_both _ _ _ _ _ _ q785 q9 (Int.negSucc 4999) (Int.negSucc 999999999999999999) (Int.negSucc 250000000000000000249999999999999997500000000000002499) rfl
               have q787 := Oom.fuse_cancel _ _ _ _ _ _ q786 q11 (Int.negSucc 500000000000000000499999999999999994) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q788 := Oom.fuse_both _ _ _ _ _ _ q787 Oom.dotU (Int.negSucc 9) (Int.ofNat 0) (Int.negSucc 4) rfl
               have q789 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 250000000000000000249999999999999997500000000000002500) (Int.ofNat 1)
               have q790 := @Eq.refl ℤ (Int.negSucc 250000000000000000249999999999999997500000000000002500000000000000000098)
               have q791 := Oom.fuse_both _ _ _ _ _ _ q789 q7 (Int.negSucc 98) (Int.negSucc 999999999999999999) (Int.negSucc 250000000000000000249999999999999997500000000000002500000000000000000098) q790
               have q792 := Oom.fuse_cancel _ _ _ _ _ _ q791 q9 (Int.negSucc 250000000000000000249999999999999997500000000000002499) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q793 := Oom.fuse_both _ _ _ _ _ _ q792 Oom.dotU (Int.negSucc 4) (Int.ofNat 0) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
               have q794 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 250000000000000000249999999999999997500000000000002500000000000000000099) (Int.ofNat 5)
               have q795 := @Eq.refl ℤ (Int.negSucc 250000000000000000249999999999999997500000000000002500000000000000000098999999999999999999999999999999999999999999999999999999999999999999999999)
               have q796 := Oom.fuse_right _ _ _ _ _ _ q794 q242 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                 (Int.negSucc 50000000000000000049999999999999999500000000000000500000000000000000019799999999999999999999999999999999999999999999999999999999999999999999999) q795
               have q797 := Oom.fuse_cancel _ _ _ _ _ _ q796 q7 (Int.negSucc 250000000000000000249999999999999997500000000000002500000000000000000098) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q798 := Oom.fuse_both _ _ _ _ _ _ q797 Oom.dotU (Int.negSucc 4) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 4))
               have q799 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 50000000000000000049999999999999999500000000000000500000000000000000019800000000000000000000000000000000000000000000000000000000000000000000000)
                 (Int.ofNat 50000000000000000049999999999999999500000000000000500000000000000000019800000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
               have q800 := Oom.fuse_cancel _ _ _ _ _ _ q799 q242 (Int.negSucc 50000000000000000049999999999999999500000000000000500000000000000000019799999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1)
                 (@Eq.refl ℤ (Int.ofNat 0))
               have q801 := @Eq.refl ℤ (Int.negSucc 50000000000000000049999999999999999500000000000000500000000000000000019800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
               have q802 := Oom.fuse_both _ _ _ _ _ _ q800 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q801
               have q803 := Oom.fuse_pos _ _ _ _ _ _ q802 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q258
               have q804 := Oom.fuse_pos _ _ _ _ _ _ q798 rfl rfl rfl true _ q803 q348
               have q805 := Oom.fuse_pos _ _ _ _ _ _ q793 rfl rfl rfl true _ q804 q364
               have q806 := Oom.fuse_pos _ _ _ _ _ _ q788 rfl rfl rfl true _ q805 q425
               have q807 := Oom.fuse_pos _ _ _ _ _ _ q783 rfl rfl rfl true _ q806 q441
               have q808 := Oom.fuse_both _ _ _ _ _ _ q728 Oom.dotU (Int.negSucc 19) (Int.ofNat 0) (Int.negSucc 19) rfl
               have q809 := Oom.fuse_pos _ _ _ _ _ _ q808 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q807 q457
               have q810 := Oom.fuse_both _ _ _ _ _ _ q758 Oom.dotU (Int.negSucc 19) (Int.ofNat 0) (Int.negSucc 19) rfl
               have q811 := Oom.fuse_pos _ _ _ _ _ _ q810 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q809 q757
               have q814 := fun (q812 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q19 (Oom.dot (Int.negSucc 0) (Oom.L (shield 1000000)) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (@ample c f t)
                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q19 _ _ rfl) q812)
               have q815 := Oom.fuse_cancel _ _ _ _ _ _ q27 (Oom.L (shield 1000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
               have q816 := Oom.fuse_both _ _ _ _ _ _ q815 Oom.dotU (Int.ofNat 19) (Int.negSucc 18) (Int.ofNat 0) rfl
               have q817 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 18) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 1000000)) Oom.dotZ)) (Oom.Laws.L_num_lo _ _ (shield_eq 1000000) 19 rfl)
               have q818 := Oom.fuse_pos _ _ _ _ _ _ q816 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q817
               have q819 := Oom.fuse_left _ _ _ _ _ _ q6 (Oom.L (shield 1000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
               have q820 := Oom.fuse_cancel _ _ _ _ _ _ q819 q19 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q821 := Oom.fuse_both _ _ _ _ _ _ q820 Oom.dotU (Int.ofNat 0) (Int.negSucc 18) (Int.ofNat 19) (@Eq.refl ℤ (Int.ofNat 19))
               have q822 := Oom.fuse_neg _ _ _ _ _ _ q821 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q818
               have q823 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q814 q822)
               have q824 := Oom.fuse_both _ _ _ _ _ _ q53 Oom.dotU (Int.negSucc 0) (Int.negSucc 18) (Int.negSucc 19) rfl
               have q825 := Oom.fuse_pos _ _ _ _ _ _ q824 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q811 q823
               have q826 := Oom.fuse_cancel _ _ _ _ _ _ q20 q22 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q827 := Oom.fuse_both _ _ _ _ _ _ q826 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q828 := Oom.fuse_neg _ _ _ _ _ _ q827 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q825
               have q829 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q42 q777 q828)
               have q830 := Oom.fuse_pos _ _ _ _ _ _ q36 rfl rfl rfl true _ Oom.miss_zero q829
               have q831 := Oom.fuse_neg _ _ _ _ _ _ q26 rfl rfl rfl false false q830
               have q832 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 99)
               have q833 := Oom.fuse_cancel _ _ _ _ _ _ q832 q7 (Int.ofNat 396) (Int.negSucc 395) rfl
               have q834 := Oom.fuse_cancel _ _ _ _ _ _ q833 q9 (Int.ofNat 10000) (Int.negSucc 9999) rfl
               have q835 := Oom.fuse_cancel _ _ _ _ _ _ q834 q11 (Int.negSucc 9) (Int.ofNat 10) rfl
               have q836 := Oom.fuse_cancel _ _ _ _ _ _ q835 q13 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q837 := Oom.fuse_cancel _ _ _ _ _ _ q836 q15 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q838 := Oom.fuse_cancel _ _ _ _ _ _ q837 q17 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q839 := Oom.fuse_both _ _ _ _ _ _ q838 q19 (Int.ofNat 1) (Int.negSucc 99) (Int.negSucc 0) rfl
               have q840 := Oom.fuse_cancel _ _ _ _ _ _ q839 q24 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q841 := Oom.fuse_both _ _ _ _ _ _ q840 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q842 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 19)
               have q843 := Oom.fuse_cancel _ _ _ _ _ _ q842 q19 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q844 := Oom.fuse_both _ _ _ _ _ _ q843 Oom.dotU (Int.ofNat 0) (Int.negSucc 18) (Int.negSucc 0) rfl
               have q845 := Oom.fuse_pos _ _ _ _ _ _ q844 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q823
               let q847 := Oom.L q5
               have q850 := Oom.fuse_right _ _ _ _ _ _ q6 q7 (Int.negSucc 395) (Int.ofNat 396) rfl
               have q851 := Oom.fuse_right _ _ _ _ _ _ q850 q9 (Int.negSucc 9999) (Int.ofNat 10000) rfl
               have q852 := Oom.fuse_right _ _ _ _ _ _ q851 q11 (Int.ofNat 10) (Int.negSucc 9) rfl
               have q853 := Oom.fuse_right _ _ _ _ _ _ q852 q13 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
               have q854 := Oom.fuse_right _ _ _ _ _ _ q853 q15 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q855 := Oom.fuse_right _ _ _ _ _ _ q854 q17 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q856 := Oom.fuse_right _ _ _ _ _ _ q855 q19 (Int.negSucc 99) (Int.ofNat 100) rfl
               have q857 := Oom.fuse_left _ _ _ _ _ _ q856 q847 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q858 := Oom.fuse_cancel _ _ _ _ _ _ q857 q24 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q859 := Oom.fuse_both _ _ _ _ _ _ q858 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q860 := Oom.fuse_cancel _ _ _ _ _ _ q27 q7 (Int.ofNat 396) (Int.negSucc 395) rfl
               have q861 := Oom.fuse_cancel _ _ _ _ _ _ q860 q9 (Int.ofNat 10000) (Int.negSucc 9999) rfl
               have q862 := Oom.fuse_cancel _ _ _ _ _ _ q861 q11 (Int.negSucc 9) (Int.ofNat 10) rfl
               have q863 := Oom.fuse_cancel _ _ _ _ _ _ q862 q13 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q864 := Oom.fuse_cancel _ _ _ _ _ _ q863 q15 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q865 := Oom.fuse_cancel _ _ _ _ _ _ q864 q17 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q866 := Oom.fuse_cancel _ _ _ _ _ _ q865 q19 (Int.ofNat 100) (Int.negSucc 99) rfl
               have q867 := Oom.fuse_cancel _ _ _ _ _ _ q866 q847 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q868 := Oom.fuse_both _ _ _ _ _ _ q867 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q869 := Oom.fuse_left _ _ _ _ _ _ q854 q58 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q870 := Oom.fuse_right _ _ _ _ _ _ q869 q17 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
               have q871 := Oom.fuse_right _ _ _ _ _ _ q870 q19 (Int.negSucc 99) (Int.ofNat 100) (@Eq.refl ℤ (Int.ofNat 100))
               let q872 := Oom.L q3
               have q873 := Oom.fuse_left _ _ _ _ _ _ q871 q872 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q874 := Oom.fuse_cancel _ _ _ _ _ _ q873 q847 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q875 := Oom.fuse_both _ _ _ _ _ _ q874 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q876 := Oom.fuse_left _ _ _ _ _ _ q27 q7 (Int.ofNat 396) (Int.ofNat 396) rfl
               have q877 := Oom.fuse_left _ _ _ _ _ _ q876 q9 (Int.ofNat 10000) (Int.ofNat 10000) rfl
               have q878 := Oom.fuse_left _ _ _ _ _ _ q877 q11 (Int.negSucc 9) (Int.negSucc 9) rfl
               have q879 := Oom.fuse_left _ _ _ _ _ _ q878 q13 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
               have q880 := Oom.fuse_left _ _ _ _ _ _ q879 q15 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q881 := Oom.fuse_left _ _ _ _ _ _ q880 q58 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q882 := Oom.fuse_cancel _ _ _ _ _ _ q881 q17 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q883 := Oom.fuse_cancel _ _ _ _ _ _ q882 q19 (Int.ofNat 100) (Int.negSucc 99) rfl
               have q884 := Oom.fuse_cancel _ _ _ _ _ _ q883 q872 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q885 := Oom.fuse_both _ _ _ _ _ _ q884 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q887 := Oom.eq_le _ q4 (@Eq.refl ℕ (Scale.graphExp c / c.H))
               have q889 := fun (q886 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q58 q70))) => Oom.Laws.L_leRow _ _ q887 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q66 q58 _ q70 rfl) q886)
               have q892 := Oom.binary_num _ _ (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true)
               have q893 := Oom.binary_eq _ _ (Scale.T_eq c) (Binary.pow c.dT q892)
               have q894 := Oom.binary_eq _ _ (Scale.p_eq c) (Binary.pow c.dp q892)
               have q895 := Oom.binary_eq _ _ (Scale.h_eq c) (Binary.pow (shield 10000) q894)
               have q896 := Oom.binary_eq _ _ (Scale.s_eq c) (Binary.pow c.S q892)
               have q897 := Binary.div (Binary.mul (Binary.pow c.h q892) q895) (Binary.pow 4 q896)
               have q898 := Binary.mul q893 (Oom.binary_eq _ _ (Scale.P_eq c) q897)
               have q899 := Binary.mul (Oom.binary_eq _ _ (Scale.E_eq c) q898) (Binary.pow (shield 400) q896)
               have q900 := Oom.binary_eq _ _ (Scale.H_eq c) (Binary.pow c.dH q892)
               have q902 := fun (q890 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q66 (Oom.dot (Int.ofNat 1) q67 (Oom.dot (Int.negSucc 0) q68 Oom.dotZ))))) (q891 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
                 (Oom.dot (Int.negSucc 0) q67 Oom.dotZ))) => Oom.Laws.L_div_exact _ _ _ rfl (Oom.binary_eq (Scale.graphExp c) _ rfl q899) q900 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q66 _ _ _
                 (@Oom.Order.step _ _ q68 q67 _ _ rfl) rfl) q890) q891
               have q903 := Oom.fuse_left _ _ _ _ _ _ q854 q68 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q904 := Oom.fuse_left _ _ _ _ _ _ q903 q67 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
               have q905 := Oom.fuse_cancel _ _ _ _ _ _ q904 q66 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q906 := Oom.fuse_both _ _ _ _ _ _ q905 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q907 := Oom.fuse_cancel _ _ _ _ _ _ q877 q11 (Int.negSucc 9) (Int.ofNat 10) rfl
               have q908 := Oom.fuse_left _ _ _ _ _ _ q907 q13 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
               have q909 := Oom.fuse_left _ _ _ _ _ _ q908 q15 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
               have q910 := Oom.fuse_left _ _ _ _ _ _ q909 q68 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q911 := Oom.fuse_cancel _ _ _ _ _ _ q910 q67 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q912 := Oom.fuse_both _ _ _ _ _ _ q911 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q913 := Oom.fuse_cancel _ _ _ _ _ _ q861 q13 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q914 := Oom.fuse_cancel _ _ _ _ _ _ q913 q15 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q915 := Oom.fuse_cancel _ _ _ _ _ _ q914 q68 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q916 := Oom.fuse_both _ _ _ _ _ _ q915 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q919 := fun (q917 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q68 q99))) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q91 q68 _ q99 rfl) q917)
               have q920 := Oom.fuse_right _ _ _ _ _ _ q851 q13 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q921 := Oom.fuse_right _ _ _ _ _ _ q920 q15 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
               have q922 := Oom.fuse_left _ _ _ _ _ _ q921 q91 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q923 := Oom.fuse_cancel _ _ _ _ _ _ q922 q68 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q924 := Oom.fuse_both _ _ _ _ _ _ q923 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q929 := fun (q925 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q91 (Oom.dot (Int.negSucc 0) q96 (Oom.dot (Int.negSucc 0) q97 Oom.dotZ))))) (q926 : Oom.Miss false (Oom.dot
                 (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q97 Oom.dotZ))) (q927 : Oom.Miss false q617) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q91 _ _ _
                 (@Oom.Order.step _ _ q97 q96 _ _ rfl) rfl) q925) q926 q927
               have q930 := Oom.fuse_left _ _ _ _ _ _ q921 q97 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q931 := Oom.fuse_left _ _ _ _ _ _ q930 q96 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q932 := Oom.fuse_cancel _ _ _ _ _ _ q931 q91 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q933 := Oom.fuse_both _ _ _ _ _ _ q932 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q934 := Oom.fuse_both _ _ _ _ _ _ q27 q7 (Int.ofNat 396) (Int.negSucc 399) (Int.negSucc 3) rfl
               have q935 := Oom.fuse_left _ _ _ _ _ _ q934 q9 (Int.ofNat 10000) (Int.ofNat 10000) rfl
               have q936 := Oom.fuse_left _ _ _ _ _ _ q935 q13 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q937 := Oom.fuse_left _ _ _ _ _ _ q936 q15 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
               have q938 := Oom.fuse_left _ _ _ _ _ _ q937 q97 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q939 := Oom.fuse_cancel _ _ _ _ _ _ q938 q96 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q940 := Oom.fuse_both _ _ _ _ _ _ q939 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q941 := Oom.fuse_cancel _ _ _ _ _ _ q27 q7 (Int.negSucc 3) (Int.ofNat 4) rfl
               have q942 := Oom.fuse_cancel _ _ _ _ _ _ q941 q9 (Int.ofNat 10000) (Int.negSucc 9999) rfl
               have q943 := Oom.fuse_cancel _ _ _ _ _ _ q942 q13 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q944 := Oom.fuse_cancel _ _ _ _ _ _ q943 q15 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q945 := Oom.fuse_cancel _ _ _ _ _ _ q944 q97 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q946 := Oom.fuse_both _ _ _ _ _ _ q945 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q949 := fun (q947 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q97 q132))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.E_eq c))) (@Oom.Order.restore _ _ _ _
                 (@Oom.Order.step _ _ q124 q97 _ q132 rfl) q947)
               have q950 := Oom.fuse_right _ _ _ _ _ _ q6 q7 (Int.ofNat 4) (Int.negSucc 3) rfl
               have q951 := Oom.fuse_right _ _ _ _ _ _ q950 q9 (Int.negSucc 9999) (Int.ofNat 10000) rfl
               have q952 := Oom.fuse_right _ _ _ _ _ _ q951 q13 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q953 := Oom.fuse_right _ _ _ _ _ _ q952 q15 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
               have q954 := Oom.fuse_left _ _ _ _ _ _ q953 q124 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q955 := Oom.fuse_cancel _ _ _ _ _ _ q954 q97 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q956 := Oom.fuse_both _ _ _ _ _ _ q955 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q961 := fun (q957 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q124 (Oom.dot (Int.negSucc 0) q129 (Oom.dot (Int.negSucc 0) q130 Oom.dotZ))))) (q958 : Oom.Miss false (Oom.dot
                 (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q130 Oom.dotZ))) (q959 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q129 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl
                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q124 _ _ _ (@Oom.Order.step _ _ q130 q129 _ _ rfl) rfl) q957) q958 q959
               have q962 := Oom.fuse_left _ _ _ _ _ _ q952 q130 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q963 := Oom.fuse_right _ _ _ _ _ _ q962 q15 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
               have q964 := Oom.fuse_left _ _ _ _ _ _ q963 q129 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q965 := Oom.fuse_cancel _ _ _ _ _ _ q964 q124 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q966 := Oom.fuse_both _ _ _ _ _ _ q965 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q967 := Oom.fuse_left _ _ _ _ _ _ q942 q13 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q968 := Oom.fuse_left _ _ _ _ _ _ q967 q130 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q969 := Oom.fuse_cancel _ _ _ _ _ _ q968 q15 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q970 := Oom.fuse_cancel _ _ _ _ _ _ q969 q129 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q971 := Oom.fuse_both _ _ _ _ _ _ q970 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q974 := fun (q972 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q130 (Oom.dot (Int.negSucc 0) q148 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.T_eq c)))
                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q148 q130 _ _ rfl) q972)
               have q975 := Oom.fuse_right _ _ _ _ _ _ q6 q13 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q976 := Oom.fuse_left _ _ _ _ _ _ q975 q148 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q977 := Oom.fuse_cancel _ _ _ _ _ _ q976 q130 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q978 := Oom.fuse_both _ _ _ _ _ _ q977 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q979 := Oom.fuse_cancel _ _ _ _ _ _ q27 q13 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q980 := Oom.fuse_cancel _ _ _ _ _ _ q979 q148 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q981 := Oom.fuse_both _ _ _ _ _ _ q980 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q982 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q148 (Oom.dot (Int.negSucc 0) q13 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dT)))
               have q983 := Oom.fuse_pos _ _ _ _ _ _ q981 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q982
               have q984 := Oom.fuse_neg _ _ _ _ _ _ q978 rfl rfl rfl false false q983
               have q985 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q974 q984)
               have q986 := Oom.fuse_cancel _ _ _ _ _ _ q979 q130 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q987 := Oom.fuse_both _ _ _ _ _ _ q986 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q988 := Oom.fuse_pos _ _ _ _ _ _ q987 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q985
               have q991 := fun (q989 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q129 q173))) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@Oom.eq_bwd _ _ (Scale.P_eq c))) (@Oom.Order.restore _ _ _ _
                 (@Oom.Order.step _ _ q165 q129 _ q173 rfl) q989)
               have q992 := Oom.fuse_right _ _ _ _ _ _ q951 q15 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q993 := Oom.fuse_left _ _ _ _ _ _ q992 q165 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q994 := Oom.fuse_cancel _ _ _ _ _ _ q993 q129 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q995 := Oom.fuse_both _ _ _ _ _ _ q994 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               let q998 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q170 Oom.dotZ)
               have q1000 := fun (q996 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q165 (Oom.dot (Int.ofNat 1) q170 q193)))) (q997 : Oom.Miss false q998) => Oom.Laws.L_div_exact _ _ _ rfl (Binary.mul
                 (Binary.pow c.h q892) q895) (Binary.pow 4 q896) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q165 _ _ _ (@Oom.Order.step _ _ q171 q170 _ q193 rfl) rfl) q996) q997
               have q1001 := Oom.fuse_left _ _ _ _ _ _ q992 q171 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q1002 := Oom.fuse_left _ _ _ _ _ _ q1001 q170 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
               have q1003 := Oom.fuse_cancel _ _ _ _ _ _ q1002 q165 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q1004 := Oom.fuse_both _ _ _ _ _ _ q1003 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1005 := Oom.fuse_left _ _ _ _ _ _ q941 q9 (Int.ofNat 10000) (Int.ofNat 10000) rfl
               have q1006 := Oom.fuse_left _ _ _ _ _ _ q1005 q15 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q1007 := Oom.fuse_left _ _ _ _ _ _ q1006 q171 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q1008 := Oom.fuse_cancel _ _ _ _ _ _ q1007 q170 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1009 := Oom.fuse_both _ _ _ _ _ _ q1008 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q1010 := Oom.fuse_cancel _ _ _ _ _ _ q27 q9 (Int.ofNat 10000) (Int.negSucc 9999) rfl
               have q1011 := Oom.fuse_cancel _ _ _ _ _ _ q1010 q15 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q1012 := Oom.fuse_cancel _ _ _ _ _ _ q1011 q171 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q1013 := Oom.fuse_both _ _ _ _ _ _ q1012 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               let q1015 := Oom.dot (Int.negSucc 0) q191 Oom.dotZ
               have q1019 := fun (q1014 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q171 (Oom.dot (Int.negSucc 0) q190 q1015)))) (q1016 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q1015))
                 (q1017 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q190 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q171 _ _ _
                 (@Oom.Order.step _ _ q191 q190 _ q1015 rfl) rfl) q1014) q1016 q1017
               have q1020 := Oom.fuse_right _ _ _ _ _ _ q6 q9 (Int.negSucc 9999) (Int.ofNat 10000) rfl
               have q1021 := Oom.fuse_right _ _ _ _ _ _ q1020 q15 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q1022 := Oom.fuse_left _ _ _ _ _ _ q1021 q191 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q1023 := Oom.fuse_left _ _ _ _ _ _ q1022 q190 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q1024 := Oom.fuse_cancel _ _ _ _ _ _ q1023 q171 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q1025 := Oom.fuse_both _ _ _ _ _ _ q1024 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q1026 := Oom.fuse_left _ _ _ _ _ _ q1010 q15 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q1027 := Oom.fuse_left _ _ _ _ _ _ q1026 q191 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q1028 := Oom.fuse_cancel _ _ _ _ _ _ q1027 q190 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q1029 := Oom.fuse_both _ _ _ _ _ _ q1028 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1030 := Oom.fuse_cancel _ _ _ _ _ _ q27 q15 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q1031 := Oom.fuse_cancel _ _ _ _ _ _ q1030 q191 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q1032 := Oom.fuse_both _ _ _ _ _ _ q1031 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q1033 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q191 (Oom.dot (Int.negSucc 0) q15 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ q163))
               have q1034 := Oom.fuse_pos _ _ _ _ _ _ q1032 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1033
               have q1037 := fun (q1035 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q190 q369))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.h_eq c))) (@Oom.Order.restore _ _ _ _
                 (@Oom.Order.step _ _ q217 q190 _ q369 rfl) q1035)
               have q1038 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.p ^ shield 10000)) _ (shield_eq 10000) (@Eq.refl Bool true)
               have q1039 := Oom.fuse_right _ _ _ _ _ _ q213 q9 (Int.negSucc 9999) (Int.ofNat 1) rfl
               have q1040 := Oom.fuse_left _ _ _ _ _ _ q1039 q215 (Int.negSucc 9999) (Int.negSucc 0) rfl
               have q1041 := Oom.fuse_cancel _ _ _ _ _ _ q1040 q217 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q1042 := Oom.fuse_both _ _ _ _ _ _ q1041 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1045 := fun (q1043 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q215 (Oom.dot (Int.negSucc 0) q222 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.p_eq c)))
                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q222 q215 _ _ rfl) q1043)
               have q1046 := Oom.fuse_right _ _ _ _ _ _ q6 q9 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q1047 := Oom.fuse_left _ _ _ _ _ _ q1046 q222 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q1048 := Oom.fuse_cancel _ _ _ _ _ _ q1047 q215 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q1049 := Oom.fuse_both _ _ _ _ _ _ q1048 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1050 := Oom.fuse_cancel _ _ _ _ _ _ q27 q9 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q1051 := Oom.fuse_cancel _ _ _ _ _ _ q1050 q222 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q1052 := Oom.fuse_both _ _ _ _ _ _ q1051 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q1053 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q222 (Oom.dot (Int.negSucc 0) q9 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dp)))
               have q1054 := Oom.fuse_pos _ _ _ _ _ _ q1052 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1053
               have q1055 := Oom.fuse_neg _ _ _ _ _ _ q1049 rfl rfl rfl false false q1054
               have q1056 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1045 q1055)
               have q1057 := Oom.fuse_cancel _ _ _ _ _ _ q1050 q215 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q1058 := Oom.fuse_both _ _ _ _ _ _ q1057 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q1059 := Oom.fuse_pos _ _ _ _ _ _ q1058 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1056
               have q1060 := Oom.fuse_neg _ _ _ _ _ _ q1042 rfl rfl rfl false false q1059
               have q1061 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q217 (Oom.dot (Int.negSucc 9999) q215 Oom.dotZ)))) _ q1038 q1060
               have q1062 := Oom.fuse_cancel _ _ _ _ _ _ q1010 q217 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q1063 := Oom.fuse_both _ _ _ _ _ _ q1062 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q1064 := Oom.fuse_pos _ _ _ _ _ _ q1063 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1061)
               have q1065 := Oom.fuse_left _ _ _ _ _ _ q1020 q217 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q1066 := Oom.fuse_cancel _ _ _ _ _ _ q1065 q190 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q1067 := Oom.fuse_both _ _ _ _ _ _ q1066 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1068 := Oom.fuse_neg _ _ _ _ _ _ q1067 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1064
               have q1069 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1037 q1068)
               have q1070 := Oom.fuse_pos _ _ _ _ _ _ q1029 rfl rfl rfl true _ q1034 q1069
               have q1071 := Oom.fuse_neg _ _ _ _ _ _ q1025 rfl rfl rfl false false q1070
               have q1072 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
               have q1073 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
               have q1074 := Oom.fuse_right _ _ _ _ _ _ q1072 q7 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) q1073
               have q1075 := Oom.fuse_cancel _ _ _ _ _ _ q1074 q9 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q1076 := Oom.fuse_both _ _ _ _ _ _ q1075 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q1077 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
               have q1078 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
               have q1079 := Oom.fuse_right _ _ _ _ _ _ q1077 q242 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q1078
               have q1080 := Oom.fuse_cancel _ _ _ _ _ _ q1079 q7 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q1081 := Oom.fuse_both _ _ _ _ _ _ q1080 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q1082 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                 (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
               have q1083 := Oom.fuse_cancel _ _ _ _ _ _ q1082 q242 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1)
                 (@Eq.refl ℤ (Int.ofNat 0))
               have q1084 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
               have q1085 := Oom.fuse_both _ _ _ _ _ _ q1083 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1084
               have q1086 := Oom.fuse_pos _ _ _ _ _ _ q1085 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q258
               have q1087 := Oom.fuse_pos _ _ _ _ _ _ q1081 rfl rfl rfl false _ q1086 q348
               have q1088 := Oom.fuse_pos _ _ _ _ _ _ q1076 rfl rfl rfl false _ q1087 q364
               have q1089 := Oom.fuse_right _ _ _ _ _ _ q390 q9 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
               have q1090 := Oom.fuse_cancel _ _ _ _ _ _ q1089 q11 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q1091 := Oom.fuse_both _ _ _ _ _ _ q1090 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q1092 := Oom.fuse_pos _ _ _ _ _ _ q1091 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1088 q425
               have q1093 := Oom.fuse_right _ _ _ _ _ _ q385 q11 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
               have q1094 := Oom.fuse_cancel _ _ _ _ _ _ q1093 q13 (Int.negSucc 999999999999999999) (Int.ofNat 1) rfl
               have q1095 := Oom.fuse_both _ _ _ _ _ _ q1094 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q1096 := Oom.fuse_pos _ _ _ _ _ _ q1095 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1092 q441
               have q1097 := Oom.fuse_right _ _ _ _ _ _ q27 q13 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
               have q1098 := Oom.fuse_cancel _ _ _ _ _ _ q1097 q15 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q1099 := Oom.fuse_both _ _ _ _ _ _ q1098 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q1100 := Oom.fuse_pos _ _ _ _ _ _ q1099 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1096 q457
               have q1101 := Oom.fuse_right _ _ _ _ _ _ q27 q15 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q1102 := Oom.fuse_cancel _ _ _ _ _ _ q1101 q191 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q1103 := Oom.fuse_both _ _ _ _ _ _ q1102 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
               have q1104 := Oom.fuse_pos _ _ _ _ _ _ q1103 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1100 q1033
               let q1105 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q171 (Oom.dot (Int.negSucc 0) q15 (Oom.dot (Int.negSucc 9999) q9 Oom.dotZ)))
               have q1106 := Oom.FM.Forward.constImp (Oom.Miss false q1105) _ q1104
               have q1107 := Oom.fuse_right _ _ _ _ _ _ q27 q9 (Int.negSucc 9999) (Int.negSucc 9999) rfl
               have q1108 := Oom.fuse_cancel _ _ _ _ _ _ q1107 q190 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q1109 := Oom.fuse_both _ _ _ _ _ _ q1108 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
               have q1110 := Oom.fuse_pos _ _ _ _ _ _ q262 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q258
               have q1111 := Oom.fuse_pos _ _ _ _ _ _ q245 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1110 q348
               have q1112 := Oom.fuse_pos _ _ _ _ _ _ q240 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1111 q364
               have q1113 := Oom.fuse_pos _ _ _ _ _ _ q1109 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1112 q1069
               have q1114 := Oom.FM.Forward.constImp (Oom.Miss false q1105) _ q1113
               have q1115 := Oom.FM.Forward.lift3 _ _ _ _ q1019 q1071 q1106 q1114
               have q1116 := Oom.fuse_pos _ _ _ _ _ _ q1013 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1115)
               have q1117 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.s ^ 4)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
               have q1118 := Oom.fuse_right _ _ _ _ _ _ q465 q7 (Int.ofNat 4) (Int.negSucc 0) rfl
               have q1119 := Oom.fuse_left _ _ _ _ _ _ q1118 q467 (Int.ofNat 4) (Int.ofNat 1) rfl
               have q1120 := Oom.fuse_cancel _ _ _ _ _ _ q1119 q170 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q1121 := Oom.fuse_both _ _ _ _ _ _ q1120 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1122 := Oom.fuse_neg _ _ _ _ _ _ q1121 rfl rfl rfl false false q601
               have q1123 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 1)
               have q1124 := Oom.fuse_right _ _ _ _ _ _ q1123 q242 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                 (Int.negSucc 3999999999999999999999999999999999999999999999999999999999999999999999999) rfl
               have q1125 := Oom.fuse_cancel _ _ _ _ _ _ q1124 q7 (Int.negSucc 3) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q1126 := Oom.fuse_both _ _ _ _ _ _ q1125 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q1127 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000000)
                 (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
               have q1128 := Oom.fuse_cancel _ _ _ _ _ _ q1127 q242 (Int.negSucc 3999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q1129 := @Eq.refl ℤ (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
               have q1130 := Oom.fuse_both _ _ _ _ _ _ q1128 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1129
               have q1131 := Oom.fuse_pos _ _ _ _ _ _ q1130 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q258
               have q1132 := Oom.fuse_pos _ _ _ _ _ _ q1126 rfl rfl rfl true _ q1131 q348
               have q1133 := Oom.fuse_cancel _ _ _ _ _ _ q950 q170 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q1134 := Oom.fuse_both _ _ _ _ _ _ q1133 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
               have q1135 := Oom.fuse_neg _ _ _ _ _ _ q1134 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1132
               have q1136 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q170 (Oom.dot (Int.ofNat 4) q467 Oom.dotZ)))) (Oom.Miss false q998) _ q1117 q1122 q1135
               have q1137 := Oom.fuse_pos _ _ _ _ _ _ q1009 rfl rfl rfl true _ q1116 (Oom.FM.Forward.toHolds _ _ q1136)
               have q1138 := Oom.fuse_neg _ _ _ _ _ _ q1004 rfl rfl rfl false false q1137
               have q1139 := Oom.fuse_right _ _ _ _ _ _ q27 q7 (Int.negSucc 3) (Int.negSucc 3) rfl
               have q1140 := Oom.fuse_cancel _ _ _ _ _ _ q1139 q170 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q1141 := Oom.fuse_both _ _ _ _ _ _ q1140 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
               have q1142 := Oom.fuse_pos _ _ _ _ _ _ q1130 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q258
               have q1143 := Oom.fuse_pos _ _ _ _ _ _ q1126 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1142 q348
               have q1144 := Oom.fuse_pos _ _ _ _ _ _ q1141 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1143 (Oom.FM.Forward.toHolds _ _ q490)
               let q1145 := Oom.dot (Int.negSucc 9999) q9 (Oom.dot (Int.ofNat 4) q7 Oom.dotZ)
               have q1146 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q165 (Oom.dot (Int.negSucc 0) q15 q1145)))) _ q1144
               have q1147 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1000 q1138 q1146)
               have q1148 := Oom.fuse_cancel _ _ _ _ _ _ q942 q15 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q1149 := Oom.fuse_cancel _ _ _ _ _ _ q1148 q165 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q1150 := Oom.fuse_both _ _ _ _ _ _ q1149 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1151 := Oom.fuse_pos _ _ _ _ _ _ q1150 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1147
               have q1152 := Oom.fuse_neg _ _ _ _ _ _ q995 rfl rfl rfl false false q1151
               have q1153 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q991 q1152)
               have q1154 := Oom.fuse_pos _ _ _ _ _ _ q971 rfl rfl rfl true _ q988 q1153
               have q1155 := Oom.fuse_neg _ _ _ _ _ _ q966 rfl rfl rfl false false q1154
               have q1156 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                 (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
               have q1157 := Oom.fuse_cancel _ _ _ _ _ _ q1156 q242 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ
                 (Int.ofNat 0))
               have q1158 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
               have q1159 := Oom.fuse_both _ _ _ _ _ _ q1157 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1158
               have q1160 := Oom.fuse_pos _ _ _ _ _ _ q1159 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q258
               have q1161 := Oom.fuse_right _ _ _ _ _ _ q1072 q242 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
               have q1162 := Oom.fuse_cancel _ _ _ _ _ _ q1161 q7 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q1163 := Oom.fuse_both _ _ _ _ _ _ q1162 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q1164 := Oom.fuse_pos _ _ _ _ _ _ q1163 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1160 q348
               have q1165 := Oom.fuse_right _ _ _ _ _ _ q390 q7 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
               have q1166 := Oom.fuse_cancel _ _ _ _ _ _ q1165 q9 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q1167 := Oom.fuse_both _ _ _ _ _ _ q1166 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q1168 := Oom.fuse_pos _ _ _ _ _ _ q1167 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1164 q364
               have q1169 := Oom.fuse_right _ _ _ _ _ _ q385 q9 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
               have q1170 := Oom.fuse_cancel _ _ _ _ _ _ q1169 q11 (Int.negSucc 999999999999999999) (Int.ofNat 1) rfl
               have q1171 := Oom.fuse_both _ _ _ _ _ _ q1170 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q1172 := Oom.fuse_pos _ _ _ _ _ _ q1171 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1168 q425
               have q1173 := Oom.fuse_right _ _ _ _ _ _ q27 q11 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
               have q1174 := Oom.fuse_cancel _ _ _ _ _ _ q1173 q13 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q1175 := Oom.fuse_both _ _ _ _ _ _ q1174 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q1176 := Oom.fuse_pos _ _ _ _ _ _ q1175 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1172 q441
               have q1177 := Oom.fuse_right _ _ _ _ _ _ q27 q13 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q1178 := Oom.fuse_cancel _ _ _ _ _ _ q1177 q130 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q1179 := Oom.fuse_both _ _ _ _ _ _ q1178 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
               have q1180 := Oom.fuse_pos _ _ _ _ _ _ q1179 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1176 q985
               let q1181 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q124 (Oom.dot (Int.negSucc 0) q15 (Oom.dot (Int.negSucc 0) q13 q1145)))
               have q1182 := Oom.FM.Forward.constImp (Oom.Miss false q1181) _ q1180
               have q1183 := Oom.fuse_right _ _ _ _ _ _ q27 q7 (Int.ofNat 4) (Int.ofNat 4) rfl
               have q1184 := Oom.fuse_right _ _ _ _ _ _ q1183 q9 (Int.negSucc 9999) (Int.negSucc 9999) rfl
               have q1185 := Oom.fuse_right _ _ _ _ _ _ q1184 q15 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q1186 := Oom.fuse_cancel _ _ _ _ _ _ q1185 q129 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q1187 := Oom.fuse_both _ _ _ _ _ _ q1186 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
               have q1188 := Oom.fuse_pos _ _ _ _ _ _ q515 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q258
               have q1189 := Oom.fuse_pos _ _ _ _ _ _ q511 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1188 q348
               have q1190 := Oom.fuse_pos _ _ _ _ _ _ q520 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1189 q364
               have q1191 := Oom.fuse_pos _ _ _ _ _ _ q506 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1190 q425
               have q1192 := Oom.fuse_pos _ _ _ _ _ _ q502 rfl rfl rfl false _ q1191 q441
               have q1193 := Oom.fuse_pos _ _ _ _ _ _ q497 rfl rfl rfl false _ q1192 q457
               have q1194 := Oom.fuse_pos _ _ _ _ _ _ q1187 rfl rfl rfl false _ q1193 q1153
               have q1195 := Oom.FM.Forward.constImp (Oom.Miss false q1181) _ q1194
               have q1196 := Oom.FM.Forward.lift3 _ _ _ _ q961 q1155 q1182 q1195
               have q1197 := Oom.fuse_cancel _ _ _ _ _ _ q944 q124 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q1198 := Oom.fuse_both _ _ _ _ _ _ q1197 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1199 := Oom.fuse_pos _ _ _ _ _ _ q1198 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1196)
               have q1200 := Oom.fuse_neg _ _ _ _ _ _ q956 rfl rfl rfl false false q1199
               have q1201 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q949 q1200)
               have q1202 := Oom.fuse_pos _ _ _ _ _ _ q946 rfl rfl rfl true _ Oom.miss_zero q1201
               have q1203 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ q90) _ (shield_eq 400) (@Eq.refl Bool true)
               have q1204 := Oom.fuse_right _ _ _ _ _ _ q582 q7 (Int.negSucc 399) (Int.ofNat 1) rfl
               have q1205 := Oom.fuse_left _ _ _ _ _ _ q1204 q467 (Int.negSucc 399) (Int.negSucc 0) rfl
               have q1206 := Oom.fuse_cancel _ _ _ _ _ _ q1205 q96 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q1207 := Oom.fuse_both _ _ _ _ _ _ q1206 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1208 := Oom.fuse_neg _ _ _ _ _ _ q1207 rfl rfl rfl false false q488
               have q1209 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q96 (Oom.dot (Int.negSucc 399) q467 Oom.dotZ)))) _ q1203 q1208
               have q1210 := Oom.fuse_pos _ _ _ _ _ _ q940 rfl rfl rfl true _ q1202 (Oom.FM.Forward.toHolds _ _ q1209)
               have q1211 := Oom.fuse_neg _ _ _ _ _ _ q933 rfl rfl rfl false false q1210
               have q1212 := Oom.fuse_right _ _ _ _ _ _ q1184 q13 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q1213 := Oom.fuse_right _ _ _ _ _ _ q1212 q15 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q1214 := Oom.fuse_cancel _ _ _ _ _ _ q1213 q97 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q1215 := Oom.fuse_both _ _ _ _ _ _ q1214 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q1216 := Oom.fuse_pos _ _ _ _ _ _ q561 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q258
               have q1217 := Oom.fuse_pos _ _ _ _ _ _ q557 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1216 q348
               have q1218 := Oom.fuse_pos _ _ _ _ _ _ q552 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1217 q364
               have q1219 := Oom.fuse_pos _ _ _ _ _ _ q547 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1218 q425
               have q1220 := Oom.fuse_pos _ _ _ _ _ _ q542 rfl rfl rfl false _ q1219 q441
               have q1221 := Oom.fuse_pos _ _ _ _ _ _ q569 rfl rfl rfl false _ q1220 q457
               have q1222 := Oom.fuse_pos _ _ _ _ _ _ q1215 rfl rfl rfl false _ q1221 q1201
               let q1223 := Oom.dot (Int.negSucc 9999) q9 (Oom.dot (Int.negSucc 395) q7 Oom.dotZ)
               let q1224 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q91 (Oom.dot (Int.negSucc 0) q15 (Oom.dot (Int.negSucc 0) q13 q1223)))
               have q1225 := Oom.FM.Forward.constImp (Oom.Miss false q1224) _ q1222
               have q1226 := Oom.fuse_right _ _ _ _ _ _ q27 q7 (Int.negSucc 399) (Int.negSucc 399) rfl
               have q1227 := Oom.fuse_cancel _ _ _ _ _ _ q1226 q96 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q1228 := Oom.fuse_both _ _ _ _ _ _ q1227 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
               have q1229 := Oom.fuse_pos _ _ _ _ _ _ q610 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q258
               have q1230 := Oom.fuse_pos _ _ _ _ _ _ q606 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1229 q348
               have q1231 := Oom.fuse_pos _ _ _ _ _ _ q1228 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1230 (Oom.FM.Forward.toHolds _ _ q1209)
               have q1232 := Oom.FM.Forward.constImp (Oom.Miss false q1224) _ q1231
               have q1233 := Oom.FM.Forward.lift3 _ _ _ _ q929 q1211 q1225 q1232
               have q1234 := Oom.fuse_cancel _ _ _ _ _ _ q914 q91 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q1235 := Oom.fuse_both _ _ _ _ _ _ q1234 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1236 := Oom.fuse_pos _ _ _ _ _ _ q1235 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1233)
               have q1237 := Oom.fuse_neg _ _ _ _ _ _ q924 rfl rfl rfl false false q1236
               have q1238 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q919 q1237)
               have q1239 := Oom.fuse_pos _ _ _ _ _ _ q916 rfl rfl rfl true _ Oom.miss_zero q1238
               have q1240 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.H_eq c))
               have q1241 := Oom.fuse_right _ _ _ _ _ _ q6 q11 (Int.ofNat 10) (Int.negSucc 9) rfl
               have q1242 := Oom.fuse_left _ _ _ _ _ _ q1241 q662 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q1243 := Oom.fuse_cancel _ _ _ _ _ _ q1242 q67 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q1244 := Oom.fuse_both _ _ _ _ _ _ q1243 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1245 := Oom.Laws.V_le _ _ (Oom.eq_le _ _ (Scale.dH_eq c))
               have q1246 := Oom.fuse_cancel _ _ _ _ _ _ q27 q11 (Int.negSucc 9) (Int.ofNat 10) rfl
               have q1247 := Oom.fuse_cancel _ _ _ _ _ _ q1246 q671 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q1248 := Oom.fuse_both _ _ _ _ _ _ q1247 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q1249 := Oom.Laws.V_mul_l_up _ _ _ (@Eq.refl ℕ (10 * c.dJ)) _ (@Eq.refl ℕ 10)
               have q1250 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q671 (Oom.dot (Int.ofNat 10) q11 Oom.dotZ))) q1249
               have q1251 := Oom.fuse_pos _ _ _ _ _ _ q1248 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1250
               have q1252 := Oom.fuse_left _ _ _ _ _ _ q1241 q671 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q1253 := Oom.fuse_cancel _ _ _ _ _ _ q1252 q670 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q1254 := Oom.fuse_both _ _ _ _ _ _ q1253 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1255 := Oom.fuse_neg _ _ _ _ _ _ q1254 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1251
               have q1256 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q670 (Oom.dot (Int.ofNat 1) q671 Oom.dotZ)))) _ q1245 q1255
               have q1257 := Oom.fuse_cancel _ _ _ _ _ _ q1246 q670 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q1258 := Oom.fuse_both _ _ _ _ _ _ q1257 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q1259 := Oom.fuse_pos _ _ _ _ _ _ q1258 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1256)
               have q1260 := Oom.fuse_left _ _ _ _ _ _ q1241 q670 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q1261 := Oom.fuse_cancel _ _ _ _ _ _ q1260 q662 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q1262 := Oom.fuse_both _ _ _ _ _ _ q1261 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1263 := Oom.fuse_neg _ _ _ _ _ _ q1262 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1259
               have q1264 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q662 (Oom.dot (Int.ofNat 1) q670 Oom.dotZ)))) _ (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dH))) q1263
               have q1265 := Oom.fuse_cancel _ _ _ _ _ _ q1246 q662 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q1266 := Oom.fuse_both _ _ _ _ _ _ q1265 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q1267 := Oom.fuse_pos _ _ _ _ _ _ q1266 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1264)
               have q1268 := Oom.fuse_neg _ _ _ _ _ _ q1244 rfl rfl rfl false false q1267
               have q1269 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q67 (Oom.dot (Int.ofNat 1) q662 Oom.dotZ)))) _ q1240 q1268
               have q1270 := Oom.fuse_pos _ _ _ _ _ _ q912 rfl rfl rfl true _ q1239 (Oom.FM.Forward.toHolds _ _ q1269)
               have q1271 := Oom.fuse_neg _ _ _ _ _ _ q906 rfl rfl rfl false false q1270
               have q1272 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10) (Int.ofNat 1)
               have q1273 := Oom.fuse_right _ _ _ _ _ _ q1272 q9 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999) rfl
               have q1274 := Oom.fuse_cancel _ _ _ _ _ _ q1273 q11 (Int.negSucc 9) (Int.ofNat 1) rfl
               have q1275 := Oom.fuse_both _ _ _ _ _ _ q1274 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q1276 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000) (Int.ofNat 1)
               have q1277 := Oom.fuse_right _ _ _ _ _ _ q1276 q7 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999999999999999999) rfl
               have q1278 := Oom.fuse_cancel _ _ _ _ _ _ q1277 q9 (Int.negSucc 9999999999999999999) (Int.ofNat 1) rfl
               have q1279 := Oom.fuse_both _ _ _ _ _ _ q1278 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q1280 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000000000000000000) (Int.ofNat 1)
               have q1281 := Oom.fuse_right _ _ _ _ _ _ q1280 q242 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                 (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
               have q1282 := Oom.fuse_cancel _ _ _ _ _ _ q1281 q7 (Int.negSucc 9999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q1283 := Oom.fuse_both _ _ _ _ _ _ q1282 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q1284 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                 (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
               have q1285 := Oom.fuse_cancel _ _ _ _ _ _ q1284 q242 (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q1286 := @Eq.refl ℤ (Int.negSucc 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
               have q1287 := Oom.fuse_both _ _ _ _ _ _ q1285 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1286
               have q1288 := Oom.fuse_pos _ _ _ _ _ _ q1287 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q258
               have q1289 := Oom.fuse_pos _ _ _ _ _ _ q1283 rfl rfl rfl false _ q1288 q348
               have q1290 := Oom.fuse_pos _ _ _ _ _ _ q1279 rfl rfl rfl false _ q1289 q364
               have q1291 := Oom.fuse_pos _ _ _ _ _ _ q1275 rfl rfl rfl false _ q1290 q425
               have q1292 := Oom.fuse_right _ _ _ _ _ _ q27 q11 (Int.negSucc 9) (Int.negSucc 9) rfl
               have q1293 := Oom.fuse_cancel _ _ _ _ _ _ q1292 q67 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q1294 := Oom.fuse_both _ _ _ _ _ _ q1293 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
               have q1295 := Oom.fuse_pos _ _ _ _ _ _ q1294 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1291 q697
               let q1296 := Oom.dot (Int.negSucc 0) q15 (Oom.dot (Int.negSucc 0) q13 (Oom.dot (Int.ofNat 10) q11 q1223))
               have q1297 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q66 q1296))) _ q1295
               have q1298 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q902 q1271 q1297)
               have q1299 := Oom.fuse_cancel _ _ _ _ _ _ q864 q66 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q1300 := Oom.fuse_both _ _ _ _ _ _ q1299 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1301 := Oom.fuse_pos _ _ _ _ _ _ q1300 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1298
               have q1302 := Oom.fuse_left _ _ _ _ _ _ q854 q66 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q1303 := Oom.fuse_cancel _ _ _ _ _ _ q1302 q58 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q1304 := Oom.fuse_both _ _ _ _ _ _ q1303 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1305 := Oom.fuse_neg _ _ _ _ _ _ q1304 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1301
               have q1306 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q889 q1305)
               have q1307 := Oom.fuse_cancel _ _ _ _ _ _ q864 q58 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q1308 := Oom.fuse_both _ _ _ _ _ _ q1307 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1309 := Oom.fuse_pos _ _ _ _ _ _ q1308 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1306
               have q1310 := Oom.fuse_cancel _ _ _ _ _ _ q6 q17 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q1311 := Oom.fuse_right _ _ _ _ _ _ q1310 q19 (Int.negSucc 99) (Int.ofNat 100) rfl
               let q1312 := Oom.L q2
               have q1313 := Oom.fuse_left _ _ _ _ _ _ q1311 q1312 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q1314 := Oom.fuse_cancel _ _ _ _ _ _ q1313 q872 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q1315 := Oom.fuse_both _ _ _ _ _ _ q1314 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q1316 := Oom.fuse_cancel _ _ _ _ _ _ q27 q19 (Int.ofNat 100) (Int.negSucc 99) rfl
               have q1317 := Oom.fuse_cancel _ _ _ _ _ _ q1316 q1312 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q1318 := Oom.fuse_both _ _ _ _ _ _ q1317 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q1319 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ q2) _ (shield_eq 100) (@Eq.refl Bool true)
               have q1320 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1312 (Oom.dot (Int.negSucc 99) q19 Oom.dotZ))) q1319
               have q1321 := Oom.fuse_pos _ _ _ _ _ _ q1318 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1320
               have q1322 := Oom.fuse_neg _ _ _ _ _ _ q1315 rfl rfl rfl false false q1321
               have q1323 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 100) (Int.ofNat 1901)
               have q1324 := Oom.fuse_cancel _ _ _ _ _ _ q1323 q19 (Int.negSucc 99) (Int.ofNat 1) rfl
               have q1325 := Oom.fuse_both _ _ _ _ _ _ q1324 Oom.dotU (Int.negSucc 0) (Int.negSucc 18) (Int.negSucc 0) rfl
               have q1326 := Oom.fuse_pos _ _ _ _ _ _ q1325 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q823
               have q1327 := Oom.fuse_right _ _ _ _ _ _ q27 q19 (Int.negSucc 99) (Int.negSucc 99) rfl
               have q1328 := Oom.fuse_cancel _ _ _ _ _ _ q1327 q1312 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q1329 := Oom.fuse_both _ _ _ _ _ _ q1328 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
               have q1330 := Oom.fuse_pos _ _ _ _ _ _ q1329 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1326 q1320
               let q1331 := Oom.dot (Int.negSucc 0) q17 Oom.dotZ
               let q1332 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q872 (Oom.dot (Int.negSucc 99) q19 q1331))
               have q1333 := Oom.FM.Forward.constImp (Oom.Miss false q1332) _ q1330
               have q1334 := Oom.fuse_cancel _ _ _ _ _ _ q27 q17 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q1335 := Oom.fuse_both _ _ _ _ _ _ q1334 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
               have q1336 := Oom.fuse_pos _ _ _ _ _ _ q1335 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q757
               have q1337 := Oom.FM.Forward.constImp (Oom.Miss false q1332) _ q1336
               have q1338 := Oom.FM.Forward.lift3 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q872 (Oom.dot (Int.negSucc 0) q1312 q1331)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                 (Int.negSucc 0) q1312 Oom.dotZ))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q1331)) _ (Oom.Laws.L_mulRow_lo _ _ _ (@Eq.refl ℕ q3)) q1322 q1333 q1337
               have q1339 := Oom.fuse_pos _ _ _ _ _ _ q885 rfl rfl rfl true _ q1309 (Oom.FM.Forward.toHolds _ _ q1338)
               have q1340 := Oom.fuse_neg _ _ _ _ _ _ q875 rfl rfl rfl false false q1339
               have q1341 := Oom.fuse_right _ _ _ _ _ _ q27 q17 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q1342 := Oom.fuse_right _ _ _ _ _ _ q1341 q19 (Int.negSucc 99) (Int.negSucc 99) rfl
               have q1343 := Oom.fuse_cancel _ _ _ _ _ _ q1342 q872 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q1344 := Oom.fuse_both _ _ _ _ _ _ q1343 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q1345 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 100) (Int.ofNat 1)
               have q1346 := Oom.fuse_left _ _ _ _ _ _ q1345 q17 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q1347 := Oom.fuse_cancel _ _ _ _ _ _ q1346 q19 (Int.negSucc 99) (Int.ofNat 1) rfl
               have q1348 := Oom.fuse_both _ _ _ _ _ _ q1347 Oom.dotU (Int.negSucc 0) (Int.negSucc 18) (Int.negSucc 1900) rfl
               have q1349 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1901)
               have q1350 := Oom.fuse_cancel _ _ _ _ _ _ q1349 q17 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q1351 := Oom.fuse_both _ _ _ _ _ _ q1350 Oom.dotU (Int.negSucc 1900) (Int.ofNat 0) (Int.negSucc 0) rfl
               have q1352 := Oom.fuse_pos _ _ _ _ _ _ q1351 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q757
               have q1353 := Oom.fuse_pos _ _ _ _ _ _ q1348 rfl rfl rfl false _ q1352 q823
               have q1354 := Oom.fuse_pos _ _ _ _ _ _ q1344 rfl rfl rfl false _ q1353 (Oom.FM.Forward.toHolds _ _ q1338)
               let q1355 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q847 (Oom.dot (Int.negSucc 99) q19 (Oom.dot (Int.negSucc 0) q17 q1296)))
               have q1356 := Oom.FM.Forward.constImp (Oom.Miss false q1355) _ q1354
               have q1357 := Oom.fuse_right _ _ _ _ _ _ q27 q7 (Int.negSucc 395) (Int.negSucc 395) rfl
               have q1358 := Oom.fuse_right _ _ _ _ _ _ q1357 q9 (Int.negSucc 9999) (Int.negSucc 9999) rfl
               have q1359 := Oom.fuse_right _ _ _ _ _ _ q1358 q11 (Int.ofNat 10) (Int.ofNat 10) rfl
               have q1360 := Oom.fuse_right _ _ _ _ _ _ q1359 q13 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q1361 := Oom.fuse_right _ _ _ _ _ _ q1360 q15 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q1362 := Oom.fuse_cancel _ _ _ _ _ _ q1361 q58 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q1363 := Oom.fuse_both _ _ _ _ _ _ q1362 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
               have q1364 := Oom.fuse_pos _ _ _ _ _ _ q718 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q258
               have q1365 := Oom.fuse_pos _ _ _ _ _ _ q714 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1364 q348
               have q1366 := Oom.fuse_pos _ _ _ _ _ _ q709 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1365 q364
               have q1367 := Oom.fuse_pos _ _ _ _ _ _ q704 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1366 q425
               have q1368 := Oom.fuse_pos _ _ _ _ _ _ q725 rfl rfl rfl false _ q1367 q441
               have q1369 := Oom.fuse_pos _ _ _ _ _ _ q729 rfl rfl rfl false _ q1368 q457
               have q1370 := Oom.fuse_pos _ _ _ _ _ _ q1363 rfl rfl rfl false _ q1369 q1306
               have q1371 := Oom.FM.Forward.constImp (Oom.Miss false q1355) _ q1370
               have q1372 := Oom.FM.Forward.lift3 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q847 (Oom.dot (Int.negSucc 0) q872 (Oom.dot (Int.negSucc 0) q58 Oom.dotZ))))) (Oom.Miss false (Oom.dot
                 (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q872 Oom.dotZ))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q58 Oom.dotZ))) _ (Oom.Laws.L_mulRow_lo _ _ _ (@Eq.refl ℕ q5)) q1340 q1356 q1371
               have q1373 := Oom.fuse_pos _ _ _ _ _ _ q868 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1372)
               have q1374 := Oom.fuse_neg _ _ _ _ _ _ q859 rfl rfl rfl true true q1373
               have q1378 := fun (q1 : Nat.lt q5 (Nat.card (f.B × t.g.L.ty))) => have q849 := (fun (q846 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q24 (Oom.dot (Int.negSucc 0) q847 Oom.dotZ)))) => And.left
                 (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q847 q24 _ _ rfl) q846) :); have q1375 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q849 q1374) :);
                 have q1376 := (Oom.fuse_pos _ _ _ _ _ _ q841 rfl rfl rfl false _ q845 q1375 :); (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q24 (Oom.dot (Int.ofNat 1) q22 Oom.dotZ)))) _
                                                                                                    (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@Nat.card_prod _ _))) q831 q1376 :)
               exact Nat.le_of_not_gt q1378)
  bus_size := by (set_option backward.isDefEq.respectTransparency false in
                  let q2 := t.τ ^ shield 100
                  let q3 := q2 * f.progress
                  let q4 := c.h ^ 2
                  let q5 := q3 * q4
                  let q6 := t.g.L
                  have q7 := Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@width_prod _ _ _ _ (@Format.pins c f) (@Circuit.instFinitePinTy q6)))
                  have q8 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                  let q9 := Oom.V c.dp
                  have q10 := Oom.fuse_right _ _ _ _ _ _ q8 q9 (Int.ofNat 20000) (Int.negSucc 19999) rfl
                  let q11 := Oom.L f.progress
                  have q12 := Oom.fuse_right _ _ _ _ _ _ q10 q11 (Int.ofNat 1) (Int.negSucc 0) rfl
                  let q13 := width f.B + width q6.ty
                  let q14 := Oom.L q13
                  have q15 := Oom.fuse_left _ _ _ _ _ _ q12 q14 (Int.ofNat 1) (Int.ofNat 1) rfl
                  let q16 := Oom.L (width (f.B × q6.ty))
                  have q17 := Oom.fuse_cancel _ _ _ _ _ _ q15 q16 (Int.negSucc 0) (Int.negSucc 0) rfl
                  have q18 := Oom.fuse_both _ _ _ _ _ _ q17 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                  have q19 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                  have q20 := Oom.fuse_cancel _ _ _ _ _ _ q19 q9 (Int.negSucc 19999) (Int.ofNat 20000) rfl
                  have q21 := Oom.fuse_cancel _ _ _ _ _ _ q20 q11 (Int.negSucc 0) (Int.ofNat 1) rfl
                  have q22 := Oom.fuse_cancel _ _ _ _ _ _ q21 q14 (Int.ofNat 1) (Int.negSucc 0) rfl
                  have q23 := Oom.fuse_both _ _ _ _ _ _ q22 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                  let q24 := Oom.L (width f.B)
                  let q25 := Oom.L (width q6.ty)
                  have q26 := @And.left (Oom.Miss false (Oom.dot 1 Oom.dotU (Oom.dot (-1) q14 (Oom.dot 1 q24 Oom.dotZ))) → Oom.Miss false (Oom.dot 1 Oom.dotU (Oom.dot (-1) q14 (Oom.dot 1 q25 Oom.dotZ))) → False) ((Oom.Miss false
                    (Oom.dot 0 Oom.dotU (Oom.dot (-1) q14 (Oom.dot 1 q24 Oom.dotZ))) → Oom.Miss false (Oom.dot 0 Oom.dotU (Oom.dot 1 q25 Oom.dotZ)) → False) ∧ (Oom.Miss false (Oom.dot 0 Oom.dotU (Oom.dot (-1) q14
                    (Oom.dot 1 q25 Oom.dotZ))) → Oom.Miss false (Oom.dot 0 Oom.dotU (Oom.dot 1 q24 Oom.dotZ)) → False)) (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q13))
                  have q27 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (f.progress * q4))
                  let q28 := Oom.L q4
                  have q29 := Oom.fuse_left _ _ _ _ _ _ q10 q28 (Int.ofNat 1) (Int.ofNat 1) rfl
                  have q30 := Oom.fuse_cancel _ _ _ _ _ _ q29 q11 (Int.ofNat 1) (Int.ofNat 1) rfl
                  let q31 := Oom.L (f.progress * q4)
                  have q32 := Oom.fuse_cancel _ _ _ _ _ _ q30 q31 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q33 := Oom.fuse_both _ _ _ _ _ _ q32 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q34 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ q4) _ (@Eq.refl ℕ 2) (@Eq.refl Bool true)
                  have q35 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2)
                  have q36 := Oom.fuse_right _ _ _ _ _ _ q35 q9 (Int.ofNat 20000) (Int.negSucc 9999) rfl
                  let q37 := Oom.L c.h
                  have q38 := Oom.fuse_left _ _ _ _ _ _ q36 q37 (Int.ofNat 2) (Int.ofNat 1) rfl
                  have q39 := Oom.fuse_cancel _ _ _ _ _ _ q38 q28 (Int.negSucc 0) (Int.negSucc 0) rfl
                  have q40 := Oom.fuse_both _ _ _ _ _ _ q39 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                  have q41 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.h_eq c))
                  have q42 := Oom.fuse_right _ _ _ _ _ _ q8 q9 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                  let q43 := Oom.L (c.p ^ shield 10000)
                  have q44 := Oom.fuse_left _ _ _ _ _ _ q42 q43 (Int.ofNat 1) (Int.ofNat 1) rfl
                  have q45 := Oom.fuse_cancel _ _ _ _ _ _ q44 q37 (Int.negSucc 0) (Int.negSucc 0) rfl
                  have q46 := Oom.fuse_both _ _ _ _ _ _ q45 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q47 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.p ^ shield 10000)) _ (shield_eq 10000) (@Eq.refl Bool true)
                  have q48 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 10000)
                  have q49 := Oom.fuse_right _ _ _ _ _ _ q48 q9 (Int.ofNat 10000) (Int.negSucc 0) rfl
                  let q50 := Oom.L c.p
                  have q51 := Oom.fuse_left _ _ _ _ _ _ q49 q50 (Int.ofNat 10000) (Int.ofNat 1) rfl
                  have q52 := Oom.fuse_cancel _ _ _ _ _ _ q51 q43 (Int.negSucc 0) (Int.negSucc 0) rfl
                  have q53 := Oom.fuse_both _ _ _ _ _ _ q52 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                  have q54 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.p_eq c))
                  have q55 := Oom.fuse_right _ _ _ _ _ _ q8 q9 (Int.ofNat 1) (Int.negSucc 0) rfl
                  let q56 := Oom.L (2 ^ c.dp)
                  have q57 := Oom.fuse_left _ _ _ _ _ _ q55 q56 (Int.ofNat 1) (Int.ofNat 1) rfl
                  have q58 := Oom.fuse_cancel _ _ _ _ _ _ q57 q50 (Int.negSucc 0) (Int.negSucc 0) rfl
                  have q59 := Oom.fuse_both _ _ _ _ _ _ q58 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q60 := Oom.fuse_cancel _ _ _ _ _ _ q19 q9 (Int.negSucc 0) (Int.ofNat 1) rfl
                  have q61 := Oom.fuse_cancel _ _ _ _ _ _ q60 q56 (Int.ofNat 1) (Int.negSucc 0) rfl
                  have q62 := Oom.fuse_both _ _ _ _ _ _ q61 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                  have q63 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q56 (Oom.dot (Int.ofNat 1) q9 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dp)))
                  have q64 := Oom.fuse_pos _ _ _ _ _ _ q62 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q63
                  have q65 := Oom.fuse_neg _ _ _ _ _ _ q59 rfl rfl rfl false false q64
                  have q66 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q50 (Oom.dot (Int.ofNat 1) q56 Oom.dotZ)))) _ q54 q65
                  have q67 := Oom.fuse_cancel _ _ _ _ _ _ q60 q50 (Int.ofNat 1) (Int.negSucc 0) rfl
                  have q68 := Oom.fuse_both _ _ _ _ _ _ q67 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                  have q69 := Oom.fuse_pos _ _ _ _ _ _ q68 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q66)
                  have q70 := Oom.fuse_neg _ _ _ _ _ _ q53 rfl rfl rfl false false q69
                  have q71 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000) (Int.ofNat 1)
                  let q72 := Oom.V c.M
                  have q73 := Oom.fuse_right _ _ _ _ _ _ q71 q72 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                    (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                  have q74 := Oom.fuse_cancel _ _ _ _ _ _ q73 q9 (Int.negSucc 9999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                  have q75 := Oom.fuse_both _ _ _ _ _ _ q74 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                  have q78 := fun (q76 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q72 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.M_lower c)
                    (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q72 _ _ rfl) q76)
                  have q79 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                  have q80 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q79)
                  have q81 := Oom.fuse_cancel _ _ _ _ _ _ q19 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                  have q82 := Oom.fuse_both _ _ _ _ _ _ q81 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                  have q83 := Oom.fuse_pos _ _ _ _ _ _ q82 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q80
                  have q84 := Oom.fuse_left _ _ _ _ _ _ q8 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                  have q85 := Oom.fuse_cancel _ _ _ _ _ _ q84 q72 (Int.ofNat 1) (Int.ofNat 1) rfl
                  have q86 := Oom.fuse_both _ _ _ _ _ _ q85 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
                  have q87 := Oom.fuse_neg _ _ _ _ _ _ q86 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q83
                  have q88 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q78 q87)
                  have q89 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                    (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                  have q90 := Oom.fuse_cancel _ _ _ _ _ _ q89 q72 (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                  have q91 := @Eq.refl ℤ (Int.negSucc 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                  have q92 := Oom.fuse_both _ _ _ _ _ _ q90 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q91
                  have q93 := Oom.fuse_pos _ _ _ _ _ _ q92 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q88
                  let q95 := Oom.V (shield 1000000000000000000 * c.S)
                  have q97 := fun (q94 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q9 (Oom.dot (Int.negSucc 0) q95 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dp_lower c) (@Oom.Order.restore _ _ _ _
                    (@Oom.Order.step _ _ q95 q9 _ _ rfl) q94)
                  have q98 := Oom.fuse_right _ _ _ _ _ _ q8 q72 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                    (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) rfl
                  have q99 := Oom.fuse_left _ _ _ _ _ _ q98 q95 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                  have q100 := Oom.fuse_cancel _ _ _ _ _ _ q99 q9 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                  have q101 := Oom.fuse_both _ _ _ _ _ _ q100 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q102 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                  have q103 := Oom.fuse_right _ _ _ _ _ _ q102 q72 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                    (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) rfl
                  have q104 := Oom.fuse_left _ _ _ _ _ _ q103 (Oom.V c.S) (Int.negSucc 999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
                  have q105 := Oom.fuse_cancel _ _ _ _ _ _ q104 q95 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                  have q106 := Oom.fuse_both _ _ _ _ _ _ q105 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                  let q108 := Oom.V (shield 1000000000000000000 * c.dS)
                  have q110 := fun (q107 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.S) (Oom.dot (Int.negSucc 0) q108 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.S_lower c) (@Oom.Order.restore _ _ _ _
                    (@Oom.Order.step _ _ q108 _ _ _ rfl) q107)
                  have q111 := Oom.fuse_right _ _ _ _ _ _ q8 q72 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                    (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) rfl
                  have q112 := Oom.fuse_left _ _ _ _ _ _ q111 q108 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                  have q113 := Oom.fuse_cancel _ _ _ _ _ _ q112 (Oom.V c.S) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                  have q114 := Oom.fuse_both _ _ _ _ _ _ q113 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q115 := Oom.fuse_right _ _ _ _ _ _ q102 q72 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) rfl
                  have q116 := Oom.fuse_left _ _ _ _ _ _ q115 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
                  have q117 := Oom.fuse_cancel _ _ _ _ _ _ q116 q108 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                  have q118 := Oom.fuse_both _ _ _ _ _ _ q117 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  let q120 := Oom.V (shield 1000000000000000000 * c.R)
                  have q122 := fun (q119 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) q120 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dS_lower c) (@Oom.Order.restore _ _ _ _
                    (@Oom.Order.step _ _ q120 _ _ _ rfl) q119)
                  have q123 := Oom.fuse_right _ _ _ _ _ _ q8 q72 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) rfl
                  have q124 := Oom.fuse_left _ _ _ _ _ _ q123 q120 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                  have q125 := Oom.fuse_cancel _ _ _ _ _ _ q124 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                  have q126 := Oom.fuse_both _ _ _ _ _ _ q125 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q127 := Oom.fuse_right _ _ _ _ _ _ q102 q72 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                  have q128 := Oom.fuse_left _ _ _ _ _ _ q127 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
                  have q129 := Oom.fuse_cancel _ _ _ _ _ _ q128 q120 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                  have q130 := Oom.fuse_both _ _ _ _ _ _ q129 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  let q132 := Oom.V (shield 1000000000000000000 * c.R0)
                  have q134 := fun (q131 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) q132 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R_lower c) (@Oom.Order.restore _ _ _ _
                    (@Oom.Order.step _ _ q132 _ _ _ rfl) q131)
                  have q135 := Oom.fuse_right _ _ _ _ _ _ q8 q72 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                  have q136 := Oom.fuse_left _ _ _ _ _ _ q135 q132 (Int.negSucc 0) (Int.negSucc 0) rfl
                  have q137 := Oom.fuse_cancel _ _ _ _ _ _ q136 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                  have q138 := Oom.fuse_both _ _ _ _ _ _ q137 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q139 := Oom.fuse_right _ _ _ _ _ _ q102 q72 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
                  have q140 := Oom.fuse_left _ _ _ _ _ _ q139 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                  have q141 := Oom.fuse_cancel _ _ _ _ _ _ q140 q132 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                  have q142 := Oom.fuse_both _ _ _ _ _ _ q141 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  let q144 := Oom.V (shield 1000000000000000000 * c.M)
                  have q146 := fun (q143 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) q144 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R0_lower c) (@Oom.Order.restore _ _ _ _
                    (@Oom.Order.step _ _ q144 _ _ _ rfl) q143)
                  have q147 := Oom.fuse_right _ _ _ _ _ _ q8 q72 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                  have q148 := Oom.fuse_left _ _ _ _ _ _ q147 q144 (Int.negSucc 0) (Int.negSucc 0) rfl
                  have q149 := Oom.fuse_cancel _ _ _ _ _ _ q148 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                  have q150 := Oom.fuse_both _ _ _ _ _ _ q149 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q151 := Oom.fuse_cancel _ _ _ _ _ _ q19 q72 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                  have q152 := Oom.fuse_cancel _ _ _ _ _ _ q151 q144 (Int.negSucc 0) (Int.ofNat 1) rfl
                  have q153 := Oom.fuse_both _ _ _ _ _ _ q152 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q154 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q144 (Oom.dot (Int.negSucc 999999999999999999) q72 Oom.dotZ))) (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
                    (shield_eq 1000000000000000000))
                  have q155 := Oom.fuse_pos _ _ _ _ _ _ q153 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q154
                  have q156 := Oom.fuse_neg _ _ _ _ _ _ q150 rfl rfl rfl false false q155
                  have q157 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q146 q156)
                  have q158 := Oom.fuse_cancel _ _ _ _ _ _ q151 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                  have q159 := Oom.fuse_both _ _ _ _ _ _ q158 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q160 := Oom.fuse_pos _ _ _ _ _ _ q159 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q157
                  have q161 := Oom.fuse_neg _ _ _ _ _ _ q142 rfl rfl rfl false false q160
                  have q162 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q132 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R0) Oom.dotZ)))) _
                    (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q161
                  have q163 := Oom.fuse_cancel _ _ _ _ _ _ q19 q72 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
                  have q164 := Oom.fuse_cancel _ _ _ _ _ _ q163 q132 (Int.negSucc 0) (Int.ofNat 1) rfl
                  have q165 := Oom.fuse_both _ _ _ _ _ _ q164 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q166 := Oom.fuse_pos _ _ _ _ _ _ q165 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q162)
                  have q167 := Oom.fuse_neg _ _ _ _ _ _ q138 rfl rfl rfl false false q166
                  have q168 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q134 q167)
                  have q169 := Oom.fuse_cancel _ _ _ _ _ _ q163 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
                  have q170 := Oom.fuse_both _ _ _ _ _ _ q169 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q171 := Oom.fuse_pos _ _ _ _ _ _ q170 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q168
                  have q172 := Oom.fuse_neg _ _ _ _ _ _ q130 rfl rfl rfl false false q171
                  have q173 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q120 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R) Oom.dotZ)))) _
                    (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q172
                  have q174 := Oom.fuse_cancel _ _ _ _ _ _ q19 q72 (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                  have q175 := Oom.fuse_cancel _ _ _ _ _ _ q174 q120 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                  have q176 := Oom.fuse_both _ _ _ _ _ _ q175 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q177 := Oom.fuse_pos _ _ _ _ _ _ q176 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q173)
                  have q178 := Oom.fuse_neg _ _ _ _ _ _ q126 rfl rfl rfl false false q177
                  have q179 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q122 q178)
                  have q180 := Oom.fuse_cancel _ _ _ _ _ _ q174 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                  have q181 := Oom.fuse_both _ _ _ _ _ _ q180 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q182 := Oom.fuse_pos _ _ _ _ _ _ q181 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q179
                  have q183 := Oom.fuse_neg _ _ _ _ _ _ q118 rfl rfl rfl false false q182
                  have q184 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q108 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dS) Oom.dotZ)))) _
                    (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q183
                  have q185 := Oom.fuse_cancel _ _ _ _ _ _ q19 q72 (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                    (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                  have q186 := Oom.fuse_cancel _ _ _ _ _ _ q185 q108 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                  have q187 := Oom.fuse_both _ _ _ _ _ _ q186 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q188 := Oom.fuse_pos _ _ _ _ _ _ q187 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q184)
                  have q189 := Oom.fuse_neg _ _ _ _ _ _ q114 rfl rfl rfl false false q188
                  have q190 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q110 q189)
                  have q191 := Oom.fuse_cancel _ _ _ _ _ _ q185 (Oom.V c.S) (Int.negSucc 0) (Int.ofNat 1) rfl
                  have q192 := Oom.fuse_both _ _ _ _ _ _ q191 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q193 := Oom.fuse_pos _ _ _ _ _ _ q192 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q190
                  have q194 := Oom.fuse_neg _ _ _ _ _ _ q106 rfl rfl rfl false false q193
                  have q195 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q95 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.S) Oom.dotZ)))) _
                    (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q194
                  have q196 := Oom.fuse_cancel _ _ _ _ _ _ q19 q72 (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                    (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                  have q197 := Oom.fuse_cancel _ _ _ _ _ _ q196 q95 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                  have q198 := Oom.fuse_both _ _ _ _ _ _ q197 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q199 := Oom.fuse_pos _ _ _ _ _ _ q198 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q195)
                  have q200 := Oom.fuse_neg _ _ _ _ _ _ q101 rfl rfl rfl false false q199
                  have q201 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q97 q200)
                  have q202 := Oom.fuse_pos _ _ _ _ _ _ q75 rfl rfl rfl true _ q93 q201
                  have q203 := Oom.fuse_cancel _ _ _ _ _ _ q42 q43 (Int.negSucc 0) (Int.negSucc 0) rfl
                  have q204 := Oom.fuse_both _ _ _ _ _ _ q203 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                  have q205 := Oom.fuse_neg _ _ _ _ _ _ q204 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q202
                  let q206 := Oom.dot (Int.negSucc 0) q43 Oom.dotZ
                  have q207 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q43 (Oom.dot (Int.ofNat 10000) q50 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                    (Int.negSucc 0) Oom.dotU q206)) _ q47 q70 q205
                  have q208 := Oom.fuse_cancel _ _ _ _ _ _ q19 q9 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                  have q209 := Oom.fuse_cancel _ _ _ _ _ _ q208 q43 (Int.ofNat 1) (Int.negSucc 0) rfl
                  have q210 := Oom.fuse_both _ _ _ _ _ _ q209 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                  have q211 := Oom.fuse_pos _ _ _ _ _ _ q210 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q207)
                  have q212 := Oom.fuse_neg _ _ _ _ _ _ q46 rfl rfl rfl false false q211
                  have q213 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q37 (Oom.dot (Int.ofNat 1) q43 Oom.dotZ)))) _ q41 q212
                  have q214 := Oom.fuse_cancel _ _ _ _ _ _ q208 q37 (Int.ofNat 1) (Int.negSucc 0) rfl
                  have q215 := Oom.fuse_both _ _ _ _ _ _ q214 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                  have q216 := Oom.fuse_pos _ _ _ _ _ _ q215 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q213)
                  have q217 := Oom.fuse_neg _ _ _ _ _ _ q40 rfl rfl rfl false false q216
                  have q218 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 20000) (Int.ofNat 1)
                  have q219 := Oom.fuse_right _ _ _ _ _ _ q218 q72 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                    (Int.negSucc 19999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                  have q220 := Oom.fuse_cancel _ _ _ _ _ _ q219 q9 (Int.negSucc 19999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                  have q221 := Oom.fuse_both _ _ _ _ _ _ q220 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                  have q222 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                    (Int.ofNat 20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                  have q223 := Oom.fuse_cancel _ _ _ _ _ _ q222 q72 (Int.negSucc 19999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                  have q224 := @Eq.refl ℤ (Int.negSucc 20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                  have q225 := Oom.fuse_both _ _ _ _ _ _ q223 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q224
                  have q226 := Oom.fuse_pos _ _ _ _ _ _ q225 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q88
                  have q227 := Oom.fuse_pos _ _ _ _ _ _ q221 rfl rfl rfl true _ q226 q201
                  have q228 := Oom.fuse_cancel _ _ _ _ _ _ q10 q28 (Int.negSucc 0) (Int.negSucc 0) rfl
                  have q229 := Oom.fuse_both _ _ _ _ _ _ q228 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                  have q230 := Oom.fuse_neg _ _ _ _ _ _ q229 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q227
                  let q231 := Oom.dot (Int.negSucc 0) q28 Oom.dotZ
                  let q232 := Oom.dot (Int.negSucc 0) Oom.dotU q231
                  have q233 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q28 (Oom.dot (Int.ofNat 2) q37 Oom.dotZ)))) (Oom.Miss false q232) _ q34 q217 q230
                  have q234 := Oom.fuse_cancel _ _ _ _ _ _ q20 q28 (Int.ofNat 1) (Int.negSucc 0) rfl
                  have q235 := Oom.fuse_both _ _ _ _ _ _ q234 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                  have q236 := Oom.fuse_pos _ _ _ _ _ _ q235 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q233)
                  have q237 := Oom.fuse_neg _ _ _ _ _ _ q33 rfl rfl rfl false false q236
                  have q240 := fun (q238 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q11 (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (@Format.started c f) (@Oom.Order.restore _ _ _ _
                    (@Oom.Order.step _ _ _ q11 _ _ rfl) q238)
                  have q241 := Oom.fuse_left _ _ _ _ _ _ q8 (Oom.L 1) (Int.negSucc 0) (Int.negSucc 0) rfl
                  have q242 := Oom.fuse_cancel _ _ _ _ _ _ q241 q11 (Int.ofNat 1) (Int.ofNat 1) rfl
                  have q243 := Oom.fuse_both _ _ _ _ _ _ q242 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                  have q244 := Oom.fuse_cancel _ _ _ _ _ _ q19 (Oom.L 1) (Int.negSucc 0) (Int.ofNat 1) rfl
                  have q245 := Oom.fuse_both _ _ _ _ _ _ q244 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                  have q246 := Oom.fuse_pos _ _ _ _ _ _ q245 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 1 rfl 0 (@Eq.refl Bool true)))
                  have q247 := Oom.fuse_neg _ _ _ _ _ _ q243 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q246
                  have q248 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q240 q247)
                  have q249 := Oom.fuse_left _ _ _ _ _ _ q19 q9 (Int.negSucc 19999) (Int.negSucc 19999) rfl
                  have q250 := Oom.fuse_cancel _ _ _ _ _ _ q249 q11 (Int.negSucc 0) (Int.ofNat 1) rfl
                  have q251 := Oom.fuse_both _ _ _ _ _ _ q250 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                  have q252 := Oom.fuse_pos _ _ _ _ _ _ q251 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q227 q248
                  have q253 := Oom.fuse_cancel _ _ _ _ _ _ q12 q31 (Int.negSucc 0) (Int.negSucc 0) rfl
                  have q254 := Oom.fuse_both _ _ _ _ _ _ q253 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                  have q255 := Oom.fuse_neg _ _ _ _ _ _ q254 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q252
                  have q256 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q31 (Oom.dot (Int.ofNat 1) q11 (Oom.dot (Int.ofNat 1) q28 Oom.dotZ))))) (Oom.Miss false (Oom.dot
                    (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q31 Oom.dotZ))) _ (And.left q27) q237 q255
                  have q257 := Oom.fuse_cancel _ _ _ _ _ _ q21 q31 (Int.ofNat 1) (Int.negSucc 0) rfl
                  have q258 := Oom.fuse_both _ _ _ _ _ _ q257 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q259 := Oom.fuse_pos _ _ _ _ _ _ q258 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q256)
                  have q260 := Oom.fuse_left _ _ _ _ _ _ q12 q31 (Int.ofNat 1) (Int.ofNat 1) rfl
                  have q261 := Oom.fuse_cancel _ _ _ _ _ _ q260 q24 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q262 := Oom.fuse_both _ _ _ _ _ _ q261 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q263 := Oom.fuse_neg _ _ _ _ _ _ q262 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q259
                  have q264 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q24 (Oom.dot (Int.ofNat 1) q31 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Format.bus_size c f)) q263
                  have q265 := Oom.fuse_cancel _ _ _ _ _ _ q21 q24 (Int.ofNat 1) (Int.negSucc 0) rfl
                  have q266 := Oom.fuse_both _ _ _ _ _ _ q265 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q267 := Oom.fuse_pos _ _ _ _ _ _ q266 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q264)
                  have q268 := Oom.fuse_left _ _ _ _ _ _ q12 q24 (Int.ofNat 1) (Int.ofNat 1) rfl
                  have q269 := Oom.fuse_cancel _ _ _ _ _ _ q268 q14 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q270 := Oom.fuse_both _ _ _ _ _ _ q269 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q271 := Oom.fuse_neg _ _ _ _ _ _ q270 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q267
                  have q272 := Oom.fuse_left _ _ _ _ _ _ q249 q11 (Int.negSucc 0) (Int.negSucc 0) rfl
                  let q273 := Oom.L t.τ
                  have q274 := Oom.fuse_right _ _ _ _ _ _ q272 q273 (Int.ofNat 1) (Int.ofNat 1) rfl
                  have q275 := Oom.fuse_cancel _ _ _ _ _ _ q274 q25 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q276 := Oom.fuse_both _ _ _ _ _ _ q275 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  let q277 := Oom.L c.M
                  have q278 := Oom.fuse_right _ _ _ _ _ _ q19 q277 (Int.ofNat 1) (Int.ofNat 1) rfl
                  have q279 := Oom.fuse_left _ _ _ _ _ _ q278 q9 (Int.negSucc 19999) (Int.negSucc 19999) rfl
                  have q280 := Oom.fuse_left _ _ _ _ _ _ q279 q11 (Int.negSucc 0) (Int.negSucc 0) rfl
                  have q281 := Oom.fuse_cancel _ _ _ _ _ _ q280 q273 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q282 := Oom.fuse_both _ _ _ _ _ _ q281 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                  have q283 := Oom.fuse_left _ _ _ _ _ _ q19 q277 (Int.ofNat 1) (Int.ofNat 1) rfl
                  have q284 := Oom.fuse_left _ _ _ _ _ _ q283 q9 (Int.negSucc 19999) (Int.negSucc 19999) rfl
                  have q285 := Oom.fuse_cancel _ _ _ _ _ _ q284 q11 (Int.negSucc 0) (Int.ofNat 1) rfl
                  have q286 := Oom.fuse_both _ _ _ _ _ _ q285 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q287 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 19999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                  have q288 := @Eq.refl ℤ (Int.negSucc 19999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998)
                  have q289 := Oom.fuse_both _ _ _ _ _ _ q287 q72 (Int.negSucc 19999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (Int.negSucc 0) q288
                  have q290 := Oom.fuse_cancel _ _ _ _ _ _ q289 q277 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q291 := Oom.fuse_both _ _ _ _ _ _ q290 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q292 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000)
                  have q293 := Oom.fuse_cancel _ _ _ _ _ _ q292 q72 (Int.negSucc 0) (Int.ofNat 1) rfl
                  have q294 := Oom.fuse_both _ _ _ _ _ _ q293 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                  have q295 := Oom.fuse_pos _ _ _ _ _ _ q294 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q88
                  have q296 := Oom.fuse_right _ _ _ _ _ _ q8 q72 (Int.ofNat 1) (Int.negSucc 0) rfl
                  let q297 := Oom.L (2 ^ c.M)
                  have q298 := Oom.fuse_left _ _ _ _ _ _ q296 q297 (Int.ofNat 1) (Int.ofNat 1) rfl
                  have q299 := Oom.fuse_cancel _ _ _ _ _ _ q298 q277 (Int.negSucc 0) (Int.negSucc 0) rfl
                  have q300 := Oom.fuse_both _ _ _ _ _ _ q299 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q301 := Oom.fuse_cancel _ _ _ _ _ _ q19 q72 (Int.negSucc 0) (Int.ofNat 1) rfl
                  have q302 := Oom.fuse_cancel _ _ _ _ _ _ q301 q297 (Int.ofNat 1) (Int.negSucc 0) rfl
                  have q303 := Oom.fuse_both _ _ _ _ _ _ q302 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                  have q304 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q297 (Oom.dot (Int.ofNat 1) q72 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.M)))
                  have q305 := Oom.fuse_pos _ _ _ _ _ _ q303 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q304
                  have q306 := Oom.fuse_neg _ _ _ _ _ _ q300 rfl rfl rfl false false q305
                  have q307 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q277 (Oom.dot (Int.ofNat 1) q297 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Scale.M_upper c)) q306
                  have q308 := Oom.fuse_pos _ _ _ _ _ _ q291 rfl rfl rfl true _ q295 (Oom.FM.Forward.toHolds _ _ q307)
                  have q309 := Oom.fuse_left _ _ _ _ _ _ q219 q277 (Int.ofNat 1) (Int.ofNat 1) rfl
                  have q310 := Oom.fuse_cancel _ _ _ _ _ _ q309 q9 (Int.negSucc 19999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                  have q311 := Oom.fuse_both _ _ _ _ _ _ q310 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q312 := Oom.fuse_pos _ _ _ _ _ _ q311 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q308 q201
                  have q313 := Oom.fuse_pos _ _ _ _ _ _ q286 rfl rfl rfl true _ q312 q248
                  have q314 := Oom.fuse_pos _ _ _ _ _ _ q282 rfl rfl rfl true _ q313 (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_leRow _ _ (@small c f t)))
                  have q315 := Oom.fuse_right _ _ _ _ _ _ q8 q273 (Int.ofNat 1) (Int.negSucc 0) rfl
                  let q316 := Oom.L (Nat.clog 2 (Nat.card q6.ty))
                  have q317 := Oom.fuse_left _ _ _ _ _ _ q315 q316 (Int.ofNat 1) (Int.ofNat 1) rfl
                  have q318 := Oom.fuse_cancel _ _ _ _ _ _ q317 q25 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q319 := Oom.fuse_both _ _ _ _ _ _ q318 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q320 := Oom.fuse_cancel _ _ _ _ _ _ q19 q273 (Int.negSucc 0) (Int.ofNat 1) rfl
                  let q321 := Oom.L (Nat.card q6.ty)
                  have q322 := Oom.fuse_cancel _ _ _ _ _ _ q320 q321 (Int.ofNat 1) (Int.negSucc 0) rfl
                  have q323 := Oom.fuse_both _ _ _ _ _ _ q322 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                  have q324 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q321 (Oom.dot (Int.ofNat 1) q273 Oom.dotZ))) (Oom.Laws.L_leRow _ _ (@hosts c f t))
                  have q325 := Oom.fuse_pos _ _ _ _ _ _ q323 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q324
                  have q326 := Oom.fuse_left _ _ _ _ _ _ q315 q321 (Int.ofNat 1) (Int.ofNat 1) rfl
                  have q327 := Oom.fuse_cancel _ _ _ _ _ _ q326 q316 (Int.negSucc 0) (Int.negSucc 0) rfl
                  have q328 := Oom.fuse_both _ _ _ _ _ _ q327 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q329 := Oom.fuse_neg _ _ _ _ _ _ q328 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q325
                  have q330 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q316 (Oom.dot (Int.ofNat 1) q321 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.C.self _)) q329
                  have q331 := Oom.fuse_cancel _ _ _ _ _ _ q320 q316 (Int.ofNat 1) (Int.negSucc 0) rfl
                  have q332 := Oom.fuse_both _ _ _ _ _ _ q331 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                  have q333 := Oom.fuse_pos _ _ _ _ _ _ q332 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q330)
                  have q334 := Oom.fuse_neg _ _ _ _ _ _ q319 rfl rfl rfl false false q333
                  have q335 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q25 (Oom.dot (Int.ofNat 1) q316 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _
                    (@Circuit.width_alpha q6))) q334
                  have q336 := Oom.fuse_pos _ _ _ _ _ _ q276 rfl rfl rfl true _ q314 (Oom.FM.Forward.toHolds _ _ q335)
                  have q337 := Oom.fuse_left _ _ _ _ _ _ q12 q25 (Int.ofNat 1) (Int.ofNat 1) rfl
                  have q338 := Oom.fuse_cancel _ _ _ _ _ _ q337 q14 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q339 := Oom.fuse_both _ _ _ _ _ _ q338 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q340 := Oom.fuse_neg _ _ _ _ _ _ q339 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q336
                  have q341 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q14 (Oom.dot (Int.ofNat 1) q24 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                    (Int.negSucc 0) q14 (Oom.dot (Int.ofNat 1) q25 Oom.dotZ)))) _ q26 q271 q340
                  have q342 := Oom.fuse_pos _ _ _ _ _ _ q23 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q341)
                  have q343 := Oom.fuse_neg _ _ _ _ _ _ q18 rfl rfl rfl false false q342
                  have q344 := Oom.fuse_cancel _ _ _ _ _ _ q19 q9 (Int.ofNat 20000) (Int.negSucc 19999) rfl
                  have q345 := Oom.fuse_cancel _ _ _ _ _ _ q344 q11 (Int.ofNat 1) (Int.negSucc 0) rfl
                  have q346 := Oom.fuse_right _ _ _ _ _ _ q345 q273 (Int.negSucc 99) (Int.negSucc 99) rfl
                  have q347 := Oom.fuse_cancel _ _ _ _ _ _ q346 q16 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                  have q348 := Oom.fuse_both _ _ _ _ _ _ q347 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                  have q349 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 100) (Int.ofNat 1899)
                  have q350 := Oom.fuse_cancel _ _ _ _ _ _ q349 q273 (Int.negSucc 99) (Int.ofNat 1) rfl
                  have q351 := Oom.fuse_both _ _ _ _ _ _ q350 Oom.dotU (Int.ofNat 1) (Int.negSucc 18) (Int.negSucc 0) rfl
                  have q354 := fun (q352 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q273 (Oom.dot (Int.negSucc 0) (Oom.L (shield 1000000)) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (@ample c f t)
                    (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q273 _ _ rfl) q352)
                  have q355 := Oom.fuse_cancel _ _ _ _ _ _ q19 (Oom.L (shield 1000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                  have q356 := Oom.fuse_both _ _ _ _ _ _ q355 Oom.dotU (Int.ofNat 19) (Int.negSucc 18) (Int.ofNat 0) rfl
                  have q357 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 18) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 1000000)) Oom.dotZ)) (Oom.Laws.L_num_lo _ _ (shield_eq 1000000) 19 rfl)
                  have q358 := Oom.fuse_pos _ _ _ _ _ _ q356 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q357
                  have q359 := Oom.fuse_left _ _ _ _ _ _ q8 (Oom.L (shield 1000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                  have q360 := Oom.fuse_cancel _ _ _ _ _ _ q359 q273 (Int.ofNat 1) (Int.ofNat 1) rfl
                  have q361 := Oom.fuse_both _ _ _ _ _ _ q360 Oom.dotU (Int.ofNat 0) (Int.negSucc 18) (Int.ofNat 19) (@Eq.refl ℤ (Int.ofNat 19))
                  have q362 := Oom.fuse_neg _ _ _ _ _ _ q361 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q358
                  have q363 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q354 q362)
                  have q364 := Oom.fuse_pos _ _ _ _ _ _ q351 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q363
                  let q366 := Oom.L q5
                  have q369 := Oom.fuse_right _ _ _ _ _ _ q8 q9 (Int.negSucc 19999) (Int.ofNat 20000) rfl
                  have q370 := Oom.fuse_right _ _ _ _ _ _ q369 q11 (Int.negSucc 0) (Int.ofNat 1) rfl
                  have q371 := Oom.fuse_right _ _ _ _ _ _ q370 q273 (Int.negSucc 99) (Int.ofNat 100) rfl
                  have q372 := Oom.fuse_left _ _ _ _ _ _ q371 q366 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                  have q373 := Oom.fuse_cancel _ _ _ _ _ _ q372 q16 (Int.ofNat 1) (Int.ofNat 1) rfl
                  have q374 := Oom.fuse_both _ _ _ _ _ _ q373 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                  have q375 := Oom.fuse_left _ _ _ _ _ _ q369 q28 (Int.negSucc 0) (Int.negSucc 0) rfl
                  have q376 := Oom.fuse_right _ _ _ _ _ _ q375 q11 (Int.negSucc 0) (Int.ofNat 1) rfl
                  have q377 := Oom.fuse_right _ _ _ _ _ _ q376 q273 (Int.negSucc 99) (Int.ofNat 100) (@Eq.refl ℤ (Int.ofNat 100))
                  let q378 := Oom.L q3
                  have q379 := Oom.fuse_left _ _ _ _ _ _ q377 q378 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                  have q380 := Oom.fuse_cancel _ _ _ _ _ _ q379 q366 (Int.ofNat 1) (Int.ofNat 1) rfl
                  have q381 := Oom.fuse_both _ _ _ _ _ _ q380 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                  have q382 := Oom.fuse_left _ _ _ _ _ _ q19 q9 (Int.ofNat 20000) (Int.ofNat 20000) rfl
                  have q383 := Oom.fuse_left _ _ _ _ _ _ q382 q28 (Int.negSucc 0) (Int.negSucc 0) rfl
                  have q384 := Oom.fuse_cancel _ _ _ _ _ _ q383 q11 (Int.ofNat 1) (Int.negSucc 0) rfl
                  have q385 := Oom.fuse_cancel _ _ _ _ _ _ q384 q273 (Int.ofNat 100) (Int.negSucc 99) (@Eq.refl ℤ (Int.ofNat 0))
                  have q386 := Oom.fuse_cancel _ _ _ _ _ _ q385 q378 (Int.negSucc 0) (Int.ofNat 1) rfl
                  have q387 := Oom.fuse_both _ _ _ _ _ _ q386 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                  have q388 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ q4) _ (@Eq.refl ℕ 2) (@Eq.refl Bool true)
                  have q389 := Oom.fuse_right _ _ _ _ _ _ q35 q9 (Int.negSucc 19999) (Int.ofNat 10000) rfl
                  have q390 := Oom.fuse_left _ _ _ _ _ _ q389 q37 (Int.negSucc 1) (Int.negSucc 0) rfl
                  have q391 := Oom.fuse_cancel _ _ _ _ _ _ q390 q28 (Int.ofNat 1) (Int.ofNat 1) rfl
                  have q392 := Oom.fuse_both _ _ _ _ _ _ q391 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q395 := fun (q393 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q37 q206))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.h_eq c))) (@Oom.Order.restore _ _ _ _
                    (@Oom.Order.step _ _ q43 q37 _ q206 rfl) q393)
                  have q396 := Oom.fuse_right _ _ _ _ _ _ q8 q9 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                  have q397 := Oom.fuse_left _ _ _ _ _ _ q396 q43 (Int.negSucc 0) (Int.negSucc 0) rfl
                  have q398 := Oom.fuse_cancel _ _ _ _ _ _ q397 q37 (Int.ofNat 1) (Int.ofNat 1) rfl
                  have q399 := Oom.fuse_both _ _ _ _ _ _ q398 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q400 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.p ^ shield 10000)) _ (shield_eq 10000) (@Eq.refl Bool true)
                  have q401 := Oom.fuse_right _ _ _ _ _ _ q48 q9 (Int.negSucc 9999) (Int.ofNat 1) rfl
                  have q402 := Oom.fuse_left _ _ _ _ _ _ q401 q50 (Int.negSucc 9999) (Int.negSucc 0) rfl
                  have q403 := Oom.fuse_cancel _ _ _ _ _ _ q402 q43 (Int.ofNat 1) (Int.ofNat 1) rfl
                  have q404 := Oom.fuse_both _ _ _ _ _ _ q403 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q407 := fun (q405 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q50 (Oom.dot (Int.negSucc 0) q56 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.p_eq c)))
                    (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q56 q50 _ _ rfl) q405)
                  have q408 := Oom.fuse_right _ _ _ _ _ _ q8 q9 (Int.negSucc 0) (Int.ofNat 1) rfl
                  have q409 := Oom.fuse_left _ _ _ _ _ _ q408 q56 (Int.negSucc 0) (Int.negSucc 0) rfl
                  have q410 := Oom.fuse_cancel _ _ _ _ _ _ q409 q50 (Int.ofNat 1) (Int.ofNat 1) rfl
                  have q411 := Oom.fuse_both _ _ _ _ _ _ q410 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q412 := Oom.fuse_cancel _ _ _ _ _ _ q19 q9 (Int.ofNat 1) (Int.negSucc 0) rfl
                  have q413 := Oom.fuse_cancel _ _ _ _ _ _ q412 q56 (Int.negSucc 0) (Int.ofNat 1) rfl
                  have q414 := Oom.fuse_both _ _ _ _ _ _ q413 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                  have q415 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q56 (Oom.dot (Int.negSucc 0) q9 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dp)))
                  have q416 := Oom.fuse_pos _ _ _ _ _ _ q414 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q415
                  have q417 := Oom.fuse_neg _ _ _ _ _ _ q411 rfl rfl rfl false false q416
                  have q418 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q407 q417)
                  have q419 := Oom.fuse_cancel _ _ _ _ _ _ q412 q50 (Int.negSucc 0) (Int.ofNat 1) rfl
                  have q420 := Oom.fuse_both _ _ _ _ _ _ q419 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                  have q421 := Oom.fuse_pos _ _ _ _ _ _ q420 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q418
                  have q422 := Oom.fuse_neg _ _ _ _ _ _ q404 rfl rfl rfl false false q421
                  have q423 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q43 (Oom.dot (Int.negSucc 9999) q50 Oom.dotZ)))) _ q400 q422
                  have q424 := Oom.fuse_cancel _ _ _ _ _ _ q19 q9 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                  have q425 := Oom.fuse_cancel _ _ _ _ _ _ q424 q43 (Int.negSucc 0) (Int.ofNat 1) rfl
                  have q426 := Oom.fuse_both _ _ _ _ _ _ q425 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                  have q427 := Oom.fuse_pos _ _ _ _ _ _ q426 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q423)
                  have q428 := Oom.fuse_neg _ _ _ _ _ _ q399 rfl rfl rfl false false q427
                  have q429 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q395 q428)
                  have q430 := Oom.fuse_cancel _ _ _ _ _ _ q424 q37 (Int.negSucc 0) (Int.ofNat 1) rfl
                  have q431 := Oom.fuse_both _ _ _ _ _ _ q430 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                  have q432 := Oom.fuse_pos _ _ _ _ _ _ q431 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q429
                  have q433 := Oom.fuse_neg _ _ _ _ _ _ q392 rfl rfl rfl false false q432
                  have q434 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q28 (Oom.dot (Int.negSucc 1) q37 Oom.dotZ)))) _ q388 q433
                  have q435 := Oom.fuse_cancel _ _ _ _ _ _ q344 q28 (Int.negSucc 0) (Int.ofNat 1) rfl
                  have q436 := Oom.fuse_both _ _ _ _ _ _ q435 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                  have q437 := Oom.fuse_pos _ _ _ _ _ _ q436 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q434)
                  have q438 := Oom.fuse_cancel _ _ _ _ _ _ q8 q11 (Int.negSucc 0) (Int.negSucc 0) rfl
                  have q439 := Oom.fuse_right _ _ _ _ _ _ q438 q273 (Int.negSucc 99) (Int.ofNat 100) rfl
                  let q440 := Oom.L q2
                  have q441 := Oom.fuse_left _ _ _ _ _ _ q439 q440 (Int.negSucc 0) (Int.negSucc 0) rfl
                  have q442 := Oom.fuse_cancel _ _ _ _ _ _ q441 q378 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                  have q443 := Oom.fuse_both _ _ _ _ _ _ q442 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                  have q444 := Oom.fuse_cancel _ _ _ _ _ _ q19 q273 (Int.ofNat 100) (Int.negSucc 99) rfl
                  have q445 := Oom.fuse_cancel _ _ _ _ _ _ q444 q440 (Int.negSucc 0) (Int.ofNat 1) rfl
                  have q446 := Oom.fuse_both _ _ _ _ _ _ q445 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                  have q447 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ q2) _ (shield_eq 100) (@Eq.refl Bool true)
                  have q448 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q440 (Oom.dot (Int.negSucc 99) q273 Oom.dotZ))) q447
                  have q449 := Oom.fuse_pos _ _ _ _ _ _ q446 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q448
                  have q450 := Oom.fuse_neg _ _ _ _ _ _ q443 rfl rfl rfl false false q449
                  have q451 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 100) (Int.ofNat 1901)
                  have q452 := Oom.fuse_cancel _ _ _ _ _ _ q451 q273 (Int.negSucc 99) (Int.ofNat 1) rfl
                  have q453 := Oom.fuse_both _ _ _ _ _ _ q452 Oom.dotU (Int.negSucc 0) (Int.negSucc 18) (Int.negSucc 0) rfl
                  have q454 := Oom.fuse_pos _ _ _ _ _ _ q453 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q363
                  have q455 := Oom.fuse_right _ _ _ _ _ _ q19 q273 (Int.negSucc 99) (Int.negSucc 99) rfl
                  have q456 := Oom.fuse_cancel _ _ _ _ _ _ q455 q440 (Int.negSucc 0) (Int.ofNat 1) rfl
                  have q457 := Oom.fuse_both _ _ _ _ _ _ q456 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                  have q458 := Oom.fuse_pos _ _ _ _ _ _ q457 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q454 q448
                  let q459 := Oom.dot (Int.negSucc 0) q11 Oom.dotZ
                  let q460 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q378 (Oom.dot (Int.negSucc 99) q273 q459))
                  have q461 := Oom.FM.Forward.constImp (Oom.Miss false q460) _ q458
                  have q462 := Oom.fuse_cancel _ _ _ _ _ _ q19 q11 (Int.negSucc 0) (Int.ofNat 1) rfl
                  have q463 := Oom.fuse_both _ _ _ _ _ _ q462 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                  have q464 := Oom.fuse_pos _ _ _ _ _ _ q463 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q248
                  have q465 := Oom.FM.Forward.constImp (Oom.Miss false q460) _ q464
                  have q466 := Oom.FM.Forward.lift3 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q378 (Oom.dot (Int.negSucc 0) q440 q459)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                    (Int.negSucc 0) q440 Oom.dotZ))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q459)) _ (Oom.Laws.L_mulRow_lo _ _ _ (@Eq.refl ℕ q3)) q450 q461 q465
                  have q467 := Oom.fuse_pos _ _ _ _ _ _ q387 rfl rfl rfl true _ q437 (Oom.FM.Forward.toHolds _ _ q466)
                  have q468 := Oom.fuse_neg _ _ _ _ _ _ q381 rfl rfl rfl false false q467
                  have q469 := Oom.fuse_right _ _ _ _ _ _ q19 q11 (Int.negSucc 0) (Int.negSucc 0) rfl
                  have q470 := Oom.fuse_right _ _ _ _ _ _ q469 q273 (Int.negSucc 99) (Int.negSucc 99) rfl
                  have q471 := Oom.fuse_cancel _ _ _ _ _ _ q470 q378 (Int.negSucc 0) (Int.ofNat 1) rfl
                  have q472 := Oom.fuse_both _ _ _ _ _ _ q471 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                  have q473 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 100) (Int.ofNat 1)
                  have q474 := Oom.fuse_left _ _ _ _ _ _ q473 q11 (Int.negSucc 0) (Int.negSucc 0) rfl
                  have q475 := Oom.fuse_cancel _ _ _ _ _ _ q474 q273 (Int.negSucc 99) (Int.ofNat 1) rfl
                  have q476 := Oom.fuse_both _ _ _ _ _ _ q475 Oom.dotU (Int.negSucc 0) (Int.negSucc 18) (Int.negSucc 1900) rfl
                  have q477 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1901)
                  have q478 := Oom.fuse_cancel _ _ _ _ _ _ q477 q11 (Int.negSucc 0) (Int.ofNat 1) rfl
                  have q479 := Oom.fuse_both _ _ _ _ _ _ q478 Oom.dotU (Int.negSucc 1900) (Int.ofNat 0) (Int.negSucc 0) rfl
                  have q480 := Oom.fuse_pos _ _ _ _ _ _ q479 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q248
                  have q481 := Oom.fuse_pos _ _ _ _ _ _ q476 rfl rfl rfl false _ q480 q363
                  have q482 := Oom.fuse_pos _ _ _ _ _ _ q472 rfl rfl rfl false _ q481 (Oom.FM.Forward.toHolds _ _ q466)
                  let q483 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q366 (Oom.dot (Int.negSucc 99) q273 (Oom.dot (Int.negSucc 0) q11 (Oom.dot (Int.negSucc 19999) q9 Oom.dotZ))))
                  have q484 := Oom.FM.Forward.constImp (Oom.Miss false q483) _ q482
                  have q485 := Oom.fuse_right _ _ _ _ _ _ q19 q9 (Int.negSucc 19999) (Int.negSucc 19999) rfl
                  have q486 := Oom.fuse_cancel _ _ _ _ _ _ q485 q28 (Int.negSucc 0) (Int.ofNat 1) rfl
                  have q487 := Oom.fuse_both _ _ _ _ _ _ q486 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                  have q488 := Oom.fuse_pos _ _ _ _ _ _ q225 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q88
                  have q489 := Oom.fuse_pos _ _ _ _ _ _ q221 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q488 q201
                  have q490 := Oom.fuse_pos _ _ _ _ _ _ q487 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q489 (Oom.FM.Forward.toHolds _ _ q434)
                  have q491 := Oom.FM.Forward.constImp (Oom.Miss false q483) _ q490
                  have q492 := Oom.FM.Forward.lift3 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q366 (Oom.dot (Int.negSucc 0) q378 q231)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                    (Int.negSucc 0) q378 Oom.dotZ))) (Oom.Miss false q232) _ (Oom.Laws.L_mulRow_lo _ _ _ (@Eq.refl ℕ q5)) q468 q484 q491
                  have q493 := Oom.fuse_cancel _ _ _ _ _ _ q345 q273 (Int.ofNat 100) (Int.negSucc 99) rfl
                  have q494 := Oom.fuse_cancel _ _ _ _ _ _ q493 q366 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                  have q495 := Oom.fuse_both _ _ _ _ _ _ q494 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q496 := Oom.fuse_pos _ _ _ _ _ _ q495 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q492)
                  have q497 := Oom.fuse_neg _ _ _ _ _ _ q374 rfl rfl rfl true true q496
                  have q501 := fun (q1 : Nat.lt q5 (width (f.B × q6.ty))) => have q368 := (fun (q365 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q16 (Oom.dot (Int.negSucc 0) q366 Oom.dotZ)))) => And.left
                    (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q366 q16 _ _ rfl) q365) :); have q498 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q368 q497) :);
                    have q499 := (Oom.fuse_pos _ _ _ _ _ _ q348 rfl rfl rfl false _ q364 q498 :);
                    (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q16 (Oom.dot (Int.ofNat 1) q14 Oom.dotZ)))) _ q7 q343 q499 :)
                  exact Nat.le_of_not_gt q501)
  D := t.D
  dirs := t.dirs
  J := alphabet t.Slots
  slots := by
    change Nat.card t.Slots ≤ _
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := t.τ ^ shield 100
     let q3 := q2 * f.progress
     let q4 := Nat.card (t.g.C.ty × Vec t.k × f.J.ty)
     have q5 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
     let q6 := Oom.L f.progress
     have q7 := Oom.fuse_right _ _ _ _ _ _ q5 q6 (Int.ofNat 1) (Int.negSucc 0) rfl
     let q8 := Oom.L t.τ
     have q9 := Oom.fuse_right _ _ _ _ _ _ q7 q8 (Int.ofNat 2) (Int.negSucc 1) rfl
     let q10 := Nat.card (Vec t.k × f.J.ty)
     let q11 := Oom.L (Nat.card t.g.C.ty * q10)
     have q12 := Oom.fuse_left _ _ _ _ _ _ q9 q11 (Int.ofNat 1) (Int.ofNat 1) rfl
     let q13 := Oom.L q4
     have q14 := Oom.fuse_cancel _ _ _ _ _ _ q12 q13 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q15 := Oom.fuse_both _ _ _ _ _ _ q14 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q16 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
     have q17 := Oom.fuse_cancel _ _ _ _ _ _ q16 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q18 := Oom.fuse_cancel _ _ _ _ _ _ q17 q8 (Int.negSucc 1) (Int.ofNat 2) rfl
     have q19 := Oom.fuse_cancel _ _ _ _ _ _ q18 q11 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q20 := Oom.fuse_both _ _ _ _ _ _ q19 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     let q22 := Oom.L q10
     let q23 := Oom.L (Nat.card t.g.C.ty)
     have q26 := fun (q21 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q11 (Oom.dot (Int.ofNat 1) q22 (Oom.dot (Int.ofNat 1) q23 Oom.dotZ))))) (q24 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
       (Int.negSucc 0) q11 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ q10 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q11 _ _ _ (@Oom.Order.step _ _ q23 q22 _ _ rfl) rfl) q21) q24
     have q27 := Oom.fuse_left _ _ _ _ _ _ q9 q23 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q28 := Oom.fuse_left _ _ _ _ _ _ q27 q22 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
     have q29 := Oom.fuse_cancel _ _ _ _ _ _ q28 q11 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q30 := Oom.fuse_both _ _ _ _ _ _ q29 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q31 := Oom.fuse_both _ _ _ _ _ _ q17 q8 (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q32 := Oom.fuse_left _ _ _ _ _ _ q31 q23 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q33 := Oom.fuse_cancel _ _ _ _ _ _ q32 q22 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q34 := Oom.fuse_both _ _ _ _ _ _ q33 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q35 := Oom.fuse_cancel _ _ _ _ _ _ q16 q8 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q36 := Oom.fuse_cancel _ _ _ _ _ _ q35 q23 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q37 := Oom.fuse_both _ _ _ _ _ _ q36 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q38 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q23 (Oom.dot (Int.ofNat 1) q8 Oom.dotZ))) (Oom.Laws.L_leRow _ _ (@seats c f t))
     have q39 := Oom.fuse_pos _ _ _ _ _ _ q37 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q38
     have q40 := Oom.fuse_right _ _ _ _ _ _ q7 q8 (Int.ofNat 1) (Int.negSucc 0) rfl
     let q41 := Oom.L (Nat.card (Vec t.k) * Nat.card f.J.ty)
     have q42 := Oom.fuse_left _ _ _ _ _ _ q40 q41 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q43 := Oom.fuse_cancel _ _ _ _ _ _ q42 q22 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q44 := Oom.fuse_both _ _ _ _ _ _ q43 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     let q46 := Oom.L (Nat.card f.J.ty)
     let q47 := Oom.L (Nat.card (Vec t.k))
     have q50 := fun (q45 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q41 (Oom.dot (Int.ofNat 1) q46 (Oom.dot (Int.ofNat 1) q47 Oom.dotZ))))) (q48 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
       (Int.negSucc 0) q41 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q41 _ _ _ (@Oom.Order.step _ _ q47 q46 _ _ rfl) rfl) q45) q48
     have q51 := Oom.fuse_left _ _ _ _ _ _ q40 q47 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q52 := Oom.fuse_left _ _ _ _ _ _ q51 q46 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
     have q53 := Oom.fuse_cancel _ _ _ _ _ _ q52 q41 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q54 := Oom.fuse_both _ _ _ _ _ _ q53 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q55 := Oom.fuse_left _ _ _ _ _ _ q17 q8 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q56 := Oom.fuse_left _ _ _ _ _ _ q55 q47 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q57 := Oom.fuse_cancel _ _ _ _ _ _ q56 q46 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q58 := Oom.fuse_both _ _ _ _ _ _ q57 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q59 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (card_vector t.k))
     have q60 := Oom.fuse_right _ _ _ _ _ _ q5 q8 (Int.ofNat 1) (Int.negSucc 0) rfl
     let q61 := Oom.L (2 ^ t.k)
     have q62 := Oom.fuse_left _ _ _ _ _ _ q60 q61 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q63 := Oom.fuse_cancel _ _ _ _ _ _ q62 q47 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q64 := Oom.fuse_both _ _ _ _ _ _ q63 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q65 := Oom.fuse_cancel _ _ _ _ _ _ q35 q61 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q66 := Oom.fuse_both _ _ _ _ _ _ q65 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q67 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q61 (Oom.dot (Int.ofNat 1) q8 Oom.dotZ))) (Oom.Laws.L_leRow _ _ (@pack c f t))
     have q68 := Oom.fuse_pos _ _ _ _ _ _ q66 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q67
     have q69 := Oom.fuse_neg _ _ _ _ _ _ q64 rfl rfl rfl false false q68
     have q70 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q47 (Oom.dot (Int.ofNat 1) q61 Oom.dotZ)))) _ q59 q69
     have q71 := Oom.fuse_cancel _ _ _ _ _ _ q35 q47 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q72 := Oom.fuse_both _ _ _ _ _ _ q71 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q73 := Oom.fuse_pos _ _ _ _ _ _ q72 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q70)
     have q74 := Oom.fuse_pos _ _ _ _ _ _ q58 rfl rfl rfl true _ q73 (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_leRow _ _ (@Format.slots c f)))
     have q75 := Oom.fuse_neg _ _ _ _ _ _ q54 rfl rfl rfl false false q74
     have q76 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 20)
     have q77 := Oom.fuse_cancel _ _ _ _ _ _ q76 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q78 := Oom.fuse_both _ _ _ _ _ _ q77 Oom.dotU (Int.negSucc 19) (Int.ofNat 0) (Int.negSucc 0) rfl
     have q81 := fun (q79 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q6 (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (@Format.started c f) (@Oom.Order.restore _ _ _ _
       (@Oom.Order.step _ _ _ q6 _ _ rfl) q79)
     have q82 := Oom.fuse_left _ _ _ _ _ _ q5 (Oom.L 1) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q83 := Oom.fuse_cancel _ _ _ _ _ _ q82 q6 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q84 := Oom.fuse_both _ _ _ _ _ _ q83 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q85 := Oom.fuse_cancel _ _ _ _ _ _ q16 (Oom.L 1) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q86 := Oom.fuse_both _ _ _ _ _ _ q85 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q87 := Oom.fuse_pos _ _ _ _ _ _ q86 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 1 rfl 0 (@Eq.refl Bool true)))
     have q88 := Oom.fuse_neg _ _ _ _ _ _ q84 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q87
     have q89 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q81 q88)
     have q90 := Oom.fuse_pos _ _ _ _ _ _ q78 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q89
     have q93 := fun (q91 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q8 (Oom.dot (Int.negSucc 0) (Oom.L (shield 1000000)) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (@ample c f t) (@Oom.Order.restore _ _ _ _
       (@Oom.Order.step _ _ _ q8 _ _ rfl) q91)
     have q94 := Oom.fuse_cancel _ _ _ _ _ _ q16 (Oom.L (shield 1000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q95 := Oom.fuse_both _ _ _ _ _ _ q94 Oom.dotU (Int.ofNat 19) (Int.negSucc 18) (Int.ofNat 0) rfl
     have q96 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 18) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 1000000)) Oom.dotZ)) (Oom.Laws.L_num_lo _ _ (shield_eq 1000000) 19 rfl)
     have q97 := Oom.fuse_pos _ _ _ _ _ _ q95 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q96
     have q98 := Oom.fuse_left _ _ _ _ _ _ q5 (Oom.L (shield 1000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q99 := Oom.fuse_cancel _ _ _ _ _ _ q98 q8 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q100 := Oom.fuse_both _ _ _ _ _ _ q99 Oom.dotU (Int.ofNat 0) (Int.negSucc 18) (Int.ofNat 19) (@Eq.refl ℤ (Int.ofNat 19))
     have q101 := Oom.fuse_neg _ _ _ _ _ _ q100 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q97
     have q102 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q93 q101)
     have q103 := Oom.fuse_left _ _ _ _ _ _ q16 q6 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q104 := Oom.fuse_cancel _ _ _ _ _ _ q103 q8 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q105 := Oom.fuse_both _ _ _ _ _ _ q104 Oom.dotU (Int.negSucc 0) (Int.negSucc 18) (Int.negSucc 19) rfl
     have q106 := Oom.fuse_pos _ _ _ _ _ _ q105 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q90 q102
     have q107 := Oom.fuse_cancel _ _ _ _ _ _ q40 q41 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q108 := Oom.fuse_both _ _ _ _ _ _ q107 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q109 := Oom.fuse_neg _ _ _ _ _ _ q108 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q106
     have q110 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q50 q75 q109)
     have q111 := Oom.fuse_cancel _ _ _ _ _ _ q17 q8 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q112 := Oom.fuse_cancel _ _ _ _ _ _ q111 q41 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q113 := Oom.fuse_both _ _ _ _ _ _ q112 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q114 := Oom.fuse_pos _ _ _ _ _ _ q113 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q110
     have q115 := Oom.fuse_neg _ _ _ _ _ _ q44 rfl rfl rfl false false q114
     have q116 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q22 (Oom.dot (Int.ofNat 1) q41 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q10 _ (@Oom.eq_le q10 _ (@Nat.card_prod _ _))) q115
     have q117 := Oom.fuse_pos _ _ _ _ _ _ q34 rfl rfl rfl true _ q39 (Oom.FM.Forward.toHolds _ _ q116)
     have q118 := Oom.fuse_neg _ _ _ _ _ _ q30 rfl rfl rfl false false q117
     have q119 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 1)
     have q120 := Oom.fuse_left _ _ _ _ _ _ q119 q6 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q121 := Oom.fuse_cancel _ _ _ _ _ _ q120 q8 (Int.negSucc 1) (Int.ofNat 1) rfl
     have q122 := Oom.fuse_both _ _ _ _ _ _ q121 Oom.dotU (Int.negSucc 0) (Int.negSucc 18) (Int.negSucc 38) rfl
     have q123 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 39)
     have q124 := Oom.fuse_cancel _ _ _ _ _ _ q123 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q125 := Oom.fuse_both _ _ _ _ _ _ q124 Oom.dotU (Int.negSucc 38) (Int.ofNat 0) (Int.negSucc 0) rfl
     have q126 := Oom.fuse_pos _ _ _ _ _ _ q125 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q89
     have q127 := Oom.fuse_pos _ _ _ _ _ _ q122 rfl rfl rfl true _ q126 q102
     have q128 := Oom.fuse_cancel _ _ _ _ _ _ q9 q11 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q129 := Oom.fuse_both _ _ _ _ _ _ q128 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q130 := Oom.fuse_neg _ _ _ _ _ _ q129 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q127
     have q131 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q26 q118 q130)
     have q132 := Oom.fuse_pos _ _ _ _ _ _ q20 rfl rfl rfl true _ Oom.miss_zero q131
     have q133 := Oom.fuse_neg _ _ _ _ _ _ q15 rfl rfl rfl false false q132
     have q134 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 98)
     have q135 := Oom.fuse_cancel _ _ _ _ _ _ q134 q6 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q136 := Oom.fuse_both _ _ _ _ _ _ q135 q8 (Int.ofNat 2) (Int.negSucc 99) (Int.negSucc 0) rfl
     have q137 := Oom.fuse_cancel _ _ _ _ _ _ q136 q13 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q138 := Oom.fuse_both _ _ _ _ _ _ q137 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q139 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 19)
     have q140 := Oom.fuse_cancel _ _ _ _ _ _ q139 q8 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q141 := Oom.fuse_both _ _ _ _ _ _ q140 Oom.dotU (Int.ofNat 0) (Int.negSucc 18) (Int.negSucc 0) rfl
     have q142 := Oom.fuse_pos _ _ _ _ _ _ q141 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q102
     let q144 := Oom.L q3
     have q147 := Oom.fuse_right _ _ _ _ _ _ q5 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q148 := Oom.fuse_right _ _ _ _ _ _ q147 q8 (Int.negSucc 99) (Int.ofNat 100) rfl
     have q149 := Oom.fuse_left _ _ _ _ _ _ q148 q144 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q150 := Oom.fuse_cancel _ _ _ _ _ _ q149 q13 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q151 := Oom.fuse_both _ _ _ _ _ _ q150 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q152 := Oom.fuse_cancel _ _ _ _ _ _ q16 q6 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q153 := Oom.fuse_cancel _ _ _ _ _ _ q152 q8 (Int.ofNat 100) (Int.negSucc 99) rfl
     have q154 := Oom.fuse_cancel _ _ _ _ _ _ q153 q144 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q155 := Oom.fuse_both _ _ _ _ _ _ q154 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q156 := Oom.fuse_cancel _ _ _ _ _ _ q5 q6 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q157 := Oom.fuse_right _ _ _ _ _ _ q156 q8 (Int.negSucc 99) (Int.ofNat 100) rfl
     let q158 := Oom.L q2
     have q159 := Oom.fuse_left _ _ _ _ _ _ q157 q158 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q160 := Oom.fuse_cancel _ _ _ _ _ _ q159 q144 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q161 := Oom.fuse_both _ _ _ _ _ _ q160 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q162 := Oom.fuse_cancel _ _ _ _ _ _ q16 q8 (Int.ofNat 100) (Int.negSucc 99) rfl
     have q163 := Oom.fuse_cancel _ _ _ _ _ _ q162 q158 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q164 := Oom.fuse_both _ _ _ _ _ _ q163 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q165 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ q2) _ (shield_eq 100) (@Eq.refl Bool true)
     have q166 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q158 (Oom.dot (Int.negSucc 99) q8 Oom.dotZ))) q165
     have q167 := Oom.fuse_pos _ _ _ _ _ _ q164 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q166
     have q168 := Oom.fuse_neg _ _ _ _ _ _ q161 rfl rfl rfl false false q167
     have q169 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 100) (Int.ofNat 1901)
     have q170 := Oom.fuse_cancel _ _ _ _ _ _ q169 q8 (Int.negSucc 99) (Int.ofNat 1) rfl
     have q171 := Oom.fuse_both _ _ _ _ _ _ q170 Oom.dotU (Int.negSucc 0) (Int.negSucc 18) (Int.negSucc 0) rfl
     have q172 := Oom.fuse_pos _ _ _ _ _ _ q171 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q102
     have q173 := Oom.fuse_right _ _ _ _ _ _ q16 q8 (Int.negSucc 99) (Int.negSucc 99) rfl
     have q174 := Oom.fuse_cancel _ _ _ _ _ _ q173 q158 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q175 := Oom.fuse_both _ _ _ _ _ _ q174 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
     have q176 := Oom.fuse_pos _ _ _ _ _ _ q175 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q172 q166
     let q177 := Oom.dot (Int.negSucc 0) q6 Oom.dotZ
     have q178 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q144 (Oom.dot (Int.negSucc 99) q8 q177)))) _ q176
     have q179 := Oom.FM.Forward.lift3 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q144 (Oom.dot (Int.negSucc 0) q158 q177)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
       (Int.negSucc 0) q158 Oom.dotZ))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q177)) _ (Oom.Laws.L_mulRow_lo _ _ _ (@Eq.refl ℕ q3)) q168 q178 (@Oom.FM.Forward.constImp _ _ (@Oom.fuse_pos _ _ _ _ _ _
       (@Oom.fuse_both _ _ _ q177 _ _ q17 _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg false (Int.negSucc 0) rfl) q89))
     have q180 := Oom.fuse_pos _ _ _ _ _ _ q155 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q179)
     have q181 := Oom.fuse_neg _ _ _ _ _ _ q151 rfl rfl rfl true true q180
     have q185 := fun (q1 : Nat.lt q3 q4) => have q146 := (fun (q143 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q13 (Oom.dot (Int.negSucc 0) q144 Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q1)
       (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q144 q13 _ _ rfl) q143) :); have q182 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q146 q181) :);
       have q183 := (Oom.fuse_pos _ _ _ _ _ _ q138 rfl rfl rfl false _ q142 q182 :); (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q13 (Oom.dot (Int.ofNat 1) q11 Oom.dotZ)))) _
                                                                                        (@Oom.Laws.L_leRow q4 _ (@Oom.eq_le q4 _ (@Nat.card_prod _ _))) q133 q183 :)
     exact Nat.le_of_not_gt q185)

lemma progress_next : t.next.progress = t.τ ^ ⌜100⌝ * f.progress := rfl

end Turn

namespace Circuit


lemma width_vec (n) : width (Vec n) = n := by
  unfold Vec; (set_option backward.isDefEq.respectTransparency false in
               let q2 := width (Fin n → ZMod 2)
               have q4 := @width_pi _ _ _ (@Finite.of_fintype (Fin n) (Fin.fintype n)) (fun (q3 : Fin n) => instFinitePinZModOfNatNat)
               have q5 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
               have q6 := Oom.fuse_right _ _ _ _ _ _ q5 (Oom.L n) (Int.ofNat 1) (Int.negSucc 0) rfl
               have q7 := @Finite.of_fintype (Fin n) (Fin.fintype n)
               let q8 := Oom.L (tally fun (i : Fin n) => width (ZMod (OfNat.ofNat (nat_lit 2))))
               have q9 := Oom.fuse_left _ _ _ _ _ _ q6 q8 (Int.ofNat 1) (Int.ofNat 1) rfl
               let q10 := Oom.L q2
               have q11 := Oom.fuse_cancel _ _ _ _ _ _ q9 q10 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q12 := Oom.fuse_both _ _ _ _ _ _ q11 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q13 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
               have q14 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.L n) (Int.negSucc 0) (Int.ofNat 1) rfl
               have q15 := Oom.fuse_cancel _ _ _ _ _ _ q14 q8 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q16 := Oom.fuse_both _ _ _ _ _ _ q15 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               let q18 := peak fun (i : Fin n) => width (ZMod (OfNat.ofNat (nat_lit 2)))
               let q19 := Oom.L (Nat.card (Fin n) * q18)
               let q20 := Oom.L q18
               let q21 := Oom.L (Nat.card (Fin n))
               have q24 := fun (q17 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q19 (Oom.dot (Int.ofNat 1) q20 (Oom.dot (Int.ofNat 1) q21 Oom.dotZ))))) (q22 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
                 (Oom.dot (Int.negSucc 0) q19 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ q18 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q19 _ _ _ (@Oom.Order.step _ _ q21 q20 _ _ rfl) rfl) q17) q22
               have q25 := Oom.fuse_left _ _ _ _ _ _ q6 q21 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q26 := Oom.fuse_left _ _ _ _ _ _ q25 q20 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q27 := Oom.fuse_cancel _ _ _ _ _ _ q26 q19 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q28 := Oom.fuse_both _ _ _ _ _ _ q27 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q29 := Oom.fuse_left _ _ _ _ _ _ q13 (Oom.L n) (Int.negSucc 0) (Int.negSucc 0) rfl
               have q30 := Oom.fuse_left _ _ _ _ _ _ q29 q21 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q31 := Oom.fuse_cancel _ _ _ _ _ _ q30 q20 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q32 := Oom.fuse_both _ _ _ _ _ _ q31 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q33 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin n))
               have q34 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q21 (Oom.dot (Int.ofNat 1) (Oom.L n) Oom.dotZ))) q33
               have q35 := Oom.fuse_cancel _ _ _ _ _ _ q14 q21 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q36 := Oom.fuse_both _ _ _ _ _ _ q35 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q37 := Oom.fuse_pos _ _ _ _ _ _ q36 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q34
               have q39 := fun (q38 : Fin n) => Nat.le_refl (width (ZMod 2))
               have q40 := Oom.fuse_left _ _ _ _ _ _ q5 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
               have q41 := Oom.fuse_cancel _ _ _ _ _ _ q40 (Oom.L (width (ZMod 2))) (Int.negSucc 0) (Int.negSucc 0) rfl
               have q42 := Oom.fuse_both _ _ _ _ _ _ q41 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q43 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
               have q44 := Oom.fuse_both _ _ _ _ _ _ q43 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q45 := Oom.fuse_pos _ _ _ _ _ _ q44 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 1 rfl 0 (@Eq.refl Bool true)))
               have q46 := Oom.fuse_neg _ _ _ _ _ _ q42 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q45
               have q47 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (width (ZMod 2))) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
                 (Oom.eq_le _ _ width_bit)) q46
               have q48 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.L (width (ZMod 2))) (Int.ofNat 1) (Int.negSucc 0) rfl
               have q49 := Oom.fuse_both _ _ _ _ _ _ q48 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q50 := Oom.fuse_pos _ _ _ _ _ _ q49 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q47)
               have q51 := Oom.fuse_left _ _ _ _ _ _ q5 (Oom.L (width (ZMod 2))) (Int.ofNat 1) (Int.ofNat 1) rfl
               have q52 := Oom.fuse_cancel _ _ _ _ _ _ q51 q20 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q53 := Oom.fuse_both _ _ _ _ _ _ q52 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q54 := Oom.fuse_neg _ _ _ _ _ _ q53 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q50
               have q55 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q20 (Oom.dot (Int.ofNat 1) (Oom.L (width (ZMod 2))) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (peak_le q39)) q54
               have q56 := Oom.fuse_pos _ _ _ _ _ _ q32 rfl rfl rfl true _ q37 (Oom.FM.Forward.toHolds _ _ q55)
               have q57 := Oom.fuse_neg _ _ _ _ _ _ q28 rfl rfl rfl false false q56
               have q58 := Oom.fuse_cancel _ _ _ _ _ _ q6 q19 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q59 := Oom.fuse_both _ _ _ _ _ _ q58 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
               have q60 := Oom.fuse_both _ _ _ _ _ _ q14 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
               have q61 := Oom.fuse_pos _ _ _ _ _ _ q60 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_base n))
               have q62 := Oom.fuse_neg _ _ _ _ _ _ q59 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q61
               have q63 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q24 q57 q62)
               have q64 := Oom.fuse_cancel _ _ _ _ _ _ q14 q19 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q65 := Oom.fuse_both _ _ _ _ _ _ q64 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q66 := Oom.fuse_pos _ _ _ _ _ _ q65 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q63
               have q67 := Oom.fuse_left _ _ _ _ _ _ q6 q19 (Int.ofNat 1) (Int.ofNat 1) rfl
               let q68 := @Oom.L (@Finset.sum (Fin n) ℕ _ (@Finset.univ (Fin n) (Fintype.ofFinite (Fin n))) (fun i => width (ZMod 2)))
               have q69 := Oom.fuse_cancel _ _ _ _ _ _ q67 q68 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q70 := Oom.fuse_both _ _ _ _ _ _ q69 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q71 := Oom.fuse_neg _ _ _ _ _ _ q70 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q66
               have q72 := @Oom.sum_bound (Fin n) (Fintype.ofFinite (Fin n)) (fun i => width (ZMod 2))
               have q73 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q68 (Oom.dot (Int.ofNat 1) q19 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q72) q71
               have q74 := Oom.fuse_cancel _ _ _ _ _ _ q14 q68 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q75 := Oom.fuse_both _ _ _ _ _ _ q74 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q76 := Oom.fuse_pos _ _ _ _ _ _ q75 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q73)
               have q77 := Oom.fuse_left _ _ _ _ _ _ q6 q68 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q78 := Oom.fuse_cancel _ _ _ _ _ _ q77 q8 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q79 := Oom.fuse_both _ _ _ _ _ _ q78 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q80 := Oom.fuse_neg _ _ _ _ _ _ q79 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q76
               have q81 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q8 (Oom.dot (Int.ofNat 1) q68 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) q80
               have q82 := Oom.fuse_pos _ _ _ _ _ _ q16 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q81)
               have q83 := Oom.fuse_neg _ _ _ _ _ _ q12 rfl rfl rfl false false q82
               let q85 := Oom.dot (Int.negSucc 0) (Oom.L n) Oom.dotZ
               have q88 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.L n) (Int.ofNat 1) (Int.negSucc 0) rfl
               have q89 := Oom.fuse_cancel _ _ _ _ _ _ q88 q10 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q90 := Oom.fuse_both _ _ _ _ _ _ q89 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q93 := fun (q1 : Nat.lt n q2) => have q87 := (fun (q84 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q10 q85))) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _
                 (@Oom.Order.step _ _ _ q10 _ q85 rfl) q84) :); have q91 := (Oom.fuse_pos _ _ _ _ _ _ q90 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q87) :);
                 (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q10 (Oom.dot (Int.ofNat 1) q8 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q4)) q83 q91 :)
               let q96 := Oom.L (Nat.card (Fin n) * width (ZMod 2))
               have q97 := Oom.eq_bwd _ _ (@width_fun _ _ _ q7 instFinitePinZModOfNatNat)
               have q99 := fun (q95 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q10 (Oom.dot (Int.negSucc 0) q96 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q97) (@Oom.Order.restore _ _ _ _
                 (@Oom.Order.step _ _ q96 q10 _ _ rfl) q95)
               have q100 := Oom.fuse_right _ _ _ _ _ _ q5 (Oom.L n) (Int.negSucc 0) (Int.ofNat 1) rfl
               have q101 := Oom.fuse_left _ _ _ _ _ _ q100 q96 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q102 := Oom.fuse_cancel _ _ _ _ _ _ q101 q10 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q103 := Oom.fuse_both _ _ _ _ _ _ q102 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q108 := fun (q104 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q96 (Oom.dot (Int.negSucc 0) (Oom.L (width (ZMod 2))) (Oom.dot (Int.negSucc 0) q21 Oom.dotZ))))) (q105 : Oom.Miss false (Oom.dot
                 (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q21 Oom.dotZ))) (q106 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (width (ZMod 2))) Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl
                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q96 _ _ _ (@Oom.Order.step _ _ q21 _ _ _ rfl) rfl) q104) q105 q106
               have q109 := Oom.fuse_left _ _ _ _ _ _ q100 q21 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q110 := Oom.fuse_left _ _ _ _ _ _ q109 (Oom.L (width (ZMod 2))) (Int.negSucc 0) (Int.negSucc 0) rfl
               have q111 := Oom.fuse_cancel _ _ _ _ _ _ q110 q96 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q112 := Oom.fuse_both _ _ _ _ _ _ q111 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q113 := Oom.fuse_left _ _ _ _ _ _ q13 (Oom.L n) (Int.ofNat 1) (Int.ofNat 1) rfl
               have q114 := Oom.fuse_left _ _ _ _ _ _ q113 q21 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q115 := Oom.fuse_cancel _ _ _ _ _ _ q114 (Oom.L (width (ZMod 2))) (Int.negSucc 0) (Int.ofNat 1) rfl
               have q116 := Oom.fuse_both _ _ _ _ _ _ q115 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q119 := fun (q117 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q21 q85))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Nat.card_fin n))) (@Oom.Order.restore _ _ _ _
                 (@Oom.Order.step _ _ _ q21 _ q85 rfl) q117)
               have q120 := Oom.fuse_cancel _ _ _ _ _ _ q88 q21 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q121 := Oom.fuse_both _ _ _ _ _ _ q120 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q122 := Oom.fuse_pos _ _ _ _ _ _ q121 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q119)
               have q125 := fun (q123 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (width (ZMod 2))) (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                 (Oom.eq_bwd _ _ width_bit)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q123)
               have q126 := Oom.fuse_left _ _ _ _ _ _ q5 (Oom.L 1) (Int.negSucc 0) (Int.negSucc 0) rfl
               have q127 := Oom.fuse_cancel _ _ _ _ _ _ q126 (Oom.L (width (ZMod 2))) (Int.ofNat 1) (Int.ofNat 1) rfl
               have q128 := Oom.fuse_both _ _ _ _ _ _ q127 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q129 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.L 1) (Int.negSucc 0) (Int.ofNat 1) rfl
               have q130 := Oom.fuse_both _ _ _ _ _ _ q129 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q131 := Oom.fuse_pos _ _ _ _ _ _ q130 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 1 rfl 0 (@Eq.refl Bool true)))
               have q132 := Oom.fuse_neg _ _ _ _ _ _ q128 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q131
               have q133 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q125 q132)
               have q134 := Oom.fuse_pos _ _ _ _ _ _ q116 rfl rfl rfl true _ q122 q133
               have q135 := Oom.fuse_neg _ _ _ _ _ _ q112 rfl rfl rfl false false q134
               have q136 := Oom.fuse_both _ _ _ _ _ _ q14 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
               have q139 := Oom.fuse_right _ _ _ _ _ _ q13 (Oom.L n) (Int.negSucc 0) (Int.negSucc 0) rfl
               have q140 := Oom.fuse_cancel _ _ _ _ _ _ q139 q21 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q141 := Oom.fuse_both _ _ _ _ _ _ q140 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
               let q143 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q96 q85)
               have q145 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.L (width (ZMod 2))) (Int.negSucc 0) (Int.ofNat 1) rfl
               have q146 := Oom.fuse_both _ _ _ _ _ _ q145 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
               have q147 := Oom.fuse_pos _ _ _ _ _ _ q146 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q133
               have q148 := Oom.FM.Forward.constImp (Oom.Miss false q143) _ q147
               have q150 := Oom.fuse_cancel _ _ _ _ _ _ q88 q96 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q151 := Oom.fuse_both _ _ _ _ _ _ q150 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q156 := fun (q94 : Nat.lt q2 n) => have q137 := (Oom.FM.Forward.toHolds _ _ (And.right (Oom.Laws.L_ltRow _ _ q94)) :); have q138 := (Oom.fuse_pos _ _ _ _ _ _ q136 rfl rfl rfl false _ (Oom.miss_neg false
                 (Int.negSucc 0) rfl) q137 :); have q142 := (Oom.fuse_pos _ _ _ _ _ _ q141 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q138 (Oom.FM.Forward.toHolds _ _ q119) :);
                 have q144 := (Oom.FM.Forward.constImp (Oom.Miss false q143) _ q142 :); have q149 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q108 q135 q144 q148) :); have q152 := (Oom.fuse_pos _ _ _ _ _ _ q151
                 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q149 :); have q153 := (Oom.fuse_neg _ _ _ _ _ _ q103 rfl rfl rfl false false q152 :); have q154 := (Oom.FM.Forward.toHolds _ _
                 (Oom.FM.Forward.lift1 _ _ q99 q153) :); have q155 := (Oom.fuse_pos _ _ _ _ _ _ q90 rfl rfl rfl true _ Oom.miss_zero q154 :); (And.left (Oom.Laws.L_ltRow _ _ q94) q155 :)
               exact Nat.le_antisymm (Nat.le_of_not_gt q93) (Nat.le_of_not_gt q156))

end Circuit

/-- Cost envelope at a given grade of `p`-polynomial overhead. -/
def toll (c : Scale) (grade : ℕ) := c.E / c.H * 2 ^ (grade * c.dp)

end OAI.NumberTheory.HeckeWeil.Flats.Press
