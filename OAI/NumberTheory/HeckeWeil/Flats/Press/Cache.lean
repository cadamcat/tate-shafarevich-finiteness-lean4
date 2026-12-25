-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Protocol

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

open scoped Circuit

namespace Turn

variable {c : Scale} {f : Format c} (t : Turn f)

/-- Local pattern info for a box. -/
abbrev Map := Layout t.g t.k f.D × (Bool → Routes t.g t.k f.D t.D)

/-- Pre-transaction data at a box. -/
abbrev Pack := t.Map × (Vec t.k → f.Code)

/-- Box data: local pattern info, old gate codes for whole pack, ticket. -/
abbrev Cache := t.Pack × t.Ticket

/-- Data gathered at a cell: mode and pulled site-box data. -/
abbrev Tray := Bool × (t.g.C → t.g.S × t.Cache)

/-- Cell description adding digit. -/
abbrev Payload := t.Tray × Digit c

/-- Box data from pattern, by box base. -/
def map (p : t.Pat) (b : t.Boxes) : t.Map :=
  (p.layout b, fun m => (p.plan m).routes b)

/-- Collect site-box data. -/
def tray (p : t.Pat) (m : Bool) (data : t.Box → t.Cache) (w : t.Cell) : t.Tray :=
  (m, fun a =>
    let r := (p.plan m).pullNode (w, a)
    (r.2, data r.1))

variable {t : Turn f}

/-- Local tile decoding. -/
def tile (s : Stock f) (v : t.Pack) : Tile t.g t.k f.D f.J :=
  ⟨v.1.1, s.decode ∘ v.2⟩

/-- Local node decoding. -/
def node (P : t.Protocol) (s : Stock f) (m : Bool) (v : t.g.S × t.Cache) :
    Node t.g t.k f.D t.D f.J :=
  let a := tile s v.2.1
  ⟨a, (P.seller a).sheet v.2.2, v.2.1.1.2 m, v.1⟩

/-- Local decoding of next gate from cell description. -/
def gate (P : t.Protocol) (s : Stock f) (v : t.Payload) : Gate t.D t.Slots :=
  let b : Batch t.g t.k f.D t.D f.J := ⟨node P s v.1.1 ∘ v.1.2⟩
  b.gate.digit v.2

/-- File allocation and codec. -/
structure Memory (P : t.Protocol) (s : Stock f) where
  n : ℕ
  room : n + 3 ≤ c.p
  box : Placement c t.Boxes
  box_at : box.start = floorAt c n
  cell : Stock t.next
  cell_at : cell.p.start = floorAt c (n + 1)
  save : t.Cache ↪ Word c
  write : t.Payload ↪ Word c
  law (v) : cell.gate (write v) = gate P s v

set_option maxHeartbeats 4000000 in
/-- Can set this up: cell description fits increased gate-code budget. -/
lemma memory (P : t.Protocol) (s : Stock f) (n : ℕ) (room : n + 3 ≤ c.p) :
    ∃ m : Memory P s, m.n = n := by
  obtain ⟨b, hb⟩ := place (c := c) (B := t.Boxes) n (by omega) (by (set_option backward.isDefEq.respectTransparency false in
                                                                    let q2 := c.E / c.H * c.p ^ 4
                                                                    have q3 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                                    let q4 := Oom.V c.S
                                                                    have q5 := Oom.fuse_right _ _ _ _ _ _ q3 q4 (Int.ofNat 396) (Int.negSucc 395) rfl
                                                                    let q6 := Oom.V c.dp
                                                                    have q7 := Oom.fuse_right _ _ _ _ _ _ q5 q6 (Int.ofNat 10001) (Int.negSucc 10000) rfl
                                                                    let q8 := Oom.V c.dJ
                                                                    have q9 := Oom.fuse_right _ _ _ _ _ _ q7 q8 (Int.negSucc 9) (Int.ofNat 10) rfl
                                                                    let q10 := Oom.V c.dT
                                                                    have q11 := Oom.fuse_right _ _ _ _ _ _ q9 q10 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                    let q12 := Oom.V c.h
                                                                    have q13 := Oom.fuse_right _ _ _ _ _ _ q11 q12 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                    let q14 := Oom.L c.M
                                                                    have q15 := Oom.fuse_right _ _ _ _ _ _ q13 q14 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                    let q16 := Oom.L (Nat.card f.B * Nat.card t.g.R.ty)
                                                                    have q17 := Oom.fuse_left _ _ _ _ _ _ q15 q16 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    let q18 := Oom.L (Nat.card (f.B × t.g.R.ty))
                                                                    have q19 := Oom.fuse_cancel _ _ _ _ _ _ q17 q18 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q20 := Oom.fuse_both _ _ _ _ _ _ q19 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                    have q21 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                                    have q22 := Oom.fuse_cancel _ _ _ _ _ _ q21 q4 (Int.negSucc 395) (Int.ofNat 396) rfl
                                                                    have q23 := Oom.fuse_cancel _ _ _ _ _ _ q22 q6 (Int.negSucc 10000) (Int.ofNat 10001) rfl
                                                                    have q24 := Oom.fuse_cancel _ _ _ _ _ _ q23 q8 (Int.ofNat 10) (Int.negSucc 9) rfl
                                                                    have q25 := Oom.fuse_cancel _ _ _ _ _ _ q24 q10 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q26 := Oom.fuse_cancel _ _ _ _ _ _ q25 q12 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q27 := Oom.fuse_cancel _ _ _ _ _ _ q26 q14 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q28 := Oom.fuse_cancel _ _ _ _ _ _ q27 q16 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                    have q29 := Oom.fuse_both _ _ _ _ _ _ q28 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                    let q31 := Oom.L (Nat.card t.g.R.ty)
                                                                    let q32 := Oom.L (Nat.card f.B)
                                                                    have q35 := fun (q30 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q16 (Oom.dot (Int.ofNat 1) q31 (Oom.dot (Int.ofNat 1) q32 Oom.dotZ)))))
                                                                      (q33 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q16 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _
                                                                      (@Oom.Order.ins _ q16 _ _ _ (@Oom.Order.step _ _ q32 q31 _ _ rfl) rfl) q30) q33
                                                                    have q36 := Oom.fuse_left _ _ _ _ _ _ q15 q32 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q37 := Oom.fuse_left _ _ _ _ _ _ q36 q31 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                    have q38 := Oom.fuse_cancel _ _ _ _ _ _ q37 q16 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q39 := Oom.fuse_both _ _ _ _ _ _ q38 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q40 := Oom.fuse_left _ _ _ _ _ _ q21 q4 (Int.negSucc 395) (Int.negSucc 395) rfl
                                                                    have q41 := Oom.fuse_left _ _ _ _ _ _ q40 q6 (Int.negSucc 10000) (Int.negSucc 10000) rfl
                                                                    have q42 := Oom.fuse_left _ _ _ _ _ _ q41 q8 (Int.ofNat 10) (Int.ofNat 10) rfl
                                                                    have q43 := Oom.fuse_left _ _ _ _ _ _ q42 q10 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                    have q44 := Oom.fuse_left _ _ _ _ _ _ q43 q12 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q45 := Oom.fuse_cancel _ _ _ _ _ _ q44 q14 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q46 := Oom.fuse_left _ _ _ _ _ _ q45 q32 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q47 := Oom.fuse_cancel _ _ _ _ _ _ q46 q31 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                    have q48 := Oom.fuse_both _ _ _ _ _ _ q47 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                    let q50 := Scale.graphSize c
                                                                    let q51 := Oom.L (f.progress * q50)
                                                                    let q52 := Oom.L q50
                                                                    let q53 := Oom.L f.progress
                                                                    have q55 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (f.progress * q50))
                                                                    have q57 := fun (q49 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q51 (Oom.dot (Int.ofNat 1) q52 (Oom.dot (Int.ofNat 1) q53 Oom.dotZ)))))
                                                                      (q54 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q51 Oom.dotZ))) => And.left q55 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q51 _ _ _
                                                                      (@Oom.Order.step _ _ q53 q52 _ _ rfl) rfl) q49) q54
                                                                    have q58 := Oom.fuse_left _ _ _ _ _ _ q13 q53 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q59 := Oom.fuse_left _ _ _ _ _ _ q58 q52 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                    have q60 := Oom.fuse_cancel _ _ _ _ _ _ q59 q51 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q61 := Oom.fuse_both _ _ _ _ _ _ q60 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q62 := Oom.fuse_both _ _ _ _ _ _ q22 q6 (Int.negSucc 10000) (Int.ofNat 10000) (Int.negSucc 0) rfl
                                                                    have q63 := Oom.fuse_cancel _ _ _ _ _ _ q62 q8 (Int.ofNat 10) (Int.negSucc 9) rfl
                                                                    have q64 := Oom.fuse_cancel _ _ _ _ _ _ q63 q10 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q65 := Oom.fuse_cancel _ _ _ _ _ _ q64 q12 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q66 := Oom.fuse_left _ _ _ _ _ _ q65 q53 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q67 := Oom.fuse_cancel _ _ _ _ _ _ q66 q52 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                    have q68 := Oom.fuse_both _ _ _ _ _ _ q67 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                    have q69 := Oom.fuse_right _ _ _ _ _ _ q3 q6 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                    let q70 := Oom.L c.p
                                                                    have q71 := Oom.fuse_left _ _ _ _ _ _ q69 q70 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q72 := Oom.fuse_cancel _ _ _ _ _ _ q71 q53 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q73 := Oom.fuse_both _ _ _ _ _ _ q72 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q74 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.p_eq c))
                                                                    have q75 := Oom.fuse_cancel _ _ _ _ _ _ q21 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    let q76 := Oom.L (2 ^ c.dp)
                                                                    have q77 := Oom.fuse_cancel _ _ _ _ _ _ q75 q76 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                    have q78 := Oom.fuse_both _ _ _ _ _ _ q77 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                    have q79 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q76 (Oom.dot (Int.ofNat 1) q6 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _
                                                                      (@Eq.refl ℕ (2 ^ c.dp)))
                                                                    have q80 := Oom.fuse_pos _ _ _ _ _ _ q78 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q79
                                                                    have q81 := Oom.fuse_left _ _ _ _ _ _ q69 q76 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q82 := Oom.fuse_cancel _ _ _ _ _ _ q81 q70 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q83 := Oom.fuse_both _ _ _ _ _ _ q82 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q84 := Oom.fuse_neg _ _ _ _ _ _ q83 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q80
                                                                    have q85 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q70 (Oom.dot (Int.ofNat 1) q76 Oom.dotZ)))) _ q74 q84
                                                                    have q86 := Oom.fuse_cancel _ _ _ _ _ _ q75 q70 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                    have q87 := Oom.fuse_both _ _ _ _ _ _ q86 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                    have q88 := Oom.fuse_pos _ _ _ _ _ _ q87 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q85)
                                                                    have q89 := Oom.fuse_neg _ _ _ _ _ _ q73 rfl rfl rfl false false q88
                                                                    have q90 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q53 (Oom.dot (Int.ofNat 1) q70 Oom.dotZ)))) _
                                                                      (Oom.Laws.L_leRow _ _ (@Format.early c f)) q89
                                                                    have q91 := Oom.fuse_cancel _ _ _ _ _ _ q75 q53 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                    have q92 := Oom.fuse_both _ _ _ _ _ _ q91 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                    have q93 := Oom.fuse_pos _ _ _ _ _ _ q92 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q90)
                                                                    have q94 := Oom.eq_le q50 _ (@Eq.refl ℕ (Scale.graphExp c / c.H))
                                                                    have q95 := Oom.fuse_right _ _ _ _ _ _ q5 q6 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                                                                    have q96 := Oom.fuse_right _ _ _ _ _ _ q95 q8 (Int.negSucc 9) (Int.ofNat 10) rfl
                                                                    have q97 := Oom.fuse_right _ _ _ _ _ _ q96 q10 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                    have q98 := Oom.fuse_right _ _ _ _ _ _ q97 q12 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                    let q99 := Oom.L (Scale.graphExp c / c.H)
                                                                    have q100 := Oom.fuse_left _ _ _ _ _ _ q98 q99 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q101 := Oom.fuse_cancel _ _ _ _ _ _ q100 q52 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q102 := Oom.fuse_both _ _ _ _ _ _ q101 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                    have q103 := Oom.fuse_cancel _ _ _ _ _ _ q22 q6 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                                                                    have q104 := Oom.fuse_cancel _ _ _ _ _ _ q103 q8 (Int.ofNat 10) (Int.negSucc 9) rfl
                                                                    have q105 := Oom.fuse_cancel _ _ _ _ _ _ q104 q10 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q106 := Oom.fuse_cancel _ _ _ _ _ _ q105 q12 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q107 := Oom.fuse_cancel _ _ _ _ _ _ q106 q99 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                    have q108 := Oom.fuse_both _ _ _ _ _ _ q107 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                    have q109 := Oom.Laws.L_div_up _ _ _ (@Eq.refl ℕ (Scale.graphExp c / c.H))
                                                                    let q110 := Oom.L c.H
                                                                    have q111 := Oom.fuse_left _ _ _ _ _ _ q98 q110 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    let q112 := Oom.L (Scale.graphExp c)
                                                                    have q113 := Oom.fuse_left _ _ _ _ _ _ q111 q112 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                    have q114 := Oom.fuse_cancel _ _ _ _ _ _ q113 q99 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q115 := Oom.fuse_both _ _ _ _ _ _ q114 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q116 := Oom.fuse_left _ _ _ _ _ _ q103 q8 (Int.ofNat 10) (Int.ofNat 10) rfl
                                                                    have q117 := Oom.fuse_cancel _ _ _ _ _ _ q116 q10 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q118 := Oom.fuse_cancel _ _ _ _ _ _ q117 q12 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q119 := Oom.fuse_left _ _ _ _ _ _ q118 q110 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                    have q120 := Oom.fuse_cancel _ _ _ _ _ _ q119 q112 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                    have q121 := Oom.fuse_both _ _ _ _ _ _ q120 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                    let q123 := Oom.L (2 ^ c.dH)
                                                                    have q125 := fun (q122 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q110 (Oom.dot (Int.negSucc 0) q123 Oom.dotZ)))) => Oom.Laws.L_leRow _ _
                                                                      (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.H_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q123 q110 _ _ rfl) q122)
                                                                    have q126 := Oom.fuse_right _ _ _ _ _ _ q3 q8 (Int.negSucc 9) (Int.ofNat 10) rfl
                                                                    have q127 := Oom.fuse_left _ _ _ _ _ _ q126 q123 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q128 := Oom.fuse_cancel _ _ _ _ _ _ q127 q110 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q129 := Oom.fuse_both _ _ _ _ _ _ q128 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    let q131 := Oom.V c.dH
                                                                    let q132 := Oom.V (10 * c.dJ)
                                                                    have q134 := fun (q130 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q131 (Oom.dot (Int.negSucc 0) q132 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                                      (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.dH_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q132 q131 _ _ rfl) q130)
                                                                    have q135 := Oom.fuse_cancel _ _ _ _ _ _ q21 q8 (Int.ofNat 10) (Int.negSucc 9) rfl
                                                                    have q136 := Oom.fuse_cancel _ _ _ _ _ _ q135 q132 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q137 := Oom.fuse_both _ _ _ _ _ _ q136 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                    have q138 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ (10 * c.dJ)) _ (@Eq.refl ℕ 10)
                                                                    have q139 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q132 (Oom.dot (Int.negSucc 9) q8 Oom.dotZ))) q138
                                                                    have q140 := Oom.fuse_pos _ _ _ _ _ _ q137 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q139
                                                                    have q141 := Oom.fuse_left _ _ _ _ _ _ q126 q132 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q142 := Oom.fuse_cancel _ _ _ _ _ _ q141 q131 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q143 := Oom.fuse_both _ _ _ _ _ _ q142 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q144 := Oom.fuse_neg _ _ _ _ _ _ q143 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q140
                                                                    have q145 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q134 q144)
                                                                    have q146 := Oom.fuse_cancel _ _ _ _ _ _ q135 q131 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q147 := Oom.fuse_both _ _ _ _ _ _ q146 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                    have q148 := Oom.fuse_pos _ _ _ _ _ _ q147 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q145
                                                                    have q149 := Oom.fuse_left _ _ _ _ _ _ q126 q131 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q150 := Oom.fuse_cancel _ _ _ _ _ _ q149 q123 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q151 := Oom.fuse_both _ _ _ _ _ _ q150 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q152 := Oom.fuse_neg _ _ _ _ _ _ q151 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q148
                                                                    have q153 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q123 (Oom.dot (Int.negSucc 0) q131 Oom.dotZ)))) _
                                                                      (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dH))) q152
                                                                    have q154 := Oom.fuse_cancel _ _ _ _ _ _ q135 q123 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q155 := Oom.fuse_both _ _ _ _ _ _ q154 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                    have q156 := Oom.fuse_pos _ _ _ _ _ _ q155 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q153)
                                                                    have q157 := Oom.fuse_neg _ _ _ _ _ _ q129 rfl rfl rfl false false q156
                                                                    have q158 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q125 q157)
                                                                    have q159 := Oom.fuse_cancel _ _ _ _ _ _ q135 q110 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q160 := Oom.fuse_both _ _ _ _ _ _ q159 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                    have q161 := Oom.fuse_pos _ _ _ _ _ _ q160 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q158
                                                                    have q162 := Oom.fuse_right _ _ _ _ _ _ q95 q10 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                    have q163 := Oom.fuse_right _ _ _ _ _ _ q162 q12 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                    let q164 := c.s ^ shield 400
                                                                    let q165 := Oom.L (c.E * q164)
                                                                    have q166 := Oom.fuse_left _ _ _ _ _ _ q163 q165 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                    have q167 := Oom.fuse_cancel _ _ _ _ _ _ q166 q112 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q168 := Oom.fuse_both _ _ _ _ _ _ q167 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                    have q169 := Oom.fuse_cancel _ _ _ _ _ _ q103 q10 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q170 := Oom.fuse_cancel _ _ _ _ _ _ q169 q12 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q171 := Oom.fuse_cancel _ _ _ _ _ _ q170 q165 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q172 := Oom.fuse_both _ _ _ _ _ _ q171 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    let q174 := Oom.L q164
                                                                    let q175 := Oom.L c.E
                                                                    have q178 := fun (q173 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q165 (Oom.dot (Int.ofNat 1) q174 (Oom.dot (Int.ofNat 1) q175 Oom.dotZ)))))
                                                                      (q176 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q165 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ q164 _ rfl)
                                                                      (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q165 _ _ _ (@Oom.Order.step _ _ q175 q174 _ _ rfl) rfl) q173) q176
                                                                    have q179 := Oom.fuse_left _ _ _ _ _ _ q163 q175 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q180 := Oom.fuse_left _ _ _ _ _ _ q179 q174 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                    have q181 := Oom.fuse_cancel _ _ _ _ _ _ q180 q165 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q182 := Oom.fuse_both _ _ _ _ _ _ q181 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q183 := Oom.fuse_both _ _ _ _ _ _ q21 q4 (Int.negSucc 395) (Int.ofNat 400) (Int.ofNat 4) rfl
                                                                    have q184 := Oom.fuse_left _ _ _ _ _ _ q183 q6 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                                                    have q185 := Oom.fuse_left _ _ _ _ _ _ q184 q10 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q186 := Oom.fuse_left _ _ _ _ _ _ q185 q12 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                    have q187 := Oom.fuse_left _ _ _ _ _ _ q186 q175 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q188 := Oom.fuse_cancel _ _ _ _ _ _ q187 q174 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                    have q189 := Oom.fuse_both _ _ _ _ _ _ q188 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                    have q190 := Oom.fuse_cancel _ _ _ _ _ _ q21 q4 (Int.ofNat 4) (Int.negSucc 3) rfl
                                                                    have q191 := Oom.fuse_cancel _ _ _ _ _ _ q190 q6 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                                                                    have q192 := Oom.fuse_cancel _ _ _ _ _ _ q191 q10 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q193 := Oom.fuse_cancel _ _ _ _ _ _ q192 q12 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q194 := Oom.fuse_cancel _ _ _ _ _ _ q193 q175 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                    have q195 := Oom.fuse_both _ _ _ _ _ _ q194 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                    have q196 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.E_eq c))
                                                                    have q197 := Oom.fuse_right _ _ _ _ _ _ q3 q4 (Int.negSucc 3) (Int.ofNat 4) rfl
                                                                    have q198 := Oom.fuse_right _ _ _ _ _ _ q197 q6 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                                                                    have q199 := Oom.fuse_right _ _ _ _ _ _ q198 q10 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                    have q200 := Oom.fuse_right _ _ _ _ _ _ q199 q12 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                    let q201 := Oom.L (c.T * c.P)
                                                                    have q202 := Oom.fuse_left _ _ _ _ _ _ q200 q201 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q203 := Oom.fuse_cancel _ _ _ _ _ _ q202 q175 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q204 := Oom.fuse_both _ _ _ _ _ _ q203 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                    let q206 := Oom.L c.P
                                                                    let q207 := Oom.L c.T
                                                                    let q209 := Oom.dot (Int.negSucc 0) q201 Oom.dotZ
                                                                    have q210 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (c.T * c.P))
                                                                    have q212 := fun (q205 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q201 (Oom.dot (Int.ofNat 1) q206 (Oom.dot (Int.ofNat 1) q207 Oom.dotZ)))))
                                                                      (q208 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q209)) => And.left q210 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q201 _ _ _
                                                                      (@Oom.Order.step _ _ q207 q206 _ _ rfl) rfl) q205) q208
                                                                    have q213 := Oom.fuse_left _ _ _ _ _ _ q199 q207 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q214 := Oom.fuse_right _ _ _ _ _ _ q213 q12 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                    have q215 := Oom.fuse_left _ _ _ _ _ _ q214 q206 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                    have q216 := Oom.fuse_cancel _ _ _ _ _ _ q215 q201 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q217 := Oom.fuse_both _ _ _ _ _ _ q216 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                    have q218 := Oom.fuse_left _ _ _ _ _ _ q191 q10 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q219 := Oom.fuse_left _ _ _ _ _ _ q218 q207 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                    have q220 := Oom.fuse_cancel _ _ _ _ _ _ q219 q12 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q221 := Oom.fuse_cancel _ _ _ _ _ _ q220 q206 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q222 := Oom.fuse_both _ _ _ _ _ _ q221 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                    have q223 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.T_eq c))
                                                                    have q224 := Oom.fuse_right _ _ _ _ _ _ q3 q10 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                    let q225 := Oom.L (2 ^ c.dT)
                                                                    have q226 := Oom.fuse_left _ _ _ _ _ _ q224 q225 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q227 := Oom.fuse_cancel _ _ _ _ _ _ q226 q207 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q228 := Oom.fuse_both _ _ _ _ _ _ q227 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q229 := Oom.fuse_cancel _ _ _ _ _ _ q21 q10 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q230 := Oom.fuse_cancel _ _ _ _ _ _ q229 q225 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                    have q231 := Oom.fuse_both _ _ _ _ _ _ q230 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                    have q232 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q225 (Oom.dot (Int.ofNat 1) q10 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _
                                                                      (@Eq.refl ℕ (2 ^ c.dT)))
                                                                    have q233 := Oom.fuse_pos _ _ _ _ _ _ q231 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q232
                                                                    have q234 := Oom.fuse_neg _ _ _ _ _ _ q228 rfl rfl rfl false false q233
                                                                    have q235 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q207 (Oom.dot (Int.ofNat 1) q225 Oom.dotZ)))) _ q223 q234
                                                                    have q236 := Oom.fuse_cancel _ _ _ _ _ _ q229 q207 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                    have q237 := Oom.fuse_both _ _ _ _ _ _ q236 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                    have q238 := Oom.fuse_pos _ _ _ _ _ _ q237 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q235)
                                                                    have q239 := Oom.fuse_right _ _ _ _ _ _ q198 q12 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                    let q240 := 2 ^ c.h
                                                                    let q241 := q240 * c.h
                                                                    let q242 := Oom.L (q241 / c.s ^ 4)
                                                                    have q243 := Oom.fuse_left _ _ _ _ _ _ q239 q242 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                    have q244 := Oom.fuse_cancel _ _ _ _ _ _ q243 q206 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q245 := Oom.fuse_both _ _ _ _ _ _ q244 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    let q247 := Oom.L (c.s ^ 4)
                                                                    let q248 := Oom.L q241
                                                                    let q250 := Oom.dot (Int.negSucc 0) q242 Oom.dotZ
                                                                    have q252 := fun (q246 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q242 (Oom.dot (Int.negSucc 0) q247 (Oom.dot
                                                                      (Int.ofNat 1) q248 Oom.dotZ))))) (q249 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q250)) => And.left (@Oom.Laws.L_div_up q241 _ _ rfl) (@Oom.Order.restore _ _ _ _
                                                                      (@Oom.Order.ins _ q242 _ _ _ (@Oom.Order.step _ _ q248 q247 _ _ rfl) rfl) q246) q249
                                                                    have q253 := Oom.fuse_left _ _ _ _ _ _ q239 q248 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q254 := Oom.fuse_left _ _ _ _ _ _ q253 q247 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                    have q255 := Oom.fuse_cancel _ _ _ _ _ _ q254 q242 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q256 := Oom.fuse_both _ _ _ _ _ _ q255 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q257 := Oom.fuse_left _ _ _ _ _ _ q190 q6 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                                                    have q258 := Oom.fuse_left _ _ _ _ _ _ q257 q12 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q259 := Oom.fuse_left _ _ _ _ _ _ q258 q248 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                    have q260 := Oom.fuse_cancel _ _ _ _ _ _ q259 q247 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q261 := Oom.fuse_both _ _ _ _ _ _ q260 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                    have q262 := Oom.fuse_cancel _ _ _ _ _ _ q21 q6 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                                                                    have q263 := Oom.fuse_cancel _ _ _ _ _ _ q262 q12 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q264 := Oom.fuse_cancel _ _ _ _ _ _ q263 q248 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                    have q265 := Oom.fuse_both _ _ _ _ _ _ q264 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    let q267 := Oom.L c.h
                                                                    let q268 := Oom.L q240
                                                                    let q270 := Oom.dot (Int.negSucc 0) q248 Oom.dotZ
                                                                    have q272 := fun (q266 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q248 (Oom.dot (Int.ofNat 1) q267 (Oom.dot (Int.ofNat 1) q268 Oom.dotZ)))))
                                                                      (q269 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q270)) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q241)) (@Oom.Order.restore _ _ _ _
                                                                      (@Oom.Order.ins _ q248 _ _ _ (@Oom.Order.step _ _ q268 q267 _ _ rfl) rfl) q266) q269
                                                                    have q273 := Oom.fuse_right _ _ _ _ _ _ q3 q6 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                                                                    have q274 := Oom.fuse_right _ _ _ _ _ _ q273 q12 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                    have q275 := Oom.fuse_left _ _ _ _ _ _ q274 q268 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q276 := Oom.fuse_left _ _ _ _ _ _ q275 q267 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                    have q277 := Oom.fuse_cancel _ _ _ _ _ _ q276 q248 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q278 := Oom.fuse_both _ _ _ _ _ _ q277 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                    have q279 := Oom.fuse_left _ _ _ _ _ _ q262 q12 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q280 := Oom.fuse_left _ _ _ _ _ _ q279 q268 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q281 := Oom.fuse_cancel _ _ _ _ _ _ q280 q267 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q282 := Oom.fuse_both _ _ _ _ _ _ q281 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q283 := Oom.fuse_cancel _ _ _ _ _ _ q21 q12 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q284 := Oom.fuse_cancel _ _ _ _ _ _ q283 q268 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                    have q285 := Oom.fuse_both _ _ _ _ _ _ q284 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                    have q286 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q268 (Oom.dot (Int.ofNat 1) q12 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _
                                                                      (@Eq.refl ℕ q240))
                                                                    have q287 := Oom.fuse_pos _ _ _ _ _ _ q285 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q286
                                                                    have q288 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.h_eq c))
                                                                    have q289 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.p ^ shield 10000)) _ (shield_eq 10000) (@Eq.refl Bool true)
                                                                    have q290 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 10000)
                                                                    have q291 := Oom.fuse_right _ _ _ _ _ _ q290 q6 (Int.ofNat 10000) (Int.negSucc 0) rfl
                                                                    have q292 := Oom.fuse_left _ _ _ _ _ _ q291 q70 (Int.ofNat 10000) (Int.ofNat 1) rfl
                                                                    let q293 := Oom.L (c.p ^ shield 10000)
                                                                    have q294 := Oom.fuse_cancel _ _ _ _ _ _ q292 q293 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q295 := Oom.fuse_both _ _ _ _ _ _ q294 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                    have q296 := Oom.fuse_neg _ _ _ _ _ _ q295 rfl rfl rfl false false q88
                                                                    have q297 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000) (Int.ofNat 1)
                                                                    have q298 := Oom.fuse_right _ _ _ _ _ _ q297 q4 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999) rfl
                                                                    have q299 := Oom.fuse_cancel _ _ _ _ _ _ q298 q6 (Int.negSucc 9999) (Int.ofNat 1) rfl
                                                                    have q300 := Oom.fuse_both _ _ _ _ _ _ q299 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                    have q301 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000) (Int.ofNat 1)
                                                                    let q302 := Oom.V c.M
                                                                    have q303 := Oom.fuse_right _ _ _ _ _ _ q301 q302 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                      (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                                                                    have q304 := Oom.fuse_cancel _ _ _ _ _ _ q303 q4 (Int.negSucc 9999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q305 := Oom.fuse_both _ _ _ _ _ _ q304 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                    have q308 := fun (q306 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q302 (Oom.dot (Int.negSucc 0) (Oom.V
                                                                      (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.M_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q302 _ _ rfl) q306)
                                                                    have q309 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                                                                    have q310 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ))
                                                                      (And.right q309)
                                                                    have q311 := Oom.fuse_cancel _ _ _ _ _ _ q21 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q312 := Oom.fuse_both _ _ _ _ _ _ q311 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                                                    have q313 := Oom.fuse_pos _ _ _ _ _ _ q312 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q310
                                                                    have q314 := Oom.fuse_left _ _ _ _ _ _ q3 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q315 := Oom.fuse_cancel _ _ _ _ _ _ q314 q302 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q316 := Oom.fuse_both _ _ _ _ _ _ q315 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ
                                                                      (Int.ofNat 1000000000000000000))
                                                                    have q317 := Oom.fuse_neg _ _ _ _ _ _ q316 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q313
                                                                    have q318 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q308 q317)
                                                                    have q319 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                      (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                                    have q320 := Oom.fuse_cancel _ _ _ _ _ _ q319 q302 (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                      (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q321 := @Eq.refl ℤ (Int.negSucc 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                    have q322 := Oom.fuse_both _ _ _ _ _ _ q320 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q321
                                                                    have q323 := Oom.fuse_pos _ _ _ _ _ _ q322 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q318
                                                                    let q325 := Oom.V (shield 1000000000000000000 * c.dS)
                                                                    have q327 := fun (q324 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q4 (Oom.dot (Int.negSucc 0) q325 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                                      (Scale.S_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q325 q4 _ _ rfl) q324)
                                                                    have q328 := Oom.fuse_right _ _ _ _ _ _ q3 q302 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                      (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) rfl
                                                                    have q329 := Oom.fuse_left _ _ _ _ _ _ q328 q325 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                    have q330 := Oom.fuse_cancel _ _ _ _ _ _ q329 q4 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q331 := Oom.fuse_both _ _ _ _ _ _ q330 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q332 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                                                                    have q333 := Oom.fuse_right _ _ _ _ _ _ q332 q302 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                      (Int.ofNat 1000000000000000000000000000000000000000000000000000000) rfl
                                                                    have q334 := Oom.fuse_left _ _ _ _ _ _ q333 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
                                                                    have q335 := Oom.fuse_cancel _ _ _ _ _ _ q334 q325 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q336 := Oom.fuse_both _ _ _ _ _ _ q335 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                    let q338 := Oom.V (shield 1000000000000000000 * c.R)
                                                                    have q340 := fun (q337 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) q338 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                                      (Scale.dS_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q338 _ _ _ rfl) q337)
                                                                    have q341 := Oom.fuse_right _ _ _ _ _ _ q3 q302 (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                                      (Int.ofNat 1000000000000000000000000000000000000000000000000000000) rfl
                                                                    have q342 := Oom.fuse_left _ _ _ _ _ _ q341 q338 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                    have q343 := Oom.fuse_cancel _ _ _ _ _ _ q342 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q344 := Oom.fuse_both _ _ _ _ _ _ q343 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q345 := Oom.fuse_right _ _ _ _ _ _ q332 q302 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                                                                    have q346 := Oom.fuse_left _ _ _ _ _ _ q345 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
                                                                    have q347 := Oom.fuse_cancel _ _ _ _ _ _ q346 q338 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q348 := Oom.fuse_both _ _ _ _ _ _ q347 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    let q350 := Oom.V (shield 1000000000000000000 * c.R0)
                                                                    have q352 := fun (q349 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) q350 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                                      (Scale.R_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q350 _ _ _ rfl) q349)
                                                                    have q353 := Oom.fuse_right _ _ _ _ _ _ q3 q302 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                                                                    have q354 := Oom.fuse_left _ _ _ _ _ _ q353 q350 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q355 := Oom.fuse_cancel _ _ _ _ _ _ q354 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q356 := Oom.fuse_both _ _ _ _ _ _ q355 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q357 := Oom.fuse_right _ _ _ _ _ _ q332 q302 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                                    have q358 := Oom.fuse_left _ _ _ _ _ _ q357 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                                    have q359 := Oom.fuse_cancel _ _ _ _ _ _ q358 q350 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q360 := Oom.fuse_both _ _ _ _ _ _ q359 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    let q362 := Oom.V (shield 1000000000000000000 * c.M)
                                                                    have q364 := fun (q361 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) q362 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                                      (Scale.R0_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q362 _ _ _ rfl) q361)
                                                                    have q365 := Oom.fuse_right _ _ _ _ _ _ q3 q302 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                                    have q366 := Oom.fuse_left _ _ _ _ _ _ q365 q362 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q367 := Oom.fuse_cancel _ _ _ _ _ _ q366 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q368 := Oom.fuse_both _ _ _ _ _ _ q367 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q369 := Oom.fuse_cancel _ _ _ _ _ _ q21 q302 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                                                    have q370 := Oom.fuse_cancel _ _ _ _ _ _ q369 q362 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q371 := Oom.fuse_both _ _ _ _ _ _ q370 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q372 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q362 (Oom.dot (Int.negSucc 999999999999999999) q302 Oom.dotZ)))
                                                                      (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                                                    have q373 := Oom.fuse_pos _ _ _ _ _ _ q371 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q372
                                                                    have q374 := Oom.fuse_neg _ _ _ _ _ _ q368 rfl rfl rfl false false q373
                                                                    have q375 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q364 q374)
                                                                    have q376 := Oom.fuse_cancel _ _ _ _ _ _ q369 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q377 := Oom.fuse_both _ _ _ _ _ _ q376 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q378 := Oom.fuse_pos _ _ _ _ _ _ q377 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q375
                                                                    have q379 := Oom.fuse_neg _ _ _ _ _ _ q360 rfl rfl rfl false false q378
                                                                    have q380 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q350 (Oom.dot (Int.negSucc 999999999999999999)
                                                                      (Oom.V c.R0) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q379
                                                                    have q381 := Oom.fuse_cancel _ _ _ _ _ _ q21 q302 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
                                                                    have q382 := Oom.fuse_cancel _ _ _ _ _ _ q381 q350 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q383 := Oom.fuse_both _ _ _ _ _ _ q382 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q384 := Oom.fuse_pos _ _ _ _ _ _ q383 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q380)
                                                                    have q385 := Oom.fuse_neg _ _ _ _ _ _ q356 rfl rfl rfl false false q384
                                                                    have q386 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q352 q385)
                                                                    have q387 := Oom.fuse_cancel _ _ _ _ _ _ q381 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q388 := Oom.fuse_both _ _ _ _ _ _ q387 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q389 := Oom.fuse_pos _ _ _ _ _ _ q388 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q386
                                                                    have q390 := Oom.fuse_neg _ _ _ _ _ _ q348 rfl rfl rfl false false q389
                                                                    have q391 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q338 (Oom.dot (Int.negSucc 999999999999999999)
                                                                      (Oom.V c.R) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q390
                                                                    have q392 := Oom.fuse_cancel _ _ _ _ _ _ q21 q302 (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                                      (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                                                                    have q393 := Oom.fuse_cancel _ _ _ _ _ _ q392 q338 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q394 := Oom.fuse_both _ _ _ _ _ _ q393 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q395 := Oom.fuse_pos _ _ _ _ _ _ q394 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q391)
                                                                    have q396 := Oom.fuse_neg _ _ _ _ _ _ q344 rfl rfl rfl false false q395
                                                                    have q397 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q340 q396)
                                                                    have q398 := Oom.fuse_cancel _ _ _ _ _ _ q392 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q399 := Oom.fuse_both _ _ _ _ _ _ q398 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q400 := Oom.fuse_pos _ _ _ _ _ _ q399 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q397
                                                                    have q401 := Oom.fuse_neg _ _ _ _ _ _ q336 rfl rfl rfl false false q400
                                                                    have q402 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q325 (Oom.dot (Int.negSucc 999999999999999999)
                                                                      (Oom.V c.dS) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q401
                                                                    have q403 := Oom.fuse_cancel _ _ _ _ _ _ q21 q302 (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                      (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                                                                    have q404 := Oom.fuse_cancel _ _ _ _ _ _ q403 q325 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q405 := Oom.fuse_both _ _ _ _ _ _ q404 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q406 := Oom.fuse_pos _ _ _ _ _ _ q405 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q402)
                                                                    have q407 := Oom.fuse_neg _ _ _ _ _ _ q331 rfl rfl rfl false false q406
                                                                    have q408 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q327 q407)
                                                                    have q409 := Oom.fuse_pos _ _ _ _ _ _ q305 rfl rfl rfl true _ q323 q408
                                                                    let q411 := Oom.V (shield 1000000000000000000 * c.S)
                                                                    have q413 := fun (q410 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q6 (Oom.dot (Int.negSucc 0) q411 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                                      (Scale.dp_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q411 q6 _ _ rfl) q410)
                                                                    have q414 := Oom.fuse_right _ _ _ _ _ _ q3 q4 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                                    have q415 := Oom.fuse_left _ _ _ _ _ _ q414 q411 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q416 := Oom.fuse_cancel _ _ _ _ _ _ q415 q6 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q417 := Oom.fuse_both _ _ _ _ _ _ q416 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q418 := Oom.fuse_cancel _ _ _ _ _ _ q21 q4 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                                                    have q419 := Oom.fuse_cancel _ _ _ _ _ _ q418 q411 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q420 := Oom.fuse_both _ _ _ _ _ _ q419 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q421 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q411 (Oom.dot (Int.negSucc 999999999999999999) q4 Oom.dotZ)))
                                                                      (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                                                    have q422 := Oom.fuse_pos _ _ _ _ _ _ q420 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q421
                                                                    have q423 := Oom.fuse_neg _ _ _ _ _ _ q417 rfl rfl rfl false false q422
                                                                    have q424 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q413 q423)
                                                                    have q425 := Oom.fuse_pos _ _ _ _ _ _ q300 rfl rfl rfl true _ q409 q424
                                                                    have q426 := Oom.fuse_cancel _ _ _ _ _ _ q273 q293 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q427 := Oom.fuse_both _ _ _ _ _ _ q426 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                    have q428 := Oom.fuse_neg _ _ _ _ _ _ q427 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q425
                                                                    let q429 := Oom.dot (Int.negSucc 0) q293 Oom.dotZ
                                                                    have q430 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q293 (Oom.dot (Int.ofNat 10000) q70 Oom.dotZ)))) (Oom.Miss false
                                                                      (Oom.dot (Int.negSucc 0) Oom.dotU q429)) _ q289 q296 q428
                                                                    have q431 := Oom.fuse_cancel _ _ _ _ _ _ q262 q293 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                    have q432 := Oom.fuse_both _ _ _ _ _ _ q431 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                    have q433 := Oom.fuse_pos _ _ _ _ _ _ q432 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q430)
                                                                    have q434 := Oom.fuse_left _ _ _ _ _ _ q273 q293 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q435 := Oom.fuse_cancel _ _ _ _ _ _ q434 q267 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q436 := Oom.fuse_both _ _ _ _ _ _ q435 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q437 := Oom.fuse_neg _ _ _ _ _ _ q436 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q433
                                                                    have q438 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q267 (Oom.dot (Int.ofNat 1) q293 Oom.dotZ)))) _ q288 q437
                                                                    have q439 := Oom.fuse_pos _ _ _ _ _ _ q282 rfl rfl rfl true _ q287 (Oom.FM.Forward.toHolds _ _ q438)
                                                                    have q440 := Oom.fuse_neg _ _ _ _ _ _ q278 rfl rfl rfl false false q439
                                                                    have q441 := Oom.fuse_left _ _ _ _ _ _ q21 q6 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                                                    have q442 := Oom.fuse_right _ _ _ _ _ _ q441 q10 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                                                                    have q443 := Oom.fuse_cancel _ _ _ _ _ _ q442 q12 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q444 := Oom.fuse_both _ _ _ _ _ _ q443 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                    have q445 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000) (Int.ofNat 1)
                                                                    have q446 := Oom.fuse_left _ _ _ _ _ _ q445 q6 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                                                    have q447 := Oom.fuse_right _ _ _ _ _ _ q446 q8 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
                                                                    have q448 := Oom.fuse_cancel _ _ _ _ _ _ q447 q10 (Int.negSucc 999999999999999999) (Int.ofNat 1) rfl
                                                                    have q449 := Oom.fuse_both _ _ _ _ _ _ q448 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                    have q450 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000) (Int.ofNat 1)
                                                                    have q451 := Oom.fuse_both _ _ _ _ _ _ q450 q6 (Int.negSucc 9999) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999) rfl
                                                                    have q452 := Oom.fuse_cancel _ _ _ _ _ _ q451 q8 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q453 := Oom.fuse_both _ _ _ _ _ _ q452 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                    have q454 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000010000) (Int.ofNat 1)
                                                                    have q455 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999)
                                                                    have q456 := Oom.fuse_right _ _ _ _ _ _ q454 q4 (Int.negSucc 999999999999999999)
                                                                      (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999) q455
                                                                    have q457 := Oom.fuse_cancel _ _ _ _ _ _ q456 q6 (Int.negSucc 1000000000000000000000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q458 := Oom.fuse_both _ _ _ _ _ _ q457 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                    have q459 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000010000000000000000000000) (Int.ofNat 1)
                                                                    have q460 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                    have q461 := Oom.fuse_right _ _ _ _ _ _ q459 q302 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                      (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q460
                                                                    have q462 := Oom.fuse_cancel _ _ _ _ _ _ q461 q4 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ
                                                                      (Int.ofNat 0))
                                                                    have q463 := Oom.fuse_both _ _ _ _ _ _ q462 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                    have q464 := Oom.fuse_nil (Int.ofNat 1)
                                                                      (Int.ofNat 1000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                      (Int.ofNat 1000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                                    have q465 := Oom.fuse_cancel _ _ _ _ _ _ q464 q302
                                                                      (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                      (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q466 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                    have q467 := Oom.fuse_both _ _ _ _ _ _ q465 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q466
                                                                    have q468 := Oom.fuse_pos _ _ _ _ _ _ q467 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q318
                                                                    have q469 := Oom.fuse_pos _ _ _ _ _ _ q463 rfl rfl rfl true _ q468 q408
                                                                    have q470 := Oom.fuse_pos _ _ _ _ _ _ q458 rfl rfl rfl true _ q469 q424
                                                                    let q472 := Oom.V (shield 1000000000000000000 * c.dp)
                                                                    have q474 := fun (q471 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q8 (Oom.dot (Int.negSucc 0) q472 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                                      (Scale.dJ_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q472 q8 _ _ rfl) q471)
                                                                    have q475 := Oom.fuse_right _ _ _ _ _ _ q3 q6 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                                    have q476 := Oom.fuse_left _ _ _ _ _ _ q475 q472 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q477 := Oom.fuse_cancel _ _ _ _ _ _ q476 q8 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q478 := Oom.fuse_both _ _ _ _ _ _ q477 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q479 := Oom.fuse_cancel _ _ _ _ _ _ q21 q6 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                                                    have q480 := Oom.fuse_cancel _ _ _ _ _ _ q479 q472 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q481 := Oom.fuse_both _ _ _ _ _ _ q480 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q482 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q472 (Oom.dot (Int.negSucc 999999999999999999) q6 Oom.dotZ)))
                                                                      (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                                                    have q483 := Oom.fuse_pos _ _ _ _ _ _ q481 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q482
                                                                    have q484 := Oom.fuse_neg _ _ _ _ _ _ q478 rfl rfl rfl false false q483
                                                                    have q485 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q474 q484)
                                                                    have q486 := Oom.fuse_pos _ _ _ _ _ _ q453 rfl rfl rfl true _ q470 q485
                                                                    let q488 := Oom.V (shield 1000000000000000000 * c.dJ)
                                                                    have q490 := fun (q487 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q10 (Oom.dot (Int.negSucc 0) q488 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                                      (Scale.dT_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q488 q10 _ _ rfl) q487)
                                                                    have q491 := Oom.fuse_right _ _ _ _ _ _ q3 q8 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                                    have q492 := Oom.fuse_left _ _ _ _ _ _ q491 q488 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q493 := Oom.fuse_cancel _ _ _ _ _ _ q492 q10 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q494 := Oom.fuse_both _ _ _ _ _ _ q493 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q495 := Oom.fuse_cancel _ _ _ _ _ _ q21 q8 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                                                    have q496 := Oom.fuse_cancel _ _ _ _ _ _ q495 q488 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q497 := Oom.fuse_both _ _ _ _ _ _ q496 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q498 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q488 (Oom.dot (Int.negSucc 999999999999999999) q8 Oom.dotZ)))
                                                                      (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                                                    have q499 := Oom.fuse_pos _ _ _ _ _ _ q497 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q498
                                                                    have q500 := Oom.fuse_neg _ _ _ _ _ _ q494 rfl rfl rfl false false q499
                                                                    have q501 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q490 q500)
                                                                    have q502 := Oom.fuse_pos _ _ _ _ _ _ q449 rfl rfl rfl true _ q486 q501
                                                                    let q504 := Oom.V (shield 1000000000000000000 * c.dT)
                                                                    have q506 := fun (q503 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q12 (Oom.dot (Int.negSucc 0) q504 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                                      (Scale.h_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q504 q12 _ _ rfl) q503)
                                                                    have q507 := Oom.fuse_right _ _ _ _ _ _ q3 q10 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                                    have q508 := Oom.fuse_left _ _ _ _ _ _ q507 q504 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q509 := Oom.fuse_cancel _ _ _ _ _ _ q508 q12 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q510 := Oom.fuse_both _ _ _ _ _ _ q509 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q511 := Oom.fuse_cancel _ _ _ _ _ _ q21 q10 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                                                    have q512 := Oom.fuse_cancel _ _ _ _ _ _ q511 q504 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q513 := Oom.fuse_both _ _ _ _ _ _ q512 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q514 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q504 (Oom.dot (Int.negSucc 999999999999999999) q10 Oom.dotZ)))
                                                                      (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                                                    have q515 := Oom.fuse_pos _ _ _ _ _ _ q513 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q514
                                                                    have q516 := Oom.fuse_neg _ _ _ _ _ _ q510 rfl rfl rfl false false q515
                                                                    have q517 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q506 q516)
                                                                    have q518 := Oom.fuse_pos _ _ _ _ _ _ q444 rfl rfl rfl true _ q502 q517
                                                                    have q519 := Oom.fuse_cancel _ _ _ _ _ _ q274 q248 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q520 := Oom.fuse_both _ _ _ _ _ _ q519 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                    have q521 := Oom.fuse_neg _ _ _ _ _ _ q520 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q518
                                                                    have q522 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q272 q440 q521)
                                                                    have q523 := Oom.fuse_pos _ _ _ _ _ _ q265 rfl rfl rfl true _ Oom.miss_zero q522
                                                                    have q524 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.s ^ 4)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
                                                                    have q525 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 4)
                                                                    have q526 := Oom.fuse_right _ _ _ _ _ _ q525 q4 (Int.negSucc 3) (Int.ofNat 1) rfl
                                                                    let q527 := Oom.L c.s
                                                                    have q528 := Oom.fuse_left _ _ _ _ _ _ q526 q527 (Int.negSucc 3) (Int.negSucc 0) rfl
                                                                    have q529 := Oom.fuse_cancel _ _ _ _ _ _ q528 q247 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q530 := Oom.fuse_both _ _ _ _ _ _ q529 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                    let q532 := Oom.L (2 ^ c.S)
                                                                    have q534 := fun (q531 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q527 (Oom.dot (Int.negSucc 0) q532 Oom.dotZ)))) => Oom.Laws.L_leRow _ _
                                                                      (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.s_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q532 q527 _ _ rfl) q531)
                                                                    have q535 := Oom.fuse_right _ _ _ _ _ _ q3 q4 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q536 := Oom.fuse_left _ _ _ _ _ _ q535 q532 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q537 := Oom.fuse_cancel _ _ _ _ _ _ q536 q527 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q538 := Oom.fuse_both _ _ _ _ _ _ q537 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q539 := Oom.fuse_cancel _ _ _ _ _ _ q21 q4 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                    have q540 := Oom.fuse_cancel _ _ _ _ _ _ q539 q532 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q541 := Oom.fuse_both _ _ _ _ _ _ q540 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                    have q542 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q532 (Oom.dot (Int.negSucc 0) q4 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _
                                                                      (@Eq.refl ℕ (2 ^ c.S)))
                                                                    have q543 := Oom.fuse_pos _ _ _ _ _ _ q541 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q542
                                                                    have q544 := Oom.fuse_neg _ _ _ _ _ _ q538 rfl rfl rfl false false q543
                                                                    have q545 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q534 q544)
                                                                    have q546 := Oom.fuse_cancel _ _ _ _ _ _ q539 q527 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q547 := Oom.fuse_both _ _ _ _ _ _ q546 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                    have q548 := Oom.fuse_pos _ _ _ _ _ _ q547 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q545
                                                                    have q549 := Oom.fuse_neg _ _ _ _ _ _ q530 rfl rfl rfl false false q548
                                                                    have q550 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q247 (Oom.dot (Int.negSucc 3) q527 Oom.dotZ)))) _ q524 q549
                                                                    have q551 := Oom.fuse_pos _ _ _ _ _ _ q261 rfl rfl rfl true _ q523 (Oom.FM.Forward.toHolds _ _ q550)
                                                                    have q552 := Oom.fuse_neg _ _ _ _ _ _ q256 rfl rfl rfl false false q551
                                                                    have q553 := Oom.fuse_left _ _ _ _ _ _ q21 q4 (Int.ofNat 4) (Int.ofNat 4) rfl
                                                                    have q554 := Oom.fuse_left _ _ _ _ _ _ q553 q6 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                                                    have q555 := Oom.fuse_right _ _ _ _ _ _ q554 q10 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                                                                    have q556 := Oom.fuse_cancel _ _ _ _ _ _ q555 q12 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q557 := Oom.fuse_both _ _ _ _ _ _ q556 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                    have q558 := Oom.fuse_left _ _ _ _ _ _ q445 q4 (Int.ofNat 4) (Int.ofNat 4) rfl
                                                                    have q559 := Oom.fuse_left _ _ _ _ _ _ q558 q6 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                                                    have q560 := Oom.fuse_right _ _ _ _ _ _ q559 q8 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
                                                                    have q561 := Oom.fuse_cancel _ _ _ _ _ _ q560 q10 (Int.negSucc 999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q562 := Oom.fuse_both _ _ _ _ _ _ q561 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                    have q563 := Oom.fuse_left _ _ _ _ _ _ q450 q4 (Int.ofNat 4) (Int.ofNat 4) rfl
                                                                    have q564 := Oom.fuse_both _ _ _ _ _ _ q563 q6 (Int.negSucc 9999) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999) rfl
                                                                    have q565 := Oom.fuse_cancel _ _ _ _ _ _ q564 q8 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q566 := Oom.fuse_both _ _ _ _ _ _ q565 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                    have q567 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996) (Int.ofNat 1)
                                                                    have q568 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                    have q569 := Oom.fuse_right _ _ _ _ _ _ q567 q302 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                      (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999) q568
                                                                    have q570 := Oom.fuse_cancel _ _ _ _ _ _ q569 q4 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ
                                                                      (Int.ofNat 0))
                                                                    have q571 := Oom.fuse_both _ _ _ _ _ _ q570 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                    have q572 := Oom.fuse_nil (Int.ofNat 1)
                                                                      (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                      (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                                    have q573 := Oom.fuse_cancel _ _ _ _ _ _ q572 q302
                                                                      (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                      (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q574 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                    have q575 := Oom.fuse_both _ _ _ _ _ _ q573 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q574
                                                                    have q576 := Oom.fuse_pos _ _ _ _ _ _ q575 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q318
                                                                    have q577 := Oom.fuse_pos _ _ _ _ _ _ q571 rfl rfl rfl true _ q576 q408
                                                                    have q578 := Oom.fuse_both _ _ _ _ _ _ q454 q4 (Int.ofNat 4) (Int.negSucc 999999999999999999)
                                                                      (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995) rfl
                                                                    have q579 := Oom.fuse_cancel _ _ _ _ _ _ q578 q6 (Int.negSucc 1000000000000000000000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q580 := Oom.fuse_both _ _ _ _ _ _ q579 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                    have q581 := Oom.fuse_pos _ _ _ _ _ _ q580 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q577 q424
                                                                    have q582 := Oom.fuse_pos _ _ _ _ _ _ q566 rfl rfl rfl true _ q581 q485
                                                                    have q583 := Oom.fuse_pos _ _ _ _ _ _ q562 rfl rfl rfl true _ q582 q501
                                                                    have q584 := Oom.fuse_pos _ _ _ _ _ _ q557 rfl rfl rfl true _ q583 q517
                                                                    have q585 := Oom.fuse_cancel _ _ _ _ _ _ q239 q242 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q586 := Oom.fuse_both _ _ _ _ _ _ q585 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                    have q587 := Oom.fuse_neg _ _ _ _ _ _ q586 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q584
                                                                    have q588 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q252 q552 q587)
                                                                    have q589 := Oom.fuse_cancel _ _ _ _ _ _ q191 q12 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q590 := Oom.fuse_cancel _ _ _ _ _ _ q589 q242 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q591 := Oom.fuse_both _ _ _ _ _ _ q590 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q592 := Oom.fuse_pos _ _ _ _ _ _ q591 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q588
                                                                    have q593 := Oom.fuse_neg _ _ _ _ _ _ q245 rfl rfl rfl false false q592
                                                                    have q594 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q206 (Oom.dot (Int.ofNat 1) q242 Oom.dotZ)))) _
                                                                      (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@Scale.P_eq c))) q593
                                                                    have q595 := Oom.fuse_pos _ _ _ _ _ _ q222 rfl rfl rfl true _ q238 (Oom.FM.Forward.toHolds _ _ q594)
                                                                    have q596 := Oom.fuse_neg _ _ _ _ _ _ q217 rfl rfl rfl false false q595
                                                                    have q597 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001) (Int.ofNat 1)
                                                                    have q598 := Oom.fuse_left _ _ _ _ _ _ q597 q4 (Int.ofNat 4) (Int.ofNat 4) rfl
                                                                    have q599 := Oom.fuse_left _ _ _ _ _ _ q598 q6 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                                                    have q600 := Oom.fuse_right _ _ _ _ _ _ q599 q8 (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999999) rfl
                                                                    have q601 := Oom.fuse_cancel _ _ _ _ _ _ q600 q10 (Int.negSucc 1000000000000000000) (Int.ofNat 1) rfl
                                                                    have q602 := Oom.fuse_both _ _ _ _ _ _ q601 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                    have q603 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000) (Int.ofNat 1)
                                                                    have q604 := Oom.fuse_left _ _ _ _ _ _ q603 q4 (Int.ofNat 4) (Int.ofNat 4) rfl
                                                                    have q605 := Oom.fuse_both _ _ _ _ _ _ q604 q6 (Int.negSucc 9999) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000001000000000000000000000000000000009999) rfl
                                                                    have q606 := Oom.fuse_cancel _ _ _ _ _ _ q605 q8 (Int.negSucc 1000000000000000000999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q607 := Oom.fuse_both _ _ _ _ _ _ q606 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                    have q608 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000010000) (Int.ofNat 1)
                                                                    have q609 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995)
                                                                    have q610 := Oom.fuse_both _ _ _ _ _ _ q608 q4 (Int.ofNat 4) (Int.negSucc 999999999999999999)
                                                                      (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) q609
                                                                    have q611 := Oom.fuse_cancel _ _ _ _ _ _ q610 q6 (Int.negSucc 1000000000000000001000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q612 := Oom.fuse_both _ _ _ _ _ _ q611 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                    have q613 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996) (Int.ofNat 1)
                                                                    have q614 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                    have q615 := Oom.fuse_right _ _ _ _ _ _ q613 q302 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                      (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999) q614
                                                                    have q616 := Oom.fuse_cancel _ _ _ _ _ _ q615 q4 (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ
                                                                      (Int.ofNat 0))
                                                                    have q617 := Oom.fuse_both _ _ _ _ _ _ q616 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                    have q618 := Oom.fuse_nil (Int.ofNat 1)
                                                                      (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                      (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                                    have q619 := Oom.fuse_cancel _ _ _ _ _ _ q618 q302
                                                                      (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                      (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q620 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                    have q621 := Oom.fuse_both _ _ _ _ _ _ q619 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q620
                                                                    have q622 := Oom.fuse_pos _ _ _ _ _ _ q621 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q318
                                                                    have q623 := Oom.fuse_pos _ _ _ _ _ _ q617 rfl rfl rfl true _ q622 q408
                                                                    have q624 := Oom.fuse_pos _ _ _ _ _ _ q612 rfl rfl rfl true _ q623 q424
                                                                    have q625 := Oom.fuse_pos _ _ _ _ _ _ q607 rfl rfl rfl true _ q624 q485
                                                                    have q626 := Oom.fuse_pos _ _ _ _ _ _ q602 rfl rfl rfl true _ q625 q501
                                                                    have q627 := Oom.fuse_both _ _ _ _ _ _ q554 q10 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000) rfl
                                                                    have q628 := Oom.fuse_cancel _ _ _ _ _ _ q627 q12 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q629 := Oom.fuse_both _ _ _ _ _ _ q628 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                    have q630 := Oom.fuse_pos _ _ _ _ _ _ q629 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q626 q517
                                                                    have q631 := Oom.fuse_cancel _ _ _ _ _ _ q200 q201 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q632 := Oom.fuse_both _ _ _ _ _ _ q631 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                    have q633 := Oom.fuse_neg _ _ _ _ _ _ q632 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q630
                                                                    have q634 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q212 q596 q633)
                                                                    have q635 := Oom.fuse_cancel _ _ _ _ _ _ q193 q201 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                    have q636 := Oom.fuse_both _ _ _ _ _ _ q635 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q637 := Oom.fuse_pos _ _ _ _ _ _ q636 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q634
                                                                    have q638 := Oom.fuse_neg _ _ _ _ _ _ q204 rfl rfl rfl false false q637
                                                                    have q639 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q175 (Oom.dot (Int.ofNat 1) q201 Oom.dotZ)))) _ q196 q638
                                                                    have q640 := Oom.fuse_pos _ _ _ _ _ _ q195 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q639)
                                                                    have q641 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ q164) _ (shield_eq 400) (@Eq.refl Bool true)
                                                                    have q642 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 400)
                                                                    have q643 := Oom.fuse_right _ _ _ _ _ _ q642 q4 (Int.ofNat 400) (Int.negSucc 0) rfl
                                                                    have q644 := Oom.fuse_left _ _ _ _ _ _ q643 q527 (Int.ofNat 400) (Int.ofNat 1) rfl
                                                                    have q645 := Oom.fuse_cancel _ _ _ _ _ _ q644 q174 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q646 := Oom.fuse_both _ _ _ _ _ _ q645 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                    have q647 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.s_eq c))
                                                                    have q648 := Oom.fuse_right _ _ _ _ _ _ q3 q4 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                    have q649 := Oom.fuse_left _ _ _ _ _ _ q648 q532 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q650 := Oom.fuse_cancel _ _ _ _ _ _ q649 q527 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q651 := Oom.fuse_both _ _ _ _ _ _ q650 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q652 := Oom.fuse_cancel _ _ _ _ _ _ q21 q4 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q653 := Oom.fuse_cancel _ _ _ _ _ _ q652 q532 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                    have q654 := Oom.fuse_both _ _ _ _ _ _ q653 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                    have q655 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q532 (Oom.dot (Int.ofNat 1) q4 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _
                                                                      (@Eq.refl ℕ (2 ^ c.S)))
                                                                    have q656 := Oom.fuse_pos _ _ _ _ _ _ q654 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q655
                                                                    have q657 := Oom.fuse_neg _ _ _ _ _ _ q651 rfl rfl rfl false false q656
                                                                    have q658 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q527 (Oom.dot (Int.ofNat 1) q532 Oom.dotZ)))) _ q647 q657
                                                                    have q659 := Oom.fuse_cancel _ _ _ _ _ _ q652 q527 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                    have q660 := Oom.fuse_both _ _ _ _ _ _ q659 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                    have q661 := Oom.fuse_pos _ _ _ _ _ _ q660 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q658)
                                                                    have q662 := Oom.fuse_neg _ _ _ _ _ _ q646 rfl rfl rfl false false q661
                                                                    have q663 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 400) (Int.ofNat 1)
                                                                    have q664 := Oom.fuse_right _ _ _ _ _ _ q663 q302 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                      (Int.negSucc 399999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                                                                    have q665 := Oom.fuse_cancel _ _ _ _ _ _ q664 q4 (Int.negSucc 399) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q666 := Oom.fuse_both _ _ _ _ _ _ q665 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                    have q667 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 400000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                      (Int.ofNat 400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                                    have q668 := Oom.fuse_cancel _ _ _ _ _ _ q667 q302 (Int.negSucc 399999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ
                                                                      (Int.ofNat 0))
                                                                    have q669 := @Eq.refl ℤ (Int.negSucc 400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                    have q670 := Oom.fuse_both _ _ _ _ _ _ q668 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q669
                                                                    have q671 := Oom.fuse_pos _ _ _ _ _ _ q670 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q318
                                                                    have q672 := Oom.fuse_pos _ _ _ _ _ _ q666 rfl rfl rfl true _ q671 q408
                                                                    have q673 := Oom.fuse_right _ _ _ _ _ _ q3 q4 (Int.ofNat 400) (Int.negSucc 399) rfl
                                                                    have q674 := Oom.fuse_cancel _ _ _ _ _ _ q673 q174 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q675 := Oom.fuse_both _ _ _ _ _ _ q674 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                    have q676 := Oom.fuse_neg _ _ _ _ _ _ q675 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q672
                                                                    have q677 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q174 (Oom.dot (Int.ofNat 400) q527 Oom.dotZ)))) (Oom.Miss false
                                                                      (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q174 Oom.dotZ))) _ q641 q662 q676
                                                                    have q678 := Oom.fuse_pos _ _ _ _ _ _ q189 rfl rfl rfl true _ q640 (Oom.FM.Forward.toHolds _ _ q677)
                                                                    have q679 := Oom.fuse_neg _ _ _ _ _ _ q182 rfl rfl rfl false false q678
                                                                    have q680 := Oom.fuse_left _ _ _ _ _ _ q40 q6 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                                                    have q681 := Oom.fuse_both _ _ _ _ _ _ q680 q10 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000) rfl
                                                                    have q682 := Oom.fuse_cancel _ _ _ _ _ _ q681 q12 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q683 := Oom.fuse_both _ _ _ _ _ _ q682 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                    have q684 := Oom.fuse_left _ _ _ _ _ _ q597 q4 (Int.negSucc 395) (Int.negSucc 395) rfl
                                                                    have q685 := Oom.fuse_left _ _ _ _ _ _ q684 q6 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                                                    have q686 := Oom.fuse_right _ _ _ _ _ _ q685 q8 (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999999) rfl
                                                                    have q687 := Oom.fuse_cancel _ _ _ _ _ _ q686 q10 (Int.negSucc 1000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q688 := Oom.fuse_both _ _ _ _ _ _ q687 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                    have q689 := Oom.fuse_left _ _ _ _ _ _ q603 q4 (Int.negSucc 395) (Int.negSucc 395) rfl
                                                                    have q690 := Oom.fuse_both _ _ _ _ _ _ q689 q6 (Int.negSucc 9999) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000001000000000000000000000000000000009999) rfl
                                                                    have q691 := Oom.fuse_cancel _ _ _ _ _ _ q690 q8 (Int.negSucc 1000000000000000000999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q692 := Oom.fuse_both _ _ _ _ _ _ q691 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                    have q693 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000010000000000000000000396) (Int.ofNat 1)
                                                                    have q694 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000010000000000000000000395999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                    have q695 := Oom.fuse_right _ _ _ _ _ _ q693 q302 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                      (Int.negSucc 1000000000000000001000000000000000000000000000000010000000000000000000395999999999999999999999999999999999999999999999999999999999999999999999999) q694
                                                                    have q696 := Oom.fuse_cancel _ _ _ _ _ _ q695 q4 (Int.negSucc 1000000000000000001000000000000000000000000000000010000000000000000000395) (Int.ofNat 1) (@Eq.refl ℤ
                                                                      (Int.ofNat 0))
                                                                    have q697 := Oom.fuse_both _ _ _ _ _ _ q696 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                    have q698 := Oom.fuse_nil (Int.ofNat 1)
                                                                      (Int.ofNat 1000000000000000001000000000000000000000000000000010000000000000000000396000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                      (Int.ofNat 1000000000000000001000000000000000000000000000000010000000000000000000396000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                                    have q699 := Oom.fuse_cancel _ _ _ _ _ _ q698 q302
                                                                      (Int.negSucc 1000000000000000001000000000000000000000000000000010000000000000000000395999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                      (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q700 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000010000000000000000000396000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                    have q701 := Oom.fuse_both _ _ _ _ _ _ q699 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q700
                                                                    have q702 := Oom.fuse_pos _ _ _ _ _ _ q701 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q318
                                                                    have q703 := Oom.fuse_pos _ _ _ _ _ _ q697 rfl rfl rfl true _ q702 q408
                                                                    have q704 := Oom.fuse_both _ _ _ _ _ _ q608 q4 (Int.negSucc 395) (Int.negSucc 999999999999999999)
                                                                      (Int.negSucc 1000000000000000001000000000000000000000000000000010000000000000000000395) rfl
                                                                    have q705 := Oom.fuse_cancel _ _ _ _ _ _ q704 q6 (Int.negSucc 1000000000000000001000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q706 := Oom.fuse_both _ _ _ _ _ _ q705 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                    have q707 := Oom.fuse_pos _ _ _ _ _ _ q706 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q703 q424
                                                                    have q708 := Oom.fuse_pos _ _ _ _ _ _ q692 rfl rfl rfl true _ q707 q485
                                                                    have q709 := Oom.fuse_pos _ _ _ _ _ _ q688 rfl rfl rfl true _ q708 q501
                                                                    have q710 := Oom.fuse_pos _ _ _ _ _ _ q683 rfl rfl rfl true _ q709 q517
                                                                    have q711 := Oom.fuse_cancel _ _ _ _ _ _ q163 q165 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q712 := Oom.fuse_both _ _ _ _ _ _ q711 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                    have q713 := Oom.fuse_neg _ _ _ _ _ _ q712 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q710
                                                                    have q714 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q178 q679 q713)
                                                                    have q715 := Oom.fuse_pos _ _ _ _ _ _ q172 rfl rfl rfl true _ Oom.miss_zero q714
                                                                    have q716 := Oom.fuse_neg _ _ _ _ _ _ q168 rfl rfl rfl false false q715
                                                                    have q717 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q112 (Oom.dot (Int.ofNat 1) q165 Oom.dotZ)))) _
                                                                      (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) q716
                                                                    have q718 := Oom.fuse_pos _ _ _ _ _ _ q121 rfl rfl rfl true _ q161 (Oom.FM.Forward.toHolds _ _ q717)
                                                                    have q719 := Oom.fuse_neg _ _ _ _ _ _ q115 rfl rfl rfl false false q718
                                                                    have q720 := Oom.fuse_left _ _ _ _ _ _ q680 q8 (Int.ofNat 10) (Int.ofNat 10) rfl
                                                                    have q721 := Oom.fuse_both _ _ _ _ _ _ q720 q10 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000) (@Eq.refl ℤ
                                                                      (Int.negSucc 1000000000000000000))
                                                                    have q722 := Oom.fuse_cancel _ _ _ _ _ _ q721 q12 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q723 := Oom.fuse_both _ _ _ _ _ _ q722 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                    have q724 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990) (Int.ofNat 1)
                                                                    have q725 := Oom.fuse_left _ _ _ _ _ _ q724 q4 (Int.negSucc 395) (Int.negSucc 395) rfl
                                                                    have q726 := Oom.fuse_both _ _ _ _ _ _ q725 q6 (Int.negSucc 9999) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999990000000000000009999) rfl
                                                                    have q727 := Oom.fuse_cancel _ _ _ _ _ _ q726 q8 (Int.negSucc 1000000000000000000999999999999999989) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q728 := Oom.fuse_both _ _ _ _ _ _ q727 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                    have q729 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990000000000000010000) (Int.ofNat 1)
                                                                    have q730 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999990000000000000010000000000000000000395)
                                                                    have q731 := Oom.fuse_both _ _ _ _ _ _ q729 q4 (Int.negSucc 395) (Int.negSucc 999999999999999999)
                                                                      (Int.negSucc 1000000000000000000999999999999999990000000000000010000000000000000000395) q730
                                                                    have q732 := Oom.fuse_cancel _ _ _ _ _ _ q731 q6 (Int.negSucc 1000000000000000000999999999999999990000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q733 := Oom.fuse_both _ _ _ _ _ _ q732 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                    have q734 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990000000000000010000000000000000000396) (Int.ofNat 1)
                                                                    have q735 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999990000000000000010000000000000000000395999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                    have q736 := Oom.fuse_right _ _ _ _ _ _ q734 q302 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                      (Int.negSucc 1000000000000000000999999999999999990000000000000010000000000000000000395999999999999999999999999999999999999999999999999999999999999999999999999) q735
                                                                    have q737 := Oom.fuse_cancel _ _ _ _ _ _ q736 q4 (Int.negSucc 1000000000000000000999999999999999990000000000000010000000000000000000395) (Int.ofNat 1) (@Eq.refl ℤ
                                                                      (Int.ofNat 0))
                                                                    have q738 := Oom.fuse_both _ _ _ _ _ _ q737 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                    have q739 := Oom.fuse_nil (Int.ofNat 1)
                                                                      (Int.ofNat 1000000000000000000999999999999999990000000000000010000000000000000000396000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                      (Int.ofNat 1000000000000000000999999999999999990000000000000010000000000000000000396000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                                    have q740 := Oom.fuse_cancel _ _ _ _ _ _ q739 q302
                                                                      (Int.negSucc 1000000000000000000999999999999999990000000000000010000000000000000000395999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                      (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q741 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999990000000000000010000000000000000000396000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                    have q742 := Oom.fuse_both _ _ _ _ _ _ q740 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q741
                                                                    have q743 := Oom.fuse_pos _ _ _ _ _ _ q742 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q318
                                                                    have q744 := Oom.fuse_pos _ _ _ _ _ _ q738 rfl rfl rfl true _ q743 q408
                                                                    have q745 := Oom.fuse_pos _ _ _ _ _ _ q733 rfl rfl rfl true _ q744 q424
                                                                    have q746 := Oom.fuse_pos _ _ _ _ _ _ q728 rfl rfl rfl true _ q745 q485
                                                                    have q747 := Oom.fuse_both _ _ _ _ _ _ q685 q8 (Int.ofNat 10) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999989) rfl
                                                                    have q748 := Oom.fuse_cancel _ _ _ _ _ _ q747 q10 (Int.negSucc 1000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q749 := Oom.fuse_both _ _ _ _ _ _ q748 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                    have q750 := Oom.fuse_pos _ _ _ _ _ _ q749 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q746 q501
                                                                    have q751 := Oom.fuse_pos _ _ _ _ _ _ q723 rfl rfl rfl true _ q750 q517
                                                                    have q752 := Oom.fuse_cancel _ _ _ _ _ _ q98 q99 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q753 := Oom.fuse_both _ _ _ _ _ _ q752 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                    have q754 := Oom.fuse_neg _ _ _ _ _ _ q753 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q751
                                                                    have q755 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q99 (Oom.dot (Int.ofNat 1) q112 (Oom.dot
                                                                      (Int.negSucc 0) q110 Oom.dotZ))))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q99 Oom.dotZ))) _ (And.left q109) q719 q754
                                                                    have q756 := Oom.fuse_pos _ _ _ _ _ _ q108 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q755)
                                                                    have q757 := Oom.fuse_neg _ _ _ _ _ _ q102 rfl rfl rfl false false q756
                                                                    have q758 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q52 (Oom.dot (Int.ofNat 1) q99 Oom.dotZ)))) _
                                                                      (Oom.Laws.L_leRow _ _ q94) q757
                                                                    have q759 := Oom.fuse_pos _ _ _ _ _ _ q68 rfl rfl rfl true _ q93 (Oom.FM.Forward.toHolds _ _ q758)
                                                                    have q760 := Oom.fuse_neg _ _ _ _ _ _ q61 rfl rfl rfl false false q759
                                                                    have q761 := Oom.fuse_left _ _ _ _ _ _ q684 q6 (Int.negSucc 10000) (Int.negSucc 10000) rfl
                                                                    have q762 := Oom.fuse_both _ _ _ _ _ _ q761 q8 (Int.ofNat 10) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999989) rfl
                                                                    have q763 := Oom.fuse_cancel _ _ _ _ _ _ q762 q10 (Int.negSucc 1000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q764 := Oom.fuse_both _ _ _ _ _ _ q763 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                    have q765 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990000000000000010001) (Int.ofNat 1)
                                                                    have q766 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999990000000000000010001000000000000000395)
                                                                    have q767 := Oom.fuse_both _ _ _ _ _ _ q765 q4 (Int.negSucc 395) (Int.negSucc 999999999999999999)
                                                                      (Int.negSucc 1000000000000000000999999999999999990000000000000010001000000000000000395) q766
                                                                    have q768 := Oom.fuse_cancel _ _ _ _ _ _ q767 q6 (Int.negSucc 1000000000000000000999999999999999990000000000000010000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q769 := Oom.fuse_both _ _ _ _ _ _ q768 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                    have q770 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990000000000000010001000000000000000396) (Int.ofNat 1)
                                                                    have q771 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999990000000000000010001000000000000000395999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                    have q772 := Oom.fuse_right _ _ _ _ _ _ q770 q302 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                      (Int.negSucc 1000000000000000000999999999999999990000000000000010001000000000000000395999999999999999999999999999999999999999999999999999999999999999999999999) q771
                                                                    have q773 := Oom.fuse_cancel _ _ _ _ _ _ q772 q4 (Int.negSucc 1000000000000000000999999999999999990000000000000010001000000000000000395) (Int.ofNat 1) (@Eq.refl ℤ
                                                                      (Int.ofNat 0))
                                                                    have q774 := Oom.fuse_both _ _ _ _ _ _ q773 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                    have q775 := Oom.fuse_nil (Int.ofNat 1)
                                                                      (Int.ofNat 1000000000000000000999999999999999990000000000000010001000000000000000396000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                      (Int.ofNat 1000000000000000000999999999999999990000000000000010001000000000000000396000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                                    have q776 := Oom.fuse_cancel _ _ _ _ _ _ q775 q302
                                                                      (Int.negSucc 1000000000000000000999999999999999990000000000000010001000000000000000395999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                      (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q777 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999990000000000000010001000000000000000396000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                    have q778 := Oom.fuse_both _ _ _ _ _ _ q776 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q777
                                                                    have q779 := Oom.fuse_pos _ _ _ _ _ _ q778 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q318
                                                                    have q780 := Oom.fuse_pos _ _ _ _ _ _ q774 rfl rfl rfl true _ q779 q408
                                                                    have q781 := Oom.fuse_pos _ _ _ _ _ _ q769 rfl rfl rfl true _ q780 q424
                                                                    have q782 := Oom.fuse_both _ _ _ _ _ _ q725 q6 (Int.negSucc 10000) (Int.negSucc 999999999999999999)
                                                                      (Int.negSucc 1000000000000000000999999999999999990000000000000010000) rfl
                                                                    have q783 := Oom.fuse_cancel _ _ _ _ _ _ q782 q8 (Int.negSucc 1000000000000000000999999999999999989) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q784 := Oom.fuse_both _ _ _ _ _ _ q783 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                    have q785 := Oom.fuse_pos _ _ _ _ _ _ q784 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q781 q485
                                                                    have q786 := Oom.fuse_pos _ _ _ _ _ _ q764 rfl rfl rfl true _ q785 q501
                                                                    have q787 := Oom.fuse_both _ _ _ _ _ _ q42 q10 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000) rfl
                                                                    have q788 := Oom.fuse_cancel _ _ _ _ _ _ q787 q12 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q789 := Oom.fuse_both _ _ _ _ _ _ q788 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                    have q790 := Oom.fuse_pos _ _ _ _ _ _ q789 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q786 q517
                                                                    have q791 := Oom.fuse_cancel _ _ _ _ _ _ q13 q51 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q792 := Oom.fuse_both _ _ _ _ _ _ q791 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                    have q793 := Oom.fuse_neg _ _ _ _ _ _ q792 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q790
                                                                    have q794 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q57 q760 q793)
                                                                    have q795 := Oom.fuse_cancel _ _ _ _ _ _ q26 q51 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                    have q796 := Oom.fuse_both _ _ _ _ _ _ q795 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q797 := Oom.fuse_pos _ _ _ _ _ _ q796 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q794
                                                                    have q798 := Oom.fuse_left _ _ _ _ _ _ q13 q51 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q799 := Oom.fuse_cancel _ _ _ _ _ _ q798 q32 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q800 := Oom.fuse_both _ _ _ _ _ _ q799 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q801 := Oom.fuse_neg _ _ _ _ _ _ q800 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q797
                                                                    have q802 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q32 (Oom.dot (Int.ofNat 1) q51 Oom.dotZ)))) _
                                                                      (Oom.Laws.L_leRow _ _ (@Format.bases c f)) q801
                                                                    have q803 := Oom.fuse_cancel _ _ _ _ _ _ q26 q32 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                    have q804 := Oom.fuse_both _ _ _ _ _ _ q803 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q805 := Oom.fuse_pos _ _ _ _ _ _ q804 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q802)
                                                                    have q806 := Oom.fuse_right _ _ _ _ _ _ q3 q14 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                    have q807 := Oom.fuse_left _ _ _ _ _ _ q806 (Oom.L t.τ) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q808 := Oom.fuse_cancel _ _ _ _ _ _ q807 q31 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q809 := Oom.fuse_both _ _ _ _ _ _ q808 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q810 := Oom.fuse_cancel _ _ _ _ _ _ q21 q14 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q811 := Oom.fuse_cancel _ _ _ _ _ _ q810 (Oom.L t.τ) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                    have q812 := Oom.fuse_both _ _ _ _ _ _ q811 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                    have q813 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L t.τ) (Oom.dot (Int.ofNat 1) q14 Oom.dotZ))) (Oom.Laws.L_leRow _ _
                                                                      (@small c f t))
                                                                    have q814 := Oom.fuse_pos _ _ _ _ _ _ q812 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q813
                                                                    have q815 := Oom.fuse_neg _ _ _ _ _ _ q809 rfl rfl rfl false false q814
                                                                    have q816 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q31 (Oom.dot (Int.ofNat 1) (Oom.L t.τ) Oom.dotZ)))) _
                                                                      (Oom.Laws.L_leRow _ _ (@copies c f t)) q815
                                                                    have q817 := Oom.fuse_pos _ _ _ _ _ _ q48 rfl rfl rfl true _ q805 (Oom.FM.Forward.toHolds _ _ q816)
                                                                    have q818 := Oom.fuse_neg _ _ _ _ _ _ q39 rfl rfl rfl false false q817
                                                                    have q819 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990) (Int.ofNat 3)
                                                                    have q820 := Oom.fuse_left _ _ _ _ _ _ q819 q4 (Int.negSucc 395) (Int.negSucc 131) rfl
                                                                    have q821 := Oom.fuse_both _ _ _ _ _ _ q820 q6 (Int.negSucc 10000) (Int.negSucc 999999999999999999) (Int.negSucc 333333333333333333666666666666666663333333333333336666) rfl
                                                                    have q822 := Oom.fuse_cancel _ _ _ _ _ _ q821 q8 (Int.negSucc 1000000000000000000999999999999999989) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q823 := Oom.fuse_both _ _ _ _ _ _ q822 Oom.dotU (Int.negSucc 59) (Int.ofNat 0) (Int.negSucc 19) rfl
                                                                    have q824 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 333333333333333333666666666666666663333333333333336667) (Int.ofNat 4)
                                                                    have q825 := @Eq.refl ℤ (Int.negSucc 333333333333333333666666666666666663333333333333336667000000000000000131)
                                                                    have q826 := Oom.fuse_both _ _ _ _ _ _ q824 q4 (Int.negSucc 131) (Int.negSucc 999999999999999999)
                                                                      (Int.negSucc 83333333333333333416666666666666665833333333333334166750000000000000032) q825
                                                                    have q827 := Oom.fuse_cancel _ _ _ _ _ _ q826 q6 (Int.negSucc 333333333333333333666666666666666663333333333333336666) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q828 := Oom.fuse_both _ _ _ _ _ _ q827 Oom.dotU (Int.negSucc 19) (Int.ofNat 0) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 19))
                                                                    have q829 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 83333333333333333416666666666666665833333333333334166750000000000000033) (Int.ofNat 5)
                                                                    have q830 := @Eq.refl ℤ (Int.negSucc 83333333333333333416666666666666665833333333333334166750000000000000032999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                    have q831 := Oom.fuse_right _ _ _ _ _ _ q829 q302 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                      (Int.negSucc 16666666666666666683333333333333333166666666666666833350000000000000006599999999999999999999999999999999999999999999999999999999999999999999999) q830
                                                                    have q832 := Oom.fuse_cancel _ _ _ _ _ _ q831 q4 (Int.negSucc 83333333333333333416666666666666665833333333333334166750000000000000032) (Int.ofNat 1) (@Eq.refl ℤ
                                                                      (Int.ofNat 0))
                                                                    have q833 := Oom.fuse_both _ _ _ _ _ _ q832 Oom.dotU (Int.negSucc 4) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 4))
                                                                    have q834 := Oom.fuse_nil (Int.ofNat 1)
                                                                      (Int.ofNat 16666666666666666683333333333333333166666666666666833350000000000000006600000000000000000000000000000000000000000000000000000000000000000000000)
                                                                      (Int.ofNat 16666666666666666683333333333333333166666666666666833350000000000000006600000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                                    have q835 := Oom.fuse_cancel _ _ _ _ _ _ q834 q302
                                                                      (Int.negSucc 16666666666666666683333333333333333166666666666666833350000000000000006599999999999999999999999999999999999999999999999999999999999999999999999)
                                                                      (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q836 := @Eq.refl ℤ (Int.negSucc 16666666666666666683333333333333333166666666666666833350000000000000006600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                    have q837 := Oom.fuse_both _ _ _ _ _ _ q835 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q836
                                                                    have q838 := Oom.fuse_pos _ _ _ _ _ _ q837 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q318
                                                                    have q839 := Oom.fuse_pos _ _ _ _ _ _ q833 rfl rfl rfl true _ q838 q408
                                                                    have q840 := Oom.fuse_pos _ _ _ _ _ _ q828 rfl rfl rfl true _ q839 q424
                                                                    have q841 := Oom.fuse_pos _ _ _ _ _ _ q823 rfl rfl rfl true _ q840 q485
                                                                    have q842 := Oom.fuse_both _ _ _ _ _ _ q763 Oom.dotU (Int.negSucc 59) (Int.ofNat 0) (Int.negSucc 59) rfl
                                                                    have q843 := Oom.fuse_pos _ _ _ _ _ _ q842 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q841 q501
                                                                    have q844 := Oom.fuse_both _ _ _ _ _ _ q788 Oom.dotU (Int.negSucc 59) (Int.ofNat 0) (Int.negSucc 59) rfl
                                                                    have q845 := Oom.fuse_pos _ _ _ _ _ _ q844 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q843 q517
                                                                    have q848 := fun (q846 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q14 (Oom.dot (Int.negSucc 0) (Oom.L
                                                                      (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Scale.M_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q14 _ _ rfl) q846)
                                                                    have q849 := Oom.fuse_left _ _ _ _ _ _ q3 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q850 := Oom.fuse_cancel _ _ _ _ _ _ q849 q14 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q851 := Oom.fuse_both _ _ _ _ _ _ q850 Oom.dotU (Int.ofNat 0) (Int.negSucc 58) (Int.ofNat 59) (@Eq.refl ℤ (Int.ofNat 59))
                                                                    have q852 := Oom.fuse_cancel _ _ _ _ _ _ q21 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q853 := Oom.fuse_both _ _ _ _ _ _ q852 Oom.dotU (Int.ofNat 59) (Int.negSucc 58) (Int.ofNat 0) rfl
                                                                    have q854 := Oom.Laws.L_num_lo _ _ (shield_eq 1000000000000000000) 59 rfl
                                                                    have q855 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 58) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 1000000000000000000)) Oom.dotZ)) q854
                                                                    have q856 := Oom.fuse_pos _ _ _ _ _ _ q853 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q855
                                                                    have q857 := Oom.fuse_neg _ _ _ _ _ _ q851 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q856
                                                                    have q858 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q848 q857)
                                                                    have q859 := Oom.fuse_both _ _ _ _ _ _ q45 Oom.dotU (Int.negSucc 0) (Int.negSucc 58) (Int.negSucc 59) rfl
                                                                    have q860 := Oom.fuse_pos _ _ _ _ _ _ q859 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q845 q858
                                                                    have q861 := Oom.fuse_cancel _ _ _ _ _ _ q15 q16 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q862 := Oom.fuse_both _ _ _ _ _ _ q861 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                    have q863 := Oom.fuse_neg _ _ _ _ _ _ q862 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q860
                                                                    have q864 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q35 q818 q863)
                                                                    have q865 := Oom.fuse_pos _ _ _ _ _ _ q29 rfl rfl rfl true _ Oom.miss_zero q864
                                                                    have q866 := Oom.fuse_neg _ _ _ _ _ _ q20 rfl rfl rfl false false q865
                                                                    have q867 := Oom.fuse_both _ _ _ _ _ _ q21 q4 (Int.ofNat 396) (Int.ofNat 4) (Int.ofNat 400) rfl
                                                                    have q868 := Oom.fuse_both _ _ _ _ _ _ q867 q6 (Int.ofNat 10001) (Int.negSucc 10003) (Int.negSucc 2) rfl
                                                                    have q869 := Oom.fuse_cancel _ _ _ _ _ _ q868 q8 (Int.negSucc 9) (Int.ofNat 10) rfl
                                                                    have q870 := Oom.fuse_cancel _ _ _ _ _ _ q869 q10 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q871 := Oom.fuse_cancel _ _ _ _ _ _ q870 q12 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                    have q872 := Oom.fuse_left _ _ _ _ _ _ q871 q14 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q873 := Oom.fuse_cancel _ _ _ _ _ _ q872 q18 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q874 := Oom.fuse_both _ _ _ _ _ _ q873 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                    have q875 := Oom.fuse_right _ _ _ _ _ _ q21 q302 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q876 := Oom.fuse_left _ _ _ _ _ _ q875 q4 (Int.ofNat 400) (Int.ofNat 400) rfl
                                                                    have q877 := Oom.fuse_left _ _ _ _ _ _ q876 q6 (Int.negSucc 2) (Int.negSucc 2) rfl
                                                                    have q878 := Oom.fuse_cancel _ _ _ _ _ _ q877 q14 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q879 := Oom.fuse_both _ _ _ _ _ _ q878 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                    have q880 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 1)
                                                                    have q881 := Oom.fuse_left _ _ _ _ _ _ q880 q302 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q882 := Oom.fuse_both _ _ _ _ _ _ q881 q4 (Int.ofNat 400) (Int.negSucc 999999999999999999) (Int.negSucc 2999999999999999599) rfl
                                                                    have q883 := Oom.fuse_cancel _ _ _ _ _ _ q882 q6 (Int.negSucc 2) (Int.ofNat 1) rfl
                                                                    have q884 := Oom.fuse_both _ _ _ _ _ _ q883 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                    have q885 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2999999999999999600)
                                                                      (Int.ofNat 2999999999999999599999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                    have q886 := @Eq.refl ℤ (Int.negSucc 2999999999999999599999999999999999999999999999999999999999999999999999999999999999999999998)
                                                                    have q887 := Oom.fuse_both _ _ _ _ _ _ q885 q302 (Int.ofNat 1) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q886
                                                                    have q888 := Oom.fuse_cancel _ _ _ _ _ _ q887 q4 (Int.negSucc 2999999999999999599) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q889 := Oom.fuse_both _ _ _ _ _ _ q888 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q890 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000)
                                                                    have q891 := Oom.fuse_cancel _ _ _ _ _ _ q890 q302 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q892 := Oom.fuse_both _ _ _ _ _ _ q891 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                                    have q893 := Oom.fuse_pos _ _ _ _ _ _ q892 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q318
                                                                    have q894 := Oom.fuse_pos _ _ _ _ _ _ q889 rfl rfl rfl true _ q893 q408
                                                                    have q895 := Oom.fuse_pos _ _ _ _ _ _ q884 rfl rfl rfl true _ q894 q424
                                                                    have q896 := Oom.fuse_right _ _ _ _ _ _ q3 q302 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                    let q897 := Oom.L (2 ^ c.M)
                                                                    have q898 := Oom.fuse_left _ _ _ _ _ _ q896 q897 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q899 := Oom.fuse_cancel _ _ _ _ _ _ q898 q14 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q900 := Oom.fuse_both _ _ _ _ _ _ q899 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q901 := Oom.fuse_cancel _ _ _ _ _ _ q21 q302 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q902 := Oom.fuse_cancel _ _ _ _ _ _ q901 q897 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                    have q903 := Oom.fuse_both _ _ _ _ _ _ q902 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                    have q904 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q897 (Oom.dot (Int.ofNat 1) q302 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _
                                                                      (@Eq.refl ℕ (2 ^ c.M)))
                                                                    have q905 := Oom.fuse_pos _ _ _ _ _ _ q903 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q904
                                                                    have q906 := Oom.fuse_neg _ _ _ _ _ _ q900 rfl rfl rfl false false q905
                                                                    have q907 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q14 (Oom.dot (Int.ofNat 1) q897 Oom.dotZ)))) _
                                                                      (Oom.Laws.L_leRow _ _ (Scale.M_upper c)) q906
                                                                    have q908 := Oom.fuse_pos _ _ _ _ _ _ q879 rfl rfl rfl true _ q895 (Oom.FM.Forward.toHolds _ _ q907)
                                                                    let q910 := Oom.L q2
                                                                    have q913 := Oom.fuse_right _ _ _ _ _ _ q3 q4 (Int.ofNat 4) (Int.negSucc 3) rfl
                                                                    have q914 := Oom.fuse_right _ _ _ _ _ _ q913 q6 (Int.negSucc 10003) (Int.ofNat 10004) rfl
                                                                    have q915 := Oom.fuse_right _ _ _ _ _ _ q914 q8 (Int.ofNat 10) (Int.negSucc 9) rfl
                                                                    have q916 := Oom.fuse_right _ _ _ _ _ _ q915 q10 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                    have q917 := Oom.fuse_right _ _ _ _ _ _ q916 q12 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q918 := Oom.fuse_left _ _ _ _ _ _ q917 q910 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q919 := Oom.fuse_cancel _ _ _ _ _ _ q918 q18 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q920 := Oom.fuse_both _ _ _ _ _ _ q919 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                    have q921 := Oom.fuse_cancel _ _ _ _ _ _ q21 q4 (Int.negSucc 3) (Int.ofNat 4) rfl
                                                                    have q922 := Oom.fuse_cancel _ _ _ _ _ _ q921 q6 (Int.ofNat 10004) (Int.negSucc 10003) rfl
                                                                    have q923 := Oom.fuse_cancel _ _ _ _ _ _ q922 q8 (Int.negSucc 9) (Int.ofNat 10) rfl
                                                                    have q924 := Oom.fuse_cancel _ _ _ _ _ _ q923 q10 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q925 := Oom.fuse_cancel _ _ _ _ _ _ q924 q12 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                    have q926 := Oom.fuse_cancel _ _ _ _ _ _ q925 q910 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q927 := Oom.fuse_both _ _ _ _ _ _ q926 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                    let q929 := Oom.L (c.p ^ 4)
                                                                    let q930 := Oom.L (c.E / c.H)
                                                                    let q931 := Oom.dot (Int.negSucc 0) q930 Oom.dotZ
                                                                    have q935 := fun (q928 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q910 (Oom.dot (Int.negSucc 0) q929 q931)))) (q932 : Oom.Miss false (Oom.dot
                                                                      (Int.negSucc 0) Oom.dotU q931)) (q933 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q929 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl
                                                                      (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q910 _ _ _ (@Oom.Order.step _ _ q930 q929 _ q931 rfl) rfl) q928) q932 q933
                                                                    have q936 := Oom.fuse_left _ _ _ _ _ _ q917 q930 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q937 := Oom.fuse_left _ _ _ _ _ _ q936 q929 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                    have q938 := Oom.fuse_cancel _ _ _ _ _ _ q937 q910 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q939 := Oom.fuse_both _ _ _ _ _ _ q938 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q940 := Oom.fuse_left _ _ _ _ _ _ q21 q4 (Int.negSucc 3) (Int.negSucc 3) rfl
                                                                    have q941 := Oom.fuse_both _ _ _ _ _ _ q940 q6 (Int.ofNat 10004) (Int.negSucc 3) (Int.ofNat 10000) rfl
                                                                    have q942 := Oom.fuse_left _ _ _ _ _ _ q941 q8 (Int.negSucc 9) (Int.negSucc 9) rfl
                                                                    have q943 := Oom.fuse_left _ _ _ _ _ _ q942 q10 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                    have q944 := Oom.fuse_left _ _ _ _ _ _ q943 q12 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q945 := Oom.fuse_left _ _ _ _ _ _ q944 q930 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q946 := Oom.fuse_cancel _ _ _ _ _ _ q945 q929 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q947 := Oom.fuse_both _ _ _ _ _ _ q946 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                    have q948 := Oom.fuse_cancel _ _ _ _ _ _ q921 q6 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                                                                    have q949 := Oom.fuse_cancel _ _ _ _ _ _ q948 q8 (Int.negSucc 9) (Int.ofNat 10) rfl
                                                                    have q950 := Oom.fuse_cancel _ _ _ _ _ _ q949 q10 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q951 := Oom.fuse_cancel _ _ _ _ _ _ q950 q12 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q952 := Oom.fuse_cancel _ _ _ _ _ _ q951 q930 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q953 := Oom.fuse_both _ _ _ _ _ _ q952 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                    have q956 := Oom.binary_num _ _ (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true)
                                                                    have q957 := Oom.binary_eq _ _ (Scale.T_eq c) (Binary.pow c.dT q956)
                                                                    have q958 := Oom.binary_eq _ _ (Scale.p_eq c) (Binary.pow c.dp q956)
                                                                    have q959 := Oom.binary_eq _ _ (Scale.h_eq c) (Binary.pow (shield 10000) q958)
                                                                    have q960 := Oom.binary_eq _ _ (Scale.s_eq c) (Binary.pow c.S q956)
                                                                    have q961 := Binary.div (Binary.mul (Binary.pow c.h q956) q959) (Binary.pow 4 q960)
                                                                    have q962 := Binary.mul q957 (Oom.binary_eq _ _ (Scale.P_eq c) q961)
                                                                    have q963 := Oom.binary_eq _ _ (Scale.H_eq c) (Binary.pow c.dH q956)
                                                                    have q965 := fun (q954 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q930 (Oom.dot (Int.ofNat 1) q110 (Oom.dot (Int.negSucc 0) q175 Oom.dotZ)))))
                                                                      (q955 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q110 Oom.dotZ))) => Oom.Laws.L_div_exact _ _ _ rfl (Oom.binary_eq _ _
                                                                      (Scale.E_eq c) q962) q963 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q930 _ _ _ (@Oom.Order.step _ _ q175 q110 _ _ rfl) rfl) q954) q955
                                                                    have q966 := Oom.fuse_right _ _ _ _ _ _ q913 q6 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                                                                    have q967 := Oom.fuse_right _ _ _ _ _ _ q966 q8 (Int.ofNat 10) (Int.negSucc 9) rfl
                                                                    have q968 := Oom.fuse_right _ _ _ _ _ _ q967 q10 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                    have q969 := Oom.fuse_right _ _ _ _ _ _ q968 q12 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                    have q970 := Oom.fuse_left _ _ _ _ _ _ q969 q175 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q971 := Oom.fuse_left _ _ _ _ _ _ q970 q110 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q972 := Oom.fuse_cancel _ _ _ _ _ _ q971 q930 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q973 := Oom.fuse_both _ _ _ _ _ _ q972 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                    have q974 := Oom.fuse_left _ _ _ _ _ _ q940 q6 (Int.ofNat 10000) (Int.ofNat 10000) rfl
                                                                    have q975 := Oom.fuse_cancel _ _ _ _ _ _ q974 q8 (Int.negSucc 9) (Int.ofNat 10) rfl
                                                                    have q976 := Oom.fuse_left _ _ _ _ _ _ q975 q10 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                    have q977 := Oom.fuse_left _ _ _ _ _ _ q976 q12 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                    have q978 := Oom.fuse_left _ _ _ _ _ _ q977 q175 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q979 := Oom.fuse_cancel _ _ _ _ _ _ q978 q110 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                    have q980 := Oom.fuse_both _ _ _ _ _ _ q979 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                    have q981 := Oom.fuse_cancel _ _ _ _ _ _ q948 q10 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                    have q982 := Oom.fuse_cancel _ _ _ _ _ _ q981 q12 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q983 := Oom.fuse_cancel _ _ _ _ _ _ q982 q175 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q984 := Oom.fuse_both _ _ _ _ _ _ q983 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q987 := fun (q985 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q175 q209))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _
                                                                      (Scale.E_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q201 q175 _ q209 rfl) q985)
                                                                    have q988 := Oom.fuse_right _ _ _ _ _ _ q966 q10 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q989 := Oom.fuse_right _ _ _ _ _ _ q988 q12 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                    have q990 := Oom.fuse_left _ _ _ _ _ _ q989 q201 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                    have q991 := Oom.fuse_cancel _ _ _ _ _ _ q990 q175 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q992 := Oom.fuse_both _ _ _ _ _ _ q991 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                    have q997 := fun (q993 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q201 (Oom.dot (Int.negSucc 0) q206 (Oom.dot
                                                                      (Int.negSucc 0) q207 Oom.dotZ))))) (q994 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q207 Oom.dotZ))) (q995 : Oom.Miss false (Oom.dot
                                                                      (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q206 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q201 _ _ _
                                                                      (@Oom.Order.step _ _ q207 q206 _ _ rfl) rfl) q993) q994 q995
                                                                    have q998 := Oom.fuse_left _ _ _ _ _ _ q988 q207 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q999 := Oom.fuse_right _ _ _ _ _ _ q998 q12 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                    have q1000 := Oom.fuse_left _ _ _ _ _ _ q999 q206 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                    have q1001 := Oom.fuse_cancel _ _ _ _ _ _ q1000 q201 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q1002 := Oom.fuse_both _ _ _ _ _ _ q1001 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                    have q1003 := Oom.fuse_left _ _ _ _ _ _ q948 q10 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q1004 := Oom.fuse_left _ _ _ _ _ _ q1003 q207 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                    have q1005 := Oom.fuse_cancel _ _ _ _ _ _ q1004 q12 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q1006 := Oom.fuse_cancel _ _ _ _ _ _ q1005 q206 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q1007 := Oom.fuse_both _ _ _ _ _ _ q1006 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                    have q1010 := fun (q1008 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q207 (Oom.dot (Int.negSucc 0) q225 Oom.dotZ)))) => Oom.Laws.L_leRow _ _
                                                                      (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.T_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q225 q207 _ _ rfl) q1008)
                                                                    have q1011 := Oom.fuse_right _ _ _ _ _ _ q3 q10 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q1012 := Oom.fuse_left _ _ _ _ _ _ q1011 q225 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q1013 := Oom.fuse_cancel _ _ _ _ _ _ q1012 q207 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q1014 := Oom.fuse_both _ _ _ _ _ _ q1013 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q1015 := Oom.fuse_cancel _ _ _ _ _ _ q21 q10 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                    have q1016 := Oom.fuse_cancel _ _ _ _ _ _ q1015 q225 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q1017 := Oom.fuse_both _ _ _ _ _ _ q1016 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                    have q1018 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q225 (Oom.dot (Int.negSucc 0) q10 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _
                                                                      (@Eq.refl ℕ (2 ^ c.dT)))
                                                                    have q1019 := Oom.fuse_pos _ _ _ _ _ _ q1017 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1018
                                                                    have q1020 := Oom.fuse_neg _ _ _ _ _ _ q1014 rfl rfl rfl false false q1019
                                                                    have q1021 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1010 q1020)
                                                                    have q1022 := Oom.fuse_cancel _ _ _ _ _ _ q1015 q207 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q1023 := Oom.fuse_both _ _ _ _ _ _ q1022 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                    have q1024 := Oom.fuse_pos _ _ _ _ _ _ q1023 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1021
                                                                    have q1027 := fun (q1025 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q206 q250))) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@Oom.eq_bwd _ _
                                                                      (Scale.P_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q242 q206 _ q250 rfl) q1025)
                                                                    have q1028 := Oom.fuse_right _ _ _ _ _ _ q966 q12 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q1029 := Oom.fuse_left _ _ _ _ _ _ q1028 q242 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                    have q1030 := Oom.fuse_cancel _ _ _ _ _ _ q1029 q206 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q1031 := Oom.fuse_both _ _ _ _ _ _ q1030 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    let q1034 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q247 Oom.dotZ)
                                                                    have q1036 := fun (q1032 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q242 (Oom.dot (Int.ofNat 1) q247 q270)))) (q1033 : Oom.Miss false q1034) =>
                                                                      Oom.Laws.L_div_exact _ _ _ rfl (Binary.mul (Binary.pow c.h q956) q959) (Binary.pow 4 q960) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q242 _ _ _
                                                                      (@Oom.Order.step _ _ q248 q247 _ q270 rfl) rfl) q1032) q1033
                                                                    have q1037 := Oom.fuse_left _ _ _ _ _ _ q1028 q248 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q1038 := Oom.fuse_left _ _ _ _ _ _ q1037 q247 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                    have q1039 := Oom.fuse_cancel _ _ _ _ _ _ q1038 q242 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q1040 := Oom.fuse_both _ _ _ _ _ _ q1039 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q1041 := Oom.fuse_left _ _ _ _ _ _ q921 q6 (Int.ofNat 10000) (Int.ofNat 10000) rfl
                                                                    have q1042 := Oom.fuse_left _ _ _ _ _ _ q1041 q12 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q1043 := Oom.fuse_left _ _ _ _ _ _ q1042 q248 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                    have q1044 := Oom.fuse_cancel _ _ _ _ _ _ q1043 q247 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q1045 := Oom.fuse_both _ _ _ _ _ _ q1044 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                    have q1046 := Oom.fuse_cancel _ _ _ _ _ _ q21 q6 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                                                                    have q1047 := Oom.fuse_cancel _ _ _ _ _ _ q1046 q12 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                    have q1048 := Oom.fuse_cancel _ _ _ _ _ _ q1047 q248 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q1049 := Oom.fuse_both _ _ _ _ _ _ q1048 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    let q1051 := Oom.dot (Int.negSucc 0) q268 Oom.dotZ
                                                                    have q1055 := fun (q1050 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q248 (Oom.dot (Int.negSucc 0) q267 q1051)))) (q1052 : Oom.Miss false
                                                                      (Oom.dot (Int.negSucc 0) Oom.dotU q1051)) (q1053 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q267 Oom.dotZ))) =>
                                                                      Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q248 _ _ _ (@Oom.Order.step _ _ q268 q267 _ q1051 rfl) rfl) q1050) q1052 q1053
                                                                    have q1056 := Oom.fuse_right _ _ _ _ _ _ q3 q6 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                                                                    have q1057 := Oom.fuse_right _ _ _ _ _ _ q1056 q12 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q1058 := Oom.fuse_left _ _ _ _ _ _ q1057 q268 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q1059 := Oom.fuse_left _ _ _ _ _ _ q1058 q267 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                    have q1060 := Oom.fuse_cancel _ _ _ _ _ _ q1059 q248 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q1061 := Oom.fuse_both _ _ _ _ _ _ q1060 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                    have q1062 := Oom.fuse_left _ _ _ _ _ _ q1046 q12 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q1063 := Oom.fuse_left _ _ _ _ _ _ q1062 q268 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q1064 := Oom.fuse_cancel _ _ _ _ _ _ q1063 q267 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q1065 := Oom.fuse_both _ _ _ _ _ _ q1064 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q1066 := Oom.fuse_cancel _ _ _ _ _ _ q21 q12 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                    have q1067 := Oom.fuse_cancel _ _ _ _ _ _ q1066 q268 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q1068 := Oom.fuse_both _ _ _ _ _ _ q1067 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                    have q1069 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q268 (Oom.dot (Int.negSucc 0) q12 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _
                                                                      (@Eq.refl ℕ q240))
                                                                    have q1070 := Oom.fuse_pos _ _ _ _ _ _ q1068 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1069
                                                                    have q1073 := fun (q1071 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q267 q429))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _
                                                                      (Scale.h_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q293 q267 _ q429 rfl) q1071)
                                                                    have q1074 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.p ^ shield 10000)) _ (shield_eq 10000) (@Eq.refl Bool true)
                                                                    have q1075 := Oom.fuse_right _ _ _ _ _ _ q290 q6 (Int.negSucc 9999) (Int.ofNat 1) rfl
                                                                    have q1076 := Oom.fuse_left _ _ _ _ _ _ q1075 q70 (Int.negSucc 9999) (Int.negSucc 0) rfl
                                                                    have q1077 := Oom.fuse_cancel _ _ _ _ _ _ q1076 q293 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q1078 := Oom.fuse_both _ _ _ _ _ _ q1077 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q1081 := fun (q1079 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q70 (Oom.dot (Int.negSucc 0) q76 Oom.dotZ)))) => Oom.Laws.L_leRow _ _
                                                                      (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.p_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q76 q70 _ _ rfl) q1079)
                                                                    have q1082 := Oom.fuse_right _ _ _ _ _ _ q3 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q1083 := Oom.fuse_left _ _ _ _ _ _ q1082 q76 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q1084 := Oom.fuse_cancel _ _ _ _ _ _ q1083 q70 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q1085 := Oom.fuse_both _ _ _ _ _ _ q1084 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q1086 := Oom.fuse_cancel _ _ _ _ _ _ q21 q6 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                    have q1087 := Oom.fuse_cancel _ _ _ _ _ _ q1086 q76 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q1088 := Oom.fuse_both _ _ _ _ _ _ q1087 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                    have q1089 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q76 (Oom.dot (Int.negSucc 0) q6 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _
                                                                      (@Eq.refl ℕ (2 ^ c.dp)))
                                                                    have q1090 := Oom.fuse_pos _ _ _ _ _ _ q1088 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1089
                                                                    have q1091 := Oom.fuse_neg _ _ _ _ _ _ q1085 rfl rfl rfl false false q1090
                                                                    have q1092 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1081 q1091)
                                                                    have q1093 := Oom.fuse_cancel _ _ _ _ _ _ q1086 q70 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q1094 := Oom.fuse_both _ _ _ _ _ _ q1093 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                    have q1095 := Oom.fuse_pos _ _ _ _ _ _ q1094 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1092
                                                                    have q1096 := Oom.fuse_neg _ _ _ _ _ _ q1078 rfl rfl rfl false false q1095
                                                                    have q1097 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q293 (Oom.dot (Int.negSucc 9999) q70 Oom.dotZ)))) _ q1074 q1096
                                                                    have q1098 := Oom.fuse_cancel _ _ _ _ _ _ q1046 q293 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q1099 := Oom.fuse_both _ _ _ _ _ _ q1098 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                    have q1100 := Oom.fuse_pos _ _ _ _ _ _ q1099 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1097)
                                                                    have q1101 := Oom.fuse_left _ _ _ _ _ _ q1056 q293 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q1102 := Oom.fuse_cancel _ _ _ _ _ _ q1101 q267 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q1103 := Oom.fuse_both _ _ _ _ _ _ q1102 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q1104 := Oom.fuse_neg _ _ _ _ _ _ q1103 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1100
                                                                    have q1105 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1073 q1104)
                                                                    have q1106 := Oom.fuse_pos _ _ _ _ _ _ q1065 rfl rfl rfl true _ q1070 q1105
                                                                    have q1107 := Oom.fuse_neg _ _ _ _ _ _ q1061 rfl rfl rfl false false q1106
                                                                    have q1108 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                                                                    have q1109 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                    have q1110 := Oom.fuse_right _ _ _ _ _ _ q1108 q4 (Int.negSucc 999999999999999999)
                                                                      (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) q1109
                                                                    have q1111 := Oom.fuse_cancel _ _ _ _ _ _ q1110 q6 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q1112 := Oom.fuse_both _ _ _ _ _ _ q1111 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                    have q1113 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                                                                    have q1114 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                    have q1115 := Oom.fuse_right _ _ _ _ _ _ q1113 q302 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                      (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q1114
                                                                    have q1116 := Oom.fuse_cancel _ _ _ _ _ _ q1115 q4 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ
                                                                      (Int.ofNat 0))
                                                                    have q1117 := Oom.fuse_both _ _ _ _ _ _ q1116 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                    have q1118 := Oom.fuse_nil (Int.ofNat 1)
                                                                      (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                      (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                                    have q1119 := Oom.fuse_cancel _ _ _ _ _ _ q1118 q302
                                                                      (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                      (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q1120 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                    have q1121 := Oom.fuse_both _ _ _ _ _ _ q1119 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1120
                                                                    have q1122 := Oom.fuse_pos _ _ _ _ _ _ q1121 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q318
                                                                    have q1123 := Oom.fuse_pos _ _ _ _ _ _ q1117 rfl rfl rfl false _ q1122 q408
                                                                    have q1124 := Oom.fuse_pos _ _ _ _ _ _ q1112 rfl rfl rfl false _ q1123 q424
                                                                    have q1125 := Oom.fuse_right _ _ _ _ _ _ q450 q6 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                                                                    have q1126 := Oom.fuse_cancel _ _ _ _ _ _ q1125 q8 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q1127 := Oom.fuse_both _ _ _ _ _ _ q1126 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                    have q1128 := Oom.fuse_pos _ _ _ _ _ _ q1127 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1124 q485
                                                                    have q1129 := Oom.fuse_right _ _ _ _ _ _ q445 q8 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
                                                                    have q1130 := Oom.fuse_cancel _ _ _ _ _ _ q1129 q10 (Int.negSucc 999999999999999999) (Int.ofNat 1) rfl
                                                                    have q1131 := Oom.fuse_both _ _ _ _ _ _ q1130 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                    have q1132 := Oom.fuse_pos _ _ _ _ _ _ q1131 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1128 q501
                                                                    have q1133 := Oom.fuse_right _ _ _ _ _ _ q21 q10 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                                                                    have q1134 := Oom.fuse_cancel _ _ _ _ _ _ q1133 q12 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q1135 := Oom.fuse_both _ _ _ _ _ _ q1134 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                    have q1136 := Oom.fuse_pos _ _ _ _ _ _ q1135 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1132 q517
                                                                    have q1137 := Oom.fuse_right _ _ _ _ _ _ q21 q12 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q1138 := Oom.fuse_cancel _ _ _ _ _ _ q1137 q268 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q1139 := Oom.fuse_both _ _ _ _ _ _ q1138 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                    have q1140 := Oom.fuse_pos _ _ _ _ _ _ q1139 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1136 q1069
                                                                    let q1141 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q248 (Oom.dot (Int.negSucc 0) q12 (Oom.dot (Int.negSucc 9999) q6 Oom.dotZ)))
                                                                    have q1142 := Oom.FM.Forward.constImp (Oom.Miss false q1141) _ q1140
                                                                    have q1143 := Oom.fuse_right _ _ _ _ _ _ q21 q6 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                                                    have q1144 := Oom.fuse_cancel _ _ _ _ _ _ q1143 q267 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q1145 := Oom.fuse_both _ _ _ _ _ _ q1144 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                    have q1146 := Oom.fuse_pos _ _ _ _ _ _ q322 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q318
                                                                    have q1147 := Oom.fuse_pos _ _ _ _ _ _ q305 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1146 q408
                                                                    have q1148 := Oom.fuse_pos _ _ _ _ _ _ q300 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1147 q424
                                                                    have q1149 := Oom.fuse_pos _ _ _ _ _ _ q1145 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1148 q1105
                                                                    have q1150 := Oom.FM.Forward.constImp (Oom.Miss false q1141) _ q1149
                                                                    have q1151 := Oom.FM.Forward.lift3 _ _ _ _ q1055 q1107 q1142 q1150
                                                                    have q1152 := Oom.fuse_pos _ _ _ _ _ _ q1049 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1151)
                                                                    have q1153 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.s ^ 4)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
                                                                    have q1154 := Oom.fuse_right _ _ _ _ _ _ q525 q4 (Int.ofNat 4) (Int.negSucc 0) rfl
                                                                    have q1155 := Oom.fuse_left _ _ _ _ _ _ q1154 q527 (Int.ofNat 4) (Int.ofNat 1) rfl
                                                                    have q1156 := Oom.fuse_cancel _ _ _ _ _ _ q1155 q247 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q1157 := Oom.fuse_both _ _ _ _ _ _ q1156 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q1158 := Oom.fuse_neg _ _ _ _ _ _ q1157 rfl rfl rfl false false q661
                                                                    have q1159 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 1)
                                                                    have q1160 := Oom.fuse_right _ _ _ _ _ _ q1159 q302 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                      (Int.negSucc 3999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                                                                    have q1161 := Oom.fuse_cancel _ _ _ _ _ _ q1160 q4 (Int.negSucc 3) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q1162 := Oom.fuse_both _ _ _ _ _ _ q1161 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                    have q1163 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                      (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                                    have q1164 := Oom.fuse_cancel _ _ _ _ _ _ q1163 q302 (Int.negSucc 3999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ
                                                                      (Int.ofNat 0))
                                                                    have q1165 := @Eq.refl ℤ (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                    have q1166 := Oom.fuse_both _ _ _ _ _ _ q1164 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1165
                                                                    have q1167 := Oom.fuse_pos _ _ _ _ _ _ q1166 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q318
                                                                    have q1168 := Oom.fuse_pos _ _ _ _ _ _ q1162 rfl rfl rfl true _ q1167 q408
                                                                    have q1169 := Oom.fuse_cancel _ _ _ _ _ _ q913 q247 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q1170 := Oom.fuse_both _ _ _ _ _ _ q1169 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                    have q1171 := Oom.fuse_neg _ _ _ _ _ _ q1170 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1168
                                                                    have q1172 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q247 (Oom.dot (Int.ofNat 4) q527 Oom.dotZ))))
                                                                      (Oom.Miss false q1034) _ q1153 q1158 q1171
                                                                    have q1173 := Oom.fuse_pos _ _ _ _ _ _ q1045 rfl rfl rfl true _ q1152 (Oom.FM.Forward.toHolds _ _ q1172)
                                                                    have q1174 := Oom.fuse_neg _ _ _ _ _ _ q1040 rfl rfl rfl false false q1173
                                                                    have q1175 := Oom.fuse_right _ _ _ _ _ _ q21 q4 (Int.negSucc 3) (Int.negSucc 3) rfl
                                                                    have q1176 := Oom.fuse_cancel _ _ _ _ _ _ q1175 q247 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q1177 := Oom.fuse_both _ _ _ _ _ _ q1176 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                    have q1178 := Oom.fuse_pos _ _ _ _ _ _ q1166 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q318
                                                                    have q1179 := Oom.fuse_pos _ _ _ _ _ _ q1162 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1178 q408
                                                                    have q1180 := Oom.fuse_pos _ _ _ _ _ _ q1177 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1179 (Oom.FM.Forward.toHolds _ _ q550)
                                                                    let q1181 := Oom.dot (Int.negSucc 9999) q6 (Oom.dot (Int.ofNat 4) q4 Oom.dotZ)
                                                                    have q1182 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q242 (Oom.dot (Int.negSucc 0) q12 q1181)))) _ q1180
                                                                    have q1183 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1036 q1174 q1182)
                                                                    have q1184 := Oom.fuse_cancel _ _ _ _ _ _ q948 q12 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                    have q1185 := Oom.fuse_cancel _ _ _ _ _ _ q1184 q242 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q1186 := Oom.fuse_both _ _ _ _ _ _ q1185 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q1187 := Oom.fuse_pos _ _ _ _ _ _ q1186 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1183
                                                                    have q1188 := Oom.fuse_neg _ _ _ _ _ _ q1031 rfl rfl rfl false false q1187
                                                                    have q1189 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1027 q1188)
                                                                    have q1190 := Oom.fuse_pos _ _ _ _ _ _ q1007 rfl rfl rfl true _ q1024 q1189
                                                                    have q1191 := Oom.fuse_neg _ _ _ _ _ _ q1002 rfl rfl rfl false false q1190
                                                                    have q1192 := Oom.fuse_nil (Int.ofNat 1)
                                                                      (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                      (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                                    have q1193 := Oom.fuse_cancel _ _ _ _ _ _ q1192 q302
                                                                      (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ
                                                                      (Int.ofNat 0))
                                                                    have q1194 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                    have q1195 := Oom.fuse_both _ _ _ _ _ _ q1193 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1194
                                                                    have q1196 := Oom.fuse_pos _ _ _ _ _ _ q1195 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q318
                                                                    have q1197 := Oom.fuse_right _ _ _ _ _ _ q1108 q302 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                      (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                                                                    have q1198 := Oom.fuse_cancel _ _ _ _ _ _ q1197 q4 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q1199 := Oom.fuse_both _ _ _ _ _ _ q1198 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                    have q1200 := Oom.fuse_pos _ _ _ _ _ _ q1199 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1196 q408
                                                                    have q1201 := Oom.fuse_right _ _ _ _ _ _ q450 q4 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                                                                    have q1202 := Oom.fuse_cancel _ _ _ _ _ _ q1201 q6 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q1203 := Oom.fuse_both _ _ _ _ _ _ q1202 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                    have q1204 := Oom.fuse_pos _ _ _ _ _ _ q1203 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1200 q424
                                                                    have q1205 := Oom.fuse_right _ _ _ _ _ _ q445 q6 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
                                                                    have q1206 := Oom.fuse_cancel _ _ _ _ _ _ q1205 q8 (Int.negSucc 999999999999999999) (Int.ofNat 1) rfl
                                                                    have q1207 := Oom.fuse_both _ _ _ _ _ _ q1206 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                    have q1208 := Oom.fuse_pos _ _ _ _ _ _ q1207 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1204 q485
                                                                    have q1209 := Oom.fuse_right _ _ _ _ _ _ q21 q8 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                                                                    have q1210 := Oom.fuse_cancel _ _ _ _ _ _ q1209 q10 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q1211 := Oom.fuse_both _ _ _ _ _ _ q1210 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                    have q1212 := Oom.fuse_pos _ _ _ _ _ _ q1211 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1208 q501
                                                                    have q1213 := Oom.fuse_right _ _ _ _ _ _ q21 q10 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q1214 := Oom.fuse_cancel _ _ _ _ _ _ q1213 q207 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q1215 := Oom.fuse_both _ _ _ _ _ _ q1214 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                    have q1216 := Oom.fuse_pos _ _ _ _ _ _ q1215 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1212 q1021
                                                                    let q1217 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q201 (Oom.dot (Int.negSucc 0) q12 (Oom.dot (Int.negSucc 0) q10 q1181)))
                                                                    have q1218 := Oom.FM.Forward.constImp (Oom.Miss false q1217) _ q1216
                                                                    have q1219 := Oom.fuse_right _ _ _ _ _ _ q21 q4 (Int.ofNat 4) (Int.ofNat 4) rfl
                                                                    have q1220 := Oom.fuse_right _ _ _ _ _ _ q1219 q6 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                                                    have q1221 := Oom.fuse_right _ _ _ _ _ _ q1220 q12 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q1222 := Oom.fuse_cancel _ _ _ _ _ _ q1221 q206 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q1223 := Oom.fuse_both _ _ _ _ _ _ q1222 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                    have q1224 := Oom.fuse_pos _ _ _ _ _ _ q575 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q318
                                                                    have q1225 := Oom.fuse_pos _ _ _ _ _ _ q571 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1224 q408
                                                                    have q1226 := Oom.fuse_pos _ _ _ _ _ _ q580 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1225 q424
                                                                    have q1227 := Oom.fuse_pos _ _ _ _ _ _ q566 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1226 q485
                                                                    have q1228 := Oom.fuse_pos _ _ _ _ _ _ q562 rfl rfl rfl false _ q1227 q501
                                                                    have q1229 := Oom.fuse_pos _ _ _ _ _ _ q557 rfl rfl rfl false _ q1228 q517
                                                                    have q1230 := Oom.fuse_pos _ _ _ _ _ _ q1223 rfl rfl rfl false _ q1229 q1189
                                                                    have q1231 := Oom.FM.Forward.constImp (Oom.Miss false q1217) _ q1230
                                                                    have q1232 := Oom.FM.Forward.lift3 _ _ _ _ q997 q1191 q1218 q1231
                                                                    have q1233 := Oom.fuse_cancel _ _ _ _ _ _ q982 q201 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q1234 := Oom.fuse_both _ _ _ _ _ _ q1233 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q1235 := Oom.fuse_pos _ _ _ _ _ _ q1234 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1232)
                                                                    have q1236 := Oom.fuse_neg _ _ _ _ _ _ q992 rfl rfl rfl false false q1235
                                                                    have q1237 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q987 q1236)
                                                                    have q1238 := Oom.fuse_pos _ _ _ _ _ _ q984 rfl rfl rfl true _ Oom.miss_zero q1237
                                                                    have q1239 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.H_eq c))
                                                                    have q1240 := Oom.fuse_right _ _ _ _ _ _ q3 q8 (Int.ofNat 10) (Int.negSucc 9) rfl
                                                                    have q1241 := Oom.fuse_left _ _ _ _ _ _ q1240 q123 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q1242 := Oom.fuse_cancel _ _ _ _ _ _ q1241 q110 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q1243 := Oom.fuse_both _ _ _ _ _ _ q1242 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q1244 := Oom.Laws.V_le _ _ (Oom.eq_le _ _ (Scale.dH_eq c))
                                                                    have q1245 := Oom.fuse_cancel _ _ _ _ _ _ q21 q8 (Int.negSucc 9) (Int.ofNat 10) rfl
                                                                    have q1246 := Oom.fuse_cancel _ _ _ _ _ _ q1245 q132 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                    have q1247 := Oom.fuse_both _ _ _ _ _ _ q1246 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                    have q1248 := Oom.Laws.V_mul_l_up _ _ _ (@Eq.refl ℕ (10 * c.dJ)) _ (@Eq.refl ℕ 10)
                                                                    have q1249 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q132 (Oom.dot (Int.ofNat 10) q8 Oom.dotZ))) q1248
                                                                    have q1250 := Oom.fuse_pos _ _ _ _ _ _ q1247 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1249
                                                                    have q1251 := Oom.fuse_left _ _ _ _ _ _ q1240 q132 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q1252 := Oom.fuse_cancel _ _ _ _ _ _ q1251 q131 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q1253 := Oom.fuse_both _ _ _ _ _ _ q1252 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q1254 := Oom.fuse_neg _ _ _ _ _ _ q1253 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1250
                                                                    have q1255 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q131 (Oom.dot (Int.ofNat 1) q132 Oom.dotZ)))) _ q1244 q1254
                                                                    have q1256 := Oom.fuse_cancel _ _ _ _ _ _ q1245 q131 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                    have q1257 := Oom.fuse_both _ _ _ _ _ _ q1256 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                    have q1258 := Oom.fuse_pos _ _ _ _ _ _ q1257 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1255)
                                                                    have q1259 := Oom.fuse_left _ _ _ _ _ _ q1240 q131 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q1260 := Oom.fuse_cancel _ _ _ _ _ _ q1259 q123 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q1261 := Oom.fuse_both _ _ _ _ _ _ q1260 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q1262 := Oom.fuse_neg _ _ _ _ _ _ q1261 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1258
                                                                    have q1263 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q123 (Oom.dot (Int.ofNat 1) q131 Oom.dotZ)))) _
                                                                      (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dH))) q1262
                                                                    have q1264 := Oom.fuse_cancel _ _ _ _ _ _ q1245 q123 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                    have q1265 := Oom.fuse_both _ _ _ _ _ _ q1264 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                    have q1266 := Oom.fuse_pos _ _ _ _ _ _ q1265 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1263)
                                                                    have q1267 := Oom.fuse_neg _ _ _ _ _ _ q1243 rfl rfl rfl false false q1266
                                                                    have q1268 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q110 (Oom.dot (Int.ofNat 1) q123 Oom.dotZ)))) _ q1239 q1267
                                                                    have q1269 := Oom.fuse_pos _ _ _ _ _ _ q980 rfl rfl rfl true _ q1238 (Oom.FM.Forward.toHolds _ _ q1268)
                                                                    have q1270 := Oom.fuse_neg _ _ _ _ _ _ q973 rfl rfl rfl false false q1269
                                                                    have q1271 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10) (Int.ofNat 1)
                                                                    have q1272 := Oom.fuse_right _ _ _ _ _ _ q1271 q6 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999) rfl
                                                                    have q1273 := Oom.fuse_cancel _ _ _ _ _ _ q1272 q8 (Int.negSucc 9) (Int.ofNat 1) rfl
                                                                    have q1274 := Oom.fuse_both _ _ _ _ _ _ q1273 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                    have q1275 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000) (Int.ofNat 1)
                                                                    have q1276 := Oom.fuse_right _ _ _ _ _ _ q1275 q4 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999999999999999999) rfl
                                                                    have q1277 := Oom.fuse_cancel _ _ _ _ _ _ q1276 q6 (Int.negSucc 9999999999999999999) (Int.ofNat 1) rfl
                                                                    have q1278 := Oom.fuse_both _ _ _ _ _ _ q1277 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                    have q1279 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000000000000000000) (Int.ofNat 1)
                                                                    have q1280 := Oom.fuse_right _ _ _ _ _ _ q1279 q302 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                      (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                                                                    have q1281 := Oom.fuse_cancel _ _ _ _ _ _ q1280 q4 (Int.negSucc 9999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q1282 := Oom.fuse_both _ _ _ _ _ _ q1281 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                    have q1283 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                      (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                                    have q1284 := Oom.fuse_cancel _ _ _ _ _ _ q1283 q302
                                                                      (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q1285 := @Eq.refl ℤ (Int.negSucc 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                    have q1286 := Oom.fuse_both _ _ _ _ _ _ q1284 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1285
                                                                    have q1287 := Oom.fuse_pos _ _ _ _ _ _ q1286 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q318
                                                                    have q1288 := Oom.fuse_pos _ _ _ _ _ _ q1282 rfl rfl rfl false _ q1287 q408
                                                                    have q1289 := Oom.fuse_pos _ _ _ _ _ _ q1278 rfl rfl rfl false _ q1288 q424
                                                                    have q1290 := Oom.fuse_pos _ _ _ _ _ _ q1274 rfl rfl rfl false _ q1289 q485
                                                                    have q1291 := Oom.fuse_right _ _ _ _ _ _ q21 q8 (Int.negSucc 9) (Int.negSucc 9) rfl
                                                                    have q1292 := Oom.fuse_cancel _ _ _ _ _ _ q1291 q110 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q1293 := Oom.fuse_both _ _ _ _ _ _ q1292 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                    have q1294 := Oom.fuse_pos _ _ _ _ _ _ q1293 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1290 q158
                                                                    have q1295 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q930 (Oom.dot (Int.negSucc 0) q12 (Oom.dot (Int.negSucc 0) q10
                                                                      (Oom.dot (Int.ofNat 10) q8 q1181)))))) _ q1294
                                                                    have q1296 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q965 q1270 q1295)
                                                                    have q1297 := Oom.fuse_pos _ _ _ _ _ _ q953 rfl rfl rfl true _ Oom.miss_zero q1296
                                                                    have q1298 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.p ^ 4)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
                                                                    have q1299 := Oom.fuse_right _ _ _ _ _ _ q525 q6 (Int.negSucc 3) (Int.ofNat 1) rfl
                                                                    have q1300 := Oom.fuse_left _ _ _ _ _ _ q1299 q70 (Int.negSucc 3) (Int.negSucc 0) rfl
                                                                    have q1301 := Oom.fuse_cancel _ _ _ _ _ _ q1300 q929 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q1302 := Oom.fuse_both _ _ _ _ _ _ q1301 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q1303 := Oom.fuse_neg _ _ _ _ _ _ q1302 rfl rfl rfl false false q1095
                                                                    have q1304 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q929 (Oom.dot (Int.negSucc 3) q70 Oom.dotZ)))) _ q1298 q1303
                                                                    have q1305 := Oom.fuse_pos _ _ _ _ _ _ q947 rfl rfl rfl true _ q1297 (Oom.FM.Forward.toHolds _ _ q1304)
                                                                    have q1306 := Oom.fuse_neg _ _ _ _ _ _ q939 rfl rfl rfl false false q1305
                                                                    have q1307 := Oom.fuse_right _ _ _ _ _ _ q1220 q8 (Int.ofNat 10) (Int.ofNat 10) rfl
                                                                    have q1308 := Oom.fuse_right _ _ _ _ _ _ q1307 q10 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q1309 := Oom.fuse_right _ _ _ _ _ _ q1308 q12 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                    have q1310 := Oom.fuse_cancel _ _ _ _ _ _ q1309 q930 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q1311 := Oom.fuse_both _ _ _ _ _ _ q1310 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                    have q1312 := Oom.fuse_left _ _ _ _ _ _ q554 q8 (Int.ofNat 10) (Int.ofNat 10) rfl
                                                                    have q1313 := Oom.fuse_both _ _ _ _ _ _ q1312 q10 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000) rfl
                                                                    have q1314 := Oom.fuse_cancel _ _ _ _ _ _ q1313 q12 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q1315 := Oom.fuse_both _ _ _ _ _ _ q1314 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                    have q1316 := Oom.fuse_left _ _ _ _ _ _ q724 q4 (Int.ofNat 4) (Int.ofNat 4) rfl
                                                                    have q1317 := Oom.fuse_both _ _ _ _ _ _ q1316 q6 (Int.negSucc 9999) (Int.negSucc 999999999999999999)
                                                                      (Int.negSucc 1000000000000000000999999999999999990000000000000009999) rfl
                                                                    have q1318 := Oom.fuse_cancel _ _ _ _ _ _ q1317 q8 (Int.negSucc 1000000000000000000999999999999999989) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q1319 := Oom.fuse_both _ _ _ _ _ _ q1318 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                    have q1320 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990000000000000009999999999999999999996) (Int.ofNat 1)
                                                                    have q1321 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999990000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                    have q1322 := Oom.fuse_right _ _ _ _ _ _ q1320 q302 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                      (Int.negSucc 1000000000000000000999999999999999990000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999) q1321
                                                                    have q1323 := Oom.fuse_cancel _ _ _ _ _ _ q1322 q4 (Int.negSucc 1000000000000000000999999999999999990000000000000009999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ
                                                                      (Int.ofNat 0))
                                                                    have q1324 := Oom.fuse_both _ _ _ _ _ _ q1323 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                    have q1325 := Oom.fuse_nil (Int.ofNat 1)
                                                                      (Int.ofNat 1000000000000000000999999999999999990000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                      (Int.ofNat 1000000000000000000999999999999999990000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                                    have q1326 := Oom.fuse_cancel _ _ _ _ _ _ q1325 q302
                                                                      (Int.negSucc 1000000000000000000999999999999999990000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                      (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q1327 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999990000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                    have q1328 := Oom.fuse_both _ _ _ _ _ _ q1326 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1327
                                                                    have q1329 := Oom.fuse_pos _ _ _ _ _ _ q1328 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q318
                                                                    have q1330 := Oom.fuse_pos _ _ _ _ _ _ q1324 rfl rfl rfl false _ q1329 q408
                                                                    have q1331 := Oom.fuse_both _ _ _ _ _ _ q729 q4 (Int.ofNat 4) (Int.negSucc 999999999999999999)
                                                                      (Int.negSucc 1000000000000000000999999999999999990000000000000009999999999999999999995) rfl
                                                                    have q1332 := Oom.fuse_cancel _ _ _ _ _ _ q1331 q6 (Int.negSucc 1000000000000000000999999999999999990000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q1333 := Oom.fuse_both _ _ _ _ _ _ q1332 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                    have q1334 := Oom.fuse_pos _ _ _ _ _ _ q1333 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1330 q424
                                                                    have q1335 := Oom.fuse_pos _ _ _ _ _ _ q1319 rfl rfl rfl false _ q1334 q485
                                                                    have q1336 := Oom.fuse_both _ _ _ _ _ _ q599 q8 (Int.ofNat 10) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999989) rfl
                                                                    have q1337 := Oom.fuse_cancel _ _ _ _ _ _ q1336 q10 (Int.negSucc 1000000000000000000) (Int.ofNat 1) rfl
                                                                    have q1338 := Oom.fuse_both _ _ _ _ _ _ q1337 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                    have q1339 := Oom.fuse_pos _ _ _ _ _ _ q1338 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1335 q501
                                                                    have q1340 := Oom.fuse_pos _ _ _ _ _ _ q1315 rfl rfl rfl false _ q1339 q517
                                                                    have q1341 := Oom.fuse_pos _ _ _ _ _ _ q1311 rfl rfl rfl false _ q1340 q1296
                                                                    let q1342 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q910 (Oom.dot (Int.negSucc 0) q12 (Oom.dot (Int.negSucc 0) q10 (Oom.dot (Int.ofNat 10) q8 (Oom.dot
                                                                      (Int.negSucc 10003) q6 (Oom.dot (Int.ofNat 4) q4 Oom.dotZ))))))
                                                                    have q1343 := Oom.FM.Forward.constImp (Oom.Miss false q1342) _ q1341
                                                                    have q1344 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4000000000000000000) (Int.ofNat 1)
                                                                    have q1345 := Oom.fuse_right _ _ _ _ _ _ q1344 q302 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                      (Int.negSucc 3999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                                                                    have q1346 := Oom.fuse_cancel _ _ _ _ _ _ q1345 q4 (Int.negSucc 3999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q1347 := Oom.fuse_both _ _ _ _ _ _ q1346 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                    have q1348 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                      (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                                    have q1349 := Oom.fuse_cancel _ _ _ _ _ _ q1348 q302 (Int.negSucc 3999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1)
                                                                      (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q1350 := @Eq.refl ℤ (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                    have q1351 := Oom.fuse_both _ _ _ _ _ _ q1349 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1350
                                                                    have q1352 := Oom.fuse_pos _ _ _ _ _ _ q1351 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q318
                                                                    have q1353 := Oom.fuse_pos _ _ _ _ _ _ q1347 rfl rfl rfl false _ q1352 q408
                                                                    have q1354 := Oom.fuse_right _ _ _ _ _ _ q1159 q4 (Int.negSucc 999999999999999999) (Int.negSucc 3999999999999999999) rfl
                                                                    have q1355 := Oom.fuse_cancel _ _ _ _ _ _ q1354 q6 (Int.negSucc 3) (Int.ofNat 1) rfl
                                                                    have q1356 := Oom.fuse_both _ _ _ _ _ _ q1355 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                    have q1357 := Oom.fuse_pos _ _ _ _ _ _ q1356 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1353 q424
                                                                    have q1358 := Oom.fuse_right _ _ _ _ _ _ q21 q6 (Int.negSucc 3) (Int.negSucc 3) rfl
                                                                    have q1359 := Oom.fuse_cancel _ _ _ _ _ _ q1358 q929 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q1360 := Oom.fuse_both _ _ _ _ _ _ q1359 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                    have q1361 := Oom.fuse_pos _ _ _ _ _ _ q1360 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1357 (Oom.FM.Forward.toHolds _ _ q1304)
                                                                    have q1362 := Oom.FM.Forward.constImp (Oom.Miss false q1342) _ q1361
                                                                    have q1363 := Oom.FM.Forward.lift3 _ _ _ _ q935 q1306 q1343 q1362
                                                                    have q1364 := Oom.fuse_pos _ _ _ _ _ _ q927 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1363)
                                                                    have q1365 := Oom.fuse_neg _ _ _ _ _ _ q920 rfl rfl rfl true true q1364
                                                                    have q1369 := fun (q1 : Nat.lt q2 (Nat.card (f.B × t.g.R.ty))) => have q912 := (fun (q909 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q18
                                                                      (Oom.dot (Int.negSucc 0) q910 Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q910 q18 _ _ rfl) q909) :);
                                                                      have q1366 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q912 q1365) :); have q1367 := (Oom.fuse_pos _ _ _ _ _ _ q874 rfl rfl rfl false _ q908 q1366 :);
                                                                      (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q18 (Oom.dot (Int.ofNat 1) q16 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _
                                                                         (@Oom.eq_le _ _ (@Nat.card_prod _ _))) q866 q1367 :)
                                                                    exact Nat.le_of_not_gt q1369))
  obtain ⟨save⟩ := file_encode (c := c) (A := t.Cache) (short_of_width _ _ (by (set_option backward.isDefEq.respectTransparency false in
                                                                                let q2 := Format.codeBits f
                                                                                let q3 := t.g.market.A
                                                                                let q4 := width (((Layout t.g t.k f.D.ty × (Bool → Routes t.g t.k f.D.ty t.D.ty)) × (Vec t.k → Fin q2 → Bool)) × Stamp.Key q3.ty (cap c) (cap c))
                                                                                have q5 := @Layout.bus_pin t.g t.k _ (@Finite.of_fintype f.D.ty f.D.fin)
                                                                                have q7 := @Routes.bus_pin t.g t.k _ _ (@Finite.of_fintype f.D.ty f.D.fin) _ (Circuit.instFinitePinTy t.D)
                                                                                have q8 := @instFinitePinForall _ _ _ Bool.instFinite (fun (q6 : Bool) => q7)
                                                                                have q10 := @Nat.instNeZeroSucc 1
                                                                                have q11 := fun (q9 : Fin t.k) => @Finite.of_fintype (ZMod 2) (ZMod.fintype 2)
                                                                                have q12 := @Pi.finite _ _ (@Finite.of_fintype (Fin t.k) (Fin.fintype t.k)) q11
                                                                                have q15 := @instFinitePinForall _ _ _ (@Finite.of_fintype (Fin q2) (Fin.fintype q2)) (fun (q14 : Fin q2) => instFinitePinBool)
                                                                                have q16 := @instFinitePinForall _ _ _ q12 (fun (q13 : Vec t.k) => q15)
                                                                                have q17 := @instFinitePinProd _ _ _ _ (@instFinitePinProd _ _ _ _ q5 q8) q16
                                                                                have q18 := @Stamp.Key.bus_pin _ (@Finite.of_fintype q3.ty q3.fin) (cap c) (cap c)
                                                                                have q19 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@width_prod _ _ _ _ q17 q18))
                                                                                have q20 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                                                let q21 := Oom.V c.M
                                                                                have q22 := Oom.fuse_right _ _ _ _ _ _ q20 q21 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                let q23 := Oom.V c.dp
                                                                                have q24 := Oom.fuse_right _ _ _ _ _ _ q22 q23 (Int.ofNat 21) (Int.negSucc 20) rfl
                                                                                let q25 := width ((Layout t.g t.k f.D.ty × (Bool → Routes t.g t.k f.D.ty t.D.ty)) × (Vec t.k → Fin q2 → Bool))
                                                                                let q26 := width (Stamp.Key q3.ty (cap c) (cap c))
                                                                                let q27 := Oom.L (q25 + q26)
                                                                                have q28 := Oom.fuse_left _ _ _ _ _ _ q24 q27 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                let q29 := Oom.L q4
                                                                                have q30 := Oom.fuse_cancel _ _ _ _ _ _ q28 q29 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q31 := Oom.fuse_both _ _ _ _ _ _ q30 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) rfl
                                                                                have q32 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                                                have q33 := Oom.fuse_cancel _ _ _ _ _ _ q32 q21 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                have q34 := Oom.fuse_cancel _ _ _ _ _ _ q33 q23 (Int.negSucc 20) (Int.ofNat 21) rfl
                                                                                have q35 := Oom.fuse_cancel _ _ _ _ _ _ q34 q27 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q36 := Oom.fuse_both _ _ _ _ _ _ q35 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                                                                                let q37 := width (Layout t.g t.k f.D.ty × (Bool → Routes t.g t.k f.D.ty t.D.ty))
                                                                                let q38 := width (Vec t.k → Fin q2 → Bool)
                                                                                have q39 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q37 + q38)))
                                                                                have q40 := Oom.fuse_both _ _ _ _ _ _ q32 q21 (Int.negSucc 0) (Int.ofNat 3) (Int.ofNat 2) rfl
                                                                                have q41 := Oom.fuse_left _ _ _ _ _ _ q40 q23 (Int.negSucc 20) (Int.negSucc 20) rfl
                                                                                let q42 := Oom.L q37
                                                                                have q43 := Oom.fuse_cancel _ _ _ _ _ _ q41 q42 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q44 := Oom.fuse_both _ _ _ _ _ _ q43 Oom.dotU (Int.ofNat 0) (Int.ofNat 6) (Int.ofNat 6) (@Eq.refl ℤ (Int.ofNat 6))
                                                                                have q45 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 21) (Int.ofNat 2)
                                                                                have q46 := Oom.fuse_left _ _ _ _ _ _ q45 q21 (Int.ofNat 2) (Int.ofNat 1) rfl
                                                                                have q47 := Oom.fuse_right _ _ _ _ _ _ q46 (Oom.V c.dS) (Int.negSucc 999999999999999999999999999999999999)
                                                                                  (Int.negSucc 10499999999999999999999999999999999999) rfl
                                                                                have q48 := Oom.fuse_cancel _ _ _ _ _ _ q47 q23 (Int.negSucc 20) (Int.ofNat 1) rfl
                                                                                have q49 := Oom.fuse_both _ _ _ _ _ _ q48 Oom.dotU (Int.ofNat 6) (Int.ofNat 0) (Int.ofNat 3) rfl
                                                                                have q50 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10500000000000000000000000000000000000) (Int.ofNat 1)
                                                                                have q51 := Oom.fuse_both _ _ _ _ _ _ q50 q21 (Int.ofNat 1) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                                                  (Int.negSucc 10499999999999999999999999999999999999999999999999999999999999999999999999999999999999999998) rfl
                                                                                have q52 := Oom.fuse_cancel _ _ _ _ _ _ q51 (Oom.V c.dS) (Int.negSucc 10499999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q53 := Oom.fuse_both _ _ _ _ _ _ q52 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
                                                                                have q56 := fun (q54 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q21 (Oom.dot (Int.negSucc 0) (Oom.V
                                                                                  (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.M_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q21 _ _ rfl) q54)
                                                                                have q57 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                                                                                have q58 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ))
                                                                                  (And.right q57)
                                                                                have q59 := Oom.fuse_cancel _ _ _ _ _ _ q32 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                have q60 := Oom.fuse_both _ _ _ _ _ _ q59 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                                                                have q61 := Oom.fuse_pos _ _ _ _ _ _ q60 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q58
                                                                                have q62 := Oom.fuse_left _ _ _ _ _ _ q20 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q63 := Oom.fuse_cancel _ _ _ _ _ _ q62 q21 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q64 := Oom.fuse_both _ _ _ _ _ _ q63 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ
                                                                                  (Int.ofNat 1000000000000000000))
                                                                                have q65 := Oom.fuse_neg _ _ _ _ _ _ q64 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q61
                                                                                have q66 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q56 q65)
                                                                                have q67 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                                  (Int.ofNat 10499999999999999999999999999999999999999999999999999999999999999999999999999999999999999998999999999999999997)
                                                                                have q68 := Oom.fuse_cancel _ _ _ _ _ _ q67 q21 (Int.negSucc 10499999999999999999999999999999999999999999999999999999999999999999999999999999999999999998)
                                                                                  (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q69 := @Eq.refl ℤ (Int.negSucc 10499999999999999999999999999999999999999999999999999999999999999999999999999999999999999998999999999999999996)
                                                                                have q70 := Oom.fuse_both _ _ _ _ _ _ q68 Oom.dotU (Int.ofNat 3) (Int.negSucc 999999999999999999) (Int.negSucc 0) q69
                                                                                have q71 := Oom.fuse_pos _ _ _ _ _ _ q70 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q66
                                                                                let q73 := Oom.V (shield 1000000000000000000 * c.R)
                                                                                have q75 := fun (q72 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) q73 Oom.dotZ)))) =>
                                                                                  Oom.Laws.V_le _ _ (Scale.dS_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q73 _ _ _ rfl) q72)
                                                                                have q76 := Oom.fuse_right _ _ _ _ _ _ q20 q21 (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                                                  (Int.ofNat 1000000000000000000000000000000000000000000000000000000) rfl
                                                                                have q77 := Oom.fuse_left _ _ _ _ _ _ q76 q73 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                                have q78 := Oom.fuse_cancel _ _ _ _ _ _ q77 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q79 := Oom.fuse_both _ _ _ _ _ _ q78 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q80 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                                                                                have q81 := Oom.fuse_right _ _ _ _ _ _ q80 q21 (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                                                  (Int.ofNat 1000000000000000000000000000000000000) rfl
                                                                                have q82 := Oom.fuse_left _ _ _ _ _ _ q81 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
                                                                                have q83 := Oom.fuse_cancel _ _ _ _ _ _ q82 q73 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q84 := Oom.fuse_both _ _ _ _ _ _ q83 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                let q86 := Oom.V (shield 1000000000000000000 * c.R0)
                                                                                have q88 := fun (q85 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) q86 Oom.dotZ)))) =>
                                                                                  Oom.Laws.V_le _ _ (Scale.R_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q86 _ _ _ rfl) q85)
                                                                                have q89 := Oom.fuse_right _ _ _ _ _ _ q20 q21 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                                                                                have q90 := Oom.fuse_left _ _ _ _ _ _ q89 q86 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q91 := Oom.fuse_cancel _ _ _ _ _ _ q90 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q92 := Oom.fuse_both _ _ _ _ _ _ q91 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q93 := Oom.fuse_right _ _ _ _ _ _ q80 q21 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                                                have q94 := Oom.fuse_left _ _ _ _ _ _ q93 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                                                have q95 := Oom.fuse_cancel _ _ _ _ _ _ q94 q86 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q96 := Oom.fuse_both _ _ _ _ _ _ q95 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q99 := fun (q97 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) (Oom.V
                                                                                  (shield 1000000000000000000 * c.M)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R0_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q97)
                                                                                have q100 := Oom.fuse_right _ _ _ _ _ _ q20 q21 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                                                have q101 := Oom.fuse_left _ _ _ _ _ _ q100 (Oom.V (shield 1000000000000000000 * c.M)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q102 := Oom.fuse_cancel _ _ _ _ _ _ q101 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q103 := Oom.fuse_both _ _ _ _ _ _ q102 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q104 := Oom.fuse_cancel _ _ _ _ _ _ q32 q21 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                                                                have q105 := Oom.fuse_cancel _ _ _ _ _ _ q104 (Oom.V (shield 1000000000000000000 * c.M)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                have q106 := Oom.fuse_both _ _ _ _ _ _ q105 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q107 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.M)) (Oom.dot
                                                                                  (Int.negSucc 999999999999999999) q21 Oom.dotZ))) (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                                                                have q108 := Oom.fuse_pos _ _ _ _ _ _ q106 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q107
                                                                                have q109 := Oom.fuse_neg _ _ _ _ _ _ q103 rfl rfl rfl false false q108
                                                                                have q110 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q99 q109)
                                                                                have q111 := Oom.fuse_cancel _ _ _ _ _ _ q104 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                have q112 := Oom.fuse_both _ _ _ _ _ _ q111 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q113 := Oom.fuse_pos _ _ _ _ _ _ q112 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q110
                                                                                have q114 := Oom.fuse_neg _ _ _ _ _ _ q96 rfl rfl rfl false false q113
                                                                                have q115 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q86 (Oom.dot (Int.negSucc 999999999999999999)
                                                                                  (Oom.V c.R0) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q114
                                                                                have q116 := Oom.fuse_cancel _ _ _ _ _ _ q32 q21 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
                                                                                have q117 := Oom.fuse_cancel _ _ _ _ _ _ q116 q86 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                have q118 := Oom.fuse_both _ _ _ _ _ _ q117 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q119 := Oom.fuse_pos _ _ _ _ _ _ q118 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q115)
                                                                                have q120 := Oom.fuse_neg _ _ _ _ _ _ q92 rfl rfl rfl false false q119
                                                                                have q121 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q88 q120)
                                                                                have q122 := Oom.fuse_cancel _ _ _ _ _ _ q116 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                have q123 := Oom.fuse_both _ _ _ _ _ _ q122 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q124 := Oom.fuse_pos _ _ _ _ _ _ q123 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q121
                                                                                have q125 := Oom.fuse_neg _ _ _ _ _ _ q84 rfl rfl rfl false false q124
                                                                                have q126 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q73 (Oom.dot (Int.negSucc 999999999999999999)
                                                                                  (Oom.V c.R) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q125
                                                                                have q127 := Oom.fuse_cancel _ _ _ _ _ _ q32 q21 (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                                                  (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                                                                                have q128 := Oom.fuse_cancel _ _ _ _ _ _ q127 q73 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q129 := Oom.fuse_both _ _ _ _ _ _ q128 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q130 := Oom.fuse_pos _ _ _ _ _ _ q129 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q126)
                                                                                have q131 := Oom.fuse_neg _ _ _ _ _ _ q79 rfl rfl rfl false false q130
                                                                                have q132 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q75 q131)
                                                                                have q133 := Oom.fuse_pos _ _ _ _ _ _ q53 rfl rfl rfl true _ q71 q132
                                                                                let q135 := Oom.V (shield 1000000000000000000 * c.S)
                                                                                have q137 := fun (q134 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q23 (Oom.dot (Int.negSucc 0) q135 Oom.dotZ)))) =>
                                                                                  Oom.Laws.V_le _ _ (Scale.dp_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q135 q23 _ _ rfl) q134)
                                                                                have q138 := Oom.fuse_right _ _ _ _ _ _ q20 (Oom.V c.dS) (Int.negSucc 999999999999999999999999999999999999)
                                                                                  (Int.ofNat 1000000000000000000000000000000000000) rfl
                                                                                have q139 := Oom.fuse_left _ _ _ _ _ _ q138 q135 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q140 := Oom.fuse_cancel _ _ _ _ _ _ q139 q23 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q141 := Oom.fuse_both _ _ _ _ _ _ q140 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q142 := Oom.fuse_right _ _ _ _ _ _ q80 (Oom.V c.dS) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                                                have q143 := Oom.fuse_left _ _ _ _ _ _ q142 (Oom.V c.S) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                                                have q144 := Oom.fuse_cancel _ _ _ _ _ _ q143 q135 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q145 := Oom.fuse_both _ _ _ _ _ _ q144 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q148 := fun (q146 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.S) (Oom.dot (Int.negSucc 0) (Oom.V
                                                                                  (shield 1000000000000000000 * c.dS)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.S_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q146)
                                                                                have q149 := Oom.fuse_right _ _ _ _ _ _ q20 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                                                have q150 := Oom.fuse_left _ _ _ _ _ _ q149 (Oom.V (shield 1000000000000000000 * c.dS)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q151 := Oom.fuse_cancel _ _ _ _ _ _ q150 (Oom.V c.S) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q152 := Oom.fuse_both _ _ _ _ _ _ q151 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q153 := Oom.fuse_cancel _ _ _ _ _ _ q32 (Oom.V c.dS) (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                                                                have q154 := Oom.fuse_cancel _ _ _ _ _ _ q153 (Oom.V (shield 1000000000000000000 * c.dS)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                have q155 := Oom.fuse_both _ _ _ _ _ _ q154 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q156 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.dS)) (Oom.dot
                                                                                  (Int.negSucc 999999999999999999) (Oom.V c.dS) Oom.dotZ))) (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                                                                have q157 := Oom.fuse_pos _ _ _ _ _ _ q155 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q156
                                                                                have q158 := Oom.fuse_neg _ _ _ _ _ _ q152 rfl rfl rfl false false q157
                                                                                have q159 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q148 q158)
                                                                                have q160 := Oom.fuse_cancel _ _ _ _ _ _ q153 (Oom.V c.S) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                have q161 := Oom.fuse_both _ _ _ _ _ _ q160 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q162 := Oom.fuse_pos _ _ _ _ _ _ q161 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q159
                                                                                have q163 := Oom.fuse_neg _ _ _ _ _ _ q145 rfl rfl rfl false false q162
                                                                                have q164 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q135 (Oom.dot (Int.negSucc 999999999999999999)
                                                                                  (Oom.V c.S) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q163
                                                                                have q165 := Oom.fuse_cancel _ _ _ _ _ _ q32 (Oom.V c.dS) (Int.ofNat 1000000000000000000000000000000000000)
                                                                                  (Int.negSucc 999999999999999999999999999999999999) rfl
                                                                                have q166 := Oom.fuse_cancel _ _ _ _ _ _ q165 q135 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                have q167 := Oom.fuse_both _ _ _ _ _ _ q166 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q168 := Oom.fuse_pos _ _ _ _ _ _ q167 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q164)
                                                                                have q169 := Oom.fuse_neg _ _ _ _ _ _ q141 rfl rfl rfl false false q168
                                                                                have q170 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q137 q169)
                                                                                have q171 := Oom.fuse_pos _ _ _ _ _ _ q49 rfl rfl rfl true _ q133 q170
                                                                                have q172 := Oom.fuse_right _ _ _ _ _ _ q20 q21 (Int.ofNat 3) (Int.negSucc 2) rfl
                                                                                let q173 := width (Layout t.g t.k f.D.ty)
                                                                                let q174 := width (Bool → Routes t.g t.k f.D.ty t.D.ty)
                                                                                let q175 := Oom.L (q173 + q174)
                                                                                have q176 := Oom.fuse_left _ _ _ _ _ _ q172 q175 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q177 := Oom.fuse_cancel _ _ _ _ _ _ q176 q42 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q178 := Oom.fuse_both _ _ _ _ _ _ q177 Oom.dotU (Int.ofNat 0) (Int.ofNat 6) (Int.negSucc 5) (@Eq.refl ℤ (Int.negSucc 5))
                                                                                have q179 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2)
                                                                                have q180 := Oom.fuse_cancel _ _ _ _ _ _ q179 q21 (Int.negSucc 2) (Int.ofNat 3) rfl
                                                                                let q181 := Oom.L q173
                                                                                have q182 := Oom.fuse_cancel _ _ _ _ _ _ q180 q181 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q183 := Oom.fuse_both _ _ _ _ _ _ q182 Oom.dotU (Int.negSucc 4) (Int.ofNat 3) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 1))
                                                                                have q185 := @instFinitePinForall _ _ _ q12 (fun (q184 : Vec t.k) => instFinitePinBool)
                                                                                have q187 := fun (q186 : Vec t.k) => Circuit.instFinitePinTy t.g.market.S
                                                                                have q189 := @Finite.instProd _ _ (@Finite.of_fintype f.D.ty f.D.fin) Bool.instFinite
                                                                                have q191 := fun (q190 : f.D.ty × Bool) => Circuit.instFinitePinTy t.g.market.S
                                                                                have q192 := fun (q188 : Vec t.k) => @instFinitePinForall _ _ _ q189 q191
                                                                                have q193 := @instFinitePinProd _ _ _ _ (@instFinitePinForall _ _ _ q12 q187) (@instFinitePinForall _ _ _ q12 q192)
                                                                                have q194 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@width_prod _ _ _ _ q185 q193))
                                                                                let q195 := width ((Vec t.k → t.g.market.S.ty) × (Vec t.k → f.D.ty × Bool → t.g.market.S.ty))
                                                                                have q196 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (width (Vec t.k → Bool) + q195))
                                                                                have q197 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000001)
                                                                                have q198 := Oom.fuse_cancel _ _ _ _ _ _ q197 q21 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                have q199 := Oom.fuse_both _ _ _ _ _ _ q198 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                                                have q200 := Oom.fuse_pos _ _ _ _ _ _ q199 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q66
                                                                                have q201 := @width_pi _ _ _ q12 (fun (q184 : Vec t.k) => instFinitePinBool)
                                                                                have q202 := @Eq.refl ℕ (@Finset.sum (Vec t.k) ℕ _ (@Finset.univ (Vec t.k) (Fintype.ofFinite (Vec t.k))) (fun i => width Bool))
                                                                                have q203 := Oom.eq_le (tally fun (i : Vec t.k) => width Bool) _ q202
                                                                                let q205 := Nat.card (Vec t.k)
                                                                                let q206 := Oom.L (q205 * peak fun (i : Vec t.k) => width Bool)
                                                                                let q207 := Oom.dot (Int.ofNat 1) (Oom.L q205) Oom.dotZ
                                                                                have q210 := fun (q204 : Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) q206 (Oom.dot (Int.ofNat (nat_lit 1))
                                                                                  (Oom.L (peak fun (i : Vec t.k) => width Bool)) q207)))) (q208 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q206 Oom.dotZ))) =>
                                                                                  And.left (@Oom.Laws.L_mulRow_up q205 _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q206 _ _ _ (@Oom.Order.step _ _ _ _ _ q207 rfl) rfl) q204) q208
                                                                                have q211 := Oom.fuse_left _ _ _ _ _ _ q22 (Oom.L q205) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q212 := Oom.fuse_left _ _ _ _ _ _ q211 (Oom.L (peak fun (i : Vec t.k) => width Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q213 := Oom.fuse_cancel _ _ _ _ _ _ q212 q206 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q214 := Oom.fuse_both _ _ _ _ _ _ q213 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q215 := Oom.fuse_left _ _ _ _ _ _ q32 q21 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q216 := Oom.fuse_left _ _ _ _ _ _ q215 (Oom.L q205) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q217 := Oom.fuse_cancel _ _ _ _ _ _ q216 (Oom.L (peak fun (i : Vec t.k) => width Bool)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q218 := Oom.fuse_both _ _ _ _ _ _ q217 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q219 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (card_vector t.k))
                                                                                have q220 := Oom.fuse_left _ _ _ _ _ _ q22 (Oom.L (2 ^ c.M) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q221 := Oom.fuse_cancel _ _ _ _ _ _ q220 (Oom.L c.M) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q222 := Oom.fuse_both _ _ _ _ _ _ q221 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q223 := Oom.fuse_cancel _ _ _ _ _ _ q33 (Oom.L (2 ^ c.M) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q224 := Oom.fuse_both _ _ _ _ _ _ q223 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                have q225 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.M :))
                                                                                have q226 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.M)) (Oom.dot (Int.ofNat 1) q21 Oom.dotZ)) :) q225
                                                                                have q227 := Oom.fuse_pos _ _ _ _ _ _ q224 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q226
                                                                                have q228 := Oom.fuse_neg _ _ _ _ _ _ q222 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q227
                                                                                have q229 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.M) (Oom.dot (Int.ofNat 1) (Oom.L
                                                                                  (2 ^ c.M)) Oom.dotZ))) :) _ (Oom.Laws.L_leRow _ _ (Scale.M_upper c)) q228
                                                                                have q230 := Oom.fuse_cancel _ _ _ _ _ _ q33 (Oom.L c.M) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q231 := Oom.fuse_both _ _ _ _ _ _ q230 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                have q232 := Oom.fuse_pos _ _ _ _ _ _ q231 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q229)
                                                                                have q233 := Oom.fuse_left _ _ _ _ _ _ q22 (Oom.L c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q234 := Oom.fuse_cancel _ _ _ _ _ _ q233 (Oom.L t.τ) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q235 := Oom.fuse_both _ _ _ _ _ _ q234 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q236 := Oom.fuse_neg _ _ _ _ _ _ q235 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q232
                                                                                let q237 := Oom.dot (Int.ofNat 1) (Oom.L c.M) Oom.dotZ
                                                                                have q238 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L t.τ) q237))) _ (Oom.Laws.L_leRow _ _
                                                                                  (@small c f t)) q236
                                                                                have q239 := Oom.fuse_cancel _ _ _ _ _ _ q33 (Oom.L t.τ) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q240 := Oom.fuse_both _ _ _ _ _ _ q239 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                have q241 := Oom.fuse_pos _ _ _ _ _ _ q240 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q238)
                                                                                have q242 := Oom.fuse_left _ _ _ _ _ _ q22 (Oom.L t.τ) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q243 := Oom.fuse_cancel _ _ _ _ _ _ q242 (Oom.L (2 ^ t.k) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q244 := Oom.fuse_both _ _ _ _ _ _ q243 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q245 := Oom.fuse_neg _ _ _ _ _ _ q244 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q241
                                                                                let q246 := Oom.dot (Int.ofNat 1) (Oom.L t.τ) Oom.dotZ
                                                                                have q247 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ t.k)) q246)) :) _ (Oom.Laws.L_leRow _ _
                                                                                  (@pack c f t)) q245
                                                                                have q248 := Oom.fuse_cancel _ _ _ _ _ _ q33 (Oom.L (2 ^ t.k) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q249 := Oom.fuse_both _ _ _ _ _ _ q248 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                have q250 := Oom.fuse_pos _ _ _ _ _ _ q249 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q247)
                                                                                have q251 := Oom.fuse_left _ _ _ _ _ _ q22 (Oom.L (2 ^ t.k) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q252 := Oom.fuse_cancel _ _ _ _ _ _ q251 (Oom.L q205) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q253 := Oom.fuse_both _ _ _ _ _ _ q252 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q254 := Oom.fuse_neg _ _ _ _ _ _ q253 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q250
                                                                                have q255 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q205) (Oom.dot (Int.ofNat 1) (Oom.L
                                                                                  (2 ^ t.k)) Oom.dotZ))) :) _ q219 q254
                                                                                have q256 := Oom.fuse_cancel _ _ _ _ _ _ q33 (Oom.L q205) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q257 := Oom.fuse_both _ _ _ _ _ _ q256 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                have q258 := Oom.fuse_pos _ _ _ _ _ _ q257 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q255)
                                                                                have q260 := peak_le (fun (q259 : Vec t.k) => Nat.le_refl (width Bool))
                                                                                have q261 := Oom.fuse_cancel _ _ _ _ _ _ q32 (Oom.L (width Bool)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q262 := Oom.fuse_both _ _ _ _ _ _ q261 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                have q263 := Oom.fuse_left _ _ _ _ _ _ q20 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q264 := Oom.fuse_cancel _ _ _ _ _ _ q263 (Oom.L (width Bool)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q265 := Oom.fuse_both _ _ _ _ _ _ q264 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                have q266 := Oom.fuse_cancel _ _ _ _ _ _ q32 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q267 := Oom.fuse_both _ _ _ _ _ _ q266 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                have q268 := Oom.fuse_pos _ _ _ _ _ _ q267 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 1 rfl 0 (@Eq.refl Bool true)))
                                                                                have q269 := Oom.fuse_neg _ _ _ _ _ _ q265 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q268
                                                                                have q270 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (width Bool)) (Oom.dot (Int.ofNat 1)
                                                                                  (Oom.L 1) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ width_bool)) q269
                                                                                have q271 := Oom.fuse_pos _ _ _ _ _ _ q262 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q270)
                                                                                have q272 := Oom.fuse_left _ _ _ _ _ _ q20 (Oom.L (width Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q273 := Oom.fuse_cancel _ _ _ _ _ _ q272 (Oom.L (peak fun (i : Vec t.k) => width Bool)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q274 := Oom.fuse_both _ _ _ _ _ _ q273 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                have q275 := Oom.fuse_neg _ _ _ _ _ _ q274 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q271
                                                                                have q276 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) (Oom.L (peak fun (i : Vec t.k) =>
                                                                                  width Bool)) (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L (width Bool)) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q260) q275
                                                                                have q277 := Oom.fuse_pos _ _ _ _ _ _ q218 rfl rfl rfl true _ q258 (Oom.FM.Forward.toHolds _ _ q276)
                                                                                have q278 := Oom.fuse_neg _ _ _ _ _ _ q214 rfl rfl rfl false false q277
                                                                                have q279 := Oom.FM.Forward.lift2 _ _ _ q210 q278 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q22 q206 _ _ (@Eq.refl ℤ
                                                                                  (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q200)
                                                                                have q280 := Oom.fuse_cancel _ _ _ _ _ _ q33 q206 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q281 := Oom.fuse_both _ _ _ _ _ _ q280 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                have q282 := Oom.fuse_pos _ _ _ _ _ _ q281 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q279)
                                                                                have q283 := Oom.fuse_left _ _ _ _ _ _ q22 q206 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q284 := Oom.fuse_cancel _ _ _ _ _ _ q283 (@Oom.L (@Finset.sum (Vec t.k) ℕ _ (@Finset.univ (Vec t.k) (Fintype.ofFinite (Vec t.k))) (fun i => width Bool)))
                                                                                  (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q285 := Oom.fuse_both _ _ _ _ _ _ q284 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q286 := Oom.fuse_neg _ _ _ _ _ _ q285 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q282
                                                                                have q287 := @Oom.sum_bound (Vec t.k) (Fintype.ofFinite (Vec t.k)) (fun i => width Bool)
                                                                                have q288 := Oom.FM.Forward.lift1 (@Oom.Miss false (@Oom.dot (Int.ofNat 0) Oom.dotU (@Oom.dot (Int.negSucc 0) (@Oom.L (@Finset.sum (Vec t.k) ℕ _ (@Finset.univ
                                                                                  (Vec t.k) (Fintype.ofFinite (Vec t.k))) (fun i => width Bool))) (Oom.dot (Int.ofNat 1) q206 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q287) q286
                                                                                have q289 := Oom.fuse_cancel _ _ _ _ _ _ q33 (@Oom.L (@Finset.sum (Vec t.k) ℕ _ (@Finset.univ (Vec t.k) (Fintype.ofFinite (Vec t.k))) (fun i => width Bool)))
                                                                                  (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q290 := Oom.fuse_both _ _ _ _ _ _ q289 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                have q291 := Oom.fuse_pos _ _ _ _ _ _ q290 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q288)
                                                                                have q292 := Oom.fuse_left _ _ _ _ _ _ q22 (@Oom.L (@Finset.sum (Vec t.k) ℕ _ (@Finset.univ (Vec t.k) (Fintype.ofFinite (Vec t.k))) (fun i => width Bool)))
                                                                                  (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q293 := Oom.fuse_cancel _ _ _ _ _ _ q292 (Oom.L (tally fun (i : Vec t.k) => width Bool)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q294 := Oom.fuse_both _ _ _ _ _ _ q293 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q295 := Oom.fuse_neg _ _ _ _ _ _ q294 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q291
                                                                                have q296 := Oom.FM.Forward.lift1 (@Oom.Miss false (@Oom.dot (Int.ofNat 0) Oom.dotU (@Oom.dot (Int.negSucc 0) (Oom.L (tally fun (i : Vec t.k) => width Bool))
                                                                                  (@Oom.dot (Int.ofNat 1) (@Oom.L (@Finset.sum (Vec t.k) ℕ _ (@Finset.univ (Vec t.k) (Fintype.ofFinite (Vec t.k))) (fun i => width Bool))) Oom.dotZ)))) _
                                                                                  (Oom.Laws.L_leRow _ _ q203) q295
                                                                                have q297 := Oom.fuse_cancel _ _ _ _ _ _ q33 (Oom.L (tally fun (i : Vec t.k) => width Bool)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q298 := Oom.fuse_both _ _ _ _ _ _ q297 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                have q299 := Oom.fuse_pos _ _ _ _ _ _ q298 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q296)
                                                                                have q300 := Oom.fuse_left _ _ _ _ _ _ q22 (Oom.L (tally fun (i : Vec t.k) => width Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                let q301 := Oom.L (width (Vec t.k → Bool))
                                                                                have q302 := Oom.fuse_cancel _ _ _ _ _ _ q300 q301 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q303 := Oom.fuse_both _ _ _ _ _ _ q302 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q304 := Oom.fuse_neg _ _ _ _ _ _ q303 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q299
                                                                                have q305 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) q301 (Oom.dot (Int.ofNat
                                                                                  (nat_lit 1)) (Oom.L (tally fun (i : Vec t.k) => width Bool)) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q201)) q304
                                                                                have q306 := Oom.fuse_both _ _ _ _ _ _ q179 q21 (Int.negSucc 2) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q307 := Oom.fuse_cancel _ _ _ _ _ _ q306 q301 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q308 := Oom.fuse_both _ _ _ _ _ _ q307 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                                have q309 := Oom.fuse_pos _ _ _ _ _ _ q308 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q200 (Oom.FM.Forward.toHolds _ _ q305)
                                                                                have q310 := Oom.fuse_left _ _ _ _ _ _ q172 q301 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                let q311 := Oom.L (width (Vec t.k → Bool) + q195)
                                                                                have q312 := Oom.fuse_cancel _ _ _ _ _ _ q310 q311 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q313 := Oom.fuse_both _ _ _ _ _ _ q312 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                                                have q314 := Oom.fuse_neg _ _ _ _ _ _ q313 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q309
                                                                                let q315 := width (Vec t.k → t.g.market.S.ty)
                                                                                let q316 := width (Vec t.k → f.D.ty × Bool → t.g.market.S.ty)
                                                                                have q317 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q315 + q316))
                                                                                let q318 := Oom.L q315
                                                                                have q319 := Oom.fuse_right _ _ _ _ _ _ q20 q21 (Int.ofNat 2) (Int.negSucc 1) rfl
                                                                                let q320 := width t.g.market.S.ty
                                                                                let q321 := Oom.L (tally fun (i : Vec t.k) => q320)
                                                                                have q322 := Oom.fuse_left _ _ _ _ _ _ q319 q321 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q323 := Oom.fuse_cancel _ _ _ _ _ _ q322 q318 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q324 := Oom.fuse_both _ _ _ _ _ _ q323 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                let q326 := peak fun (i : Vec t.k) => q320
                                                                                let q327 := Oom.L (q205 * q326)
                                                                                let q328 := Oom.L q326
                                                                                have q331 := fun (q325 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q327 (Oom.dot (Int.ofNat 1) q328 q207))))
                                                                                  (q329 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q327 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q205 q326 _ rfl)
                                                                                  (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q327 _ _ _ (@Oom.Order.step _ _ _ q328 _ q207 rfl) rfl) q325) q329
                                                                                have q332 := Oom.fuse_left _ _ _ _ _ _ q319 (Oom.L q205) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q333 := Oom.fuse_left _ _ _ _ _ _ q332 q328 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q334 := Oom.fuse_cancel _ _ _ _ _ _ q333 q327 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q335 := Oom.fuse_both _ _ _ _ _ _ q334 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q336 := Oom.fuse_both _ _ _ _ _ _ q32 q21 (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q337 := Oom.fuse_left _ _ _ _ _ _ q336 (Oom.L q205) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q338 := Oom.fuse_cancel _ _ _ _ _ _ q337 q328 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q339 := Oom.fuse_both _ _ _ _ _ _ q338 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q341 := peak_le (fun (q340 : Vec t.k) => Nat.le_refl q320)
                                                                                let q342 := Nat.card t.g.market.S.ty
                                                                                have q343 := Oom.fuse_cancel _ _ _ _ _ _ q242 (Oom.L q342) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q344 := Oom.fuse_both _ _ _ _ _ _ q343 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q345 := Oom.fuse_neg _ _ _ _ _ _ q344 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q241
                                                                                have q346 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q342) q246))) _ (Oom.Laws.L_leRow _ _
                                                                                  (@sites c f t)) q345
                                                                                have q347 := Oom.fuse_cancel _ _ _ _ _ _ q33 (Oom.L q342) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q348 := Oom.fuse_both _ _ _ _ _ _ q347 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                have q349 := Oom.fuse_pos _ _ _ _ _ _ q348 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q346)
                                                                                have q350 := Oom.fuse_left _ _ _ _ _ _ q22 (Oom.L q342) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                let q351 := Oom.L (Nat.clog 2 q342)
                                                                                have q352 := Oom.fuse_cancel _ _ _ _ _ _ q350 q351 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q353 := Oom.fuse_both _ _ _ _ _ _ q352 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q354 := Oom.fuse_neg _ _ _ _ _ _ q353 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q349
                                                                                have q355 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q351 (Oom.dot (Int.ofNat 1)
                                                                                  (Oom.L q342) Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.C.self _)) q354
                                                                                have q356 := Oom.fuse_cancel _ _ _ _ _ _ q33 q351 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q357 := Oom.fuse_both _ _ _ _ _ _ q356 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                have q358 := Oom.fuse_pos _ _ _ _ _ _ q357 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q355)
                                                                                have q359 := Oom.fuse_left _ _ _ _ _ _ q22 q351 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q360 := Oom.fuse_cancel _ _ _ _ _ _ q359 (Oom.L q320) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q361 := Oom.fuse_both _ _ _ _ _ _ q360 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q362 := Oom.fuse_neg _ _ _ _ _ _ q361 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q358
                                                                                have q363 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q320) (Oom.dot
                                                                                  (Int.ofNat 1) q351 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q320 _ (@Oom.eq_le q320 _ (@Circuit.width_alpha _))) q362
                                                                                have q364 := Oom.fuse_cancel _ _ _ _ _ _ q33 (Oom.L q320) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q365 := Oom.fuse_both _ _ _ _ _ _ q364 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q366 := Oom.fuse_pos _ _ _ _ _ _ q365 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q363)
                                                                                have q367 := Oom.fuse_left _ _ _ _ _ _ q22 (Oom.L q320) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q368 := Oom.fuse_cancel _ _ _ _ _ _ q367 q328 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q369 := Oom.fuse_both _ _ _ _ _ _ q368 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q370 := Oom.fuse_neg _ _ _ _ _ _ q369 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q366
                                                                                let q371 := Oom.dot (Int.ofNat 1) (Oom.L q320) Oom.dotZ
                                                                                have q372 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q328 q371))) _ (Oom.Laws.L_leRow _ _ q341) q370
                                                                                have q373 := Oom.fuse_pos _ _ _ _ _ _ q339 rfl rfl rfl true _ q258 (Oom.FM.Forward.toHolds _ _ q372)
                                                                                have q374 := Oom.fuse_neg _ _ _ _ _ _ q335 rfl rfl rfl false false q373
                                                                                have q375 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 2000000000000000001)
                                                                                have q376 := Oom.fuse_cancel _ _ _ _ _ _ q375 q21 (Int.negSucc 1) (Int.ofNat 1) rfl
                                                                                have q377 := Oom.fuse_both _ _ _ _ _ _ q376 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                                                have q378 := Oom.fuse_pos _ _ _ _ _ _ q377 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q66
                                                                                have q379 := Oom.fuse_cancel _ _ _ _ _ _ q319 q327 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q380 := Oom.fuse_both _ _ _ _ _ _ q379 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                                have q381 := Oom.fuse_neg _ _ _ _ _ _ q380 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q378
                                                                                have q382 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q331 q374 q381)
                                                                                have q383 := Oom.fuse_cancel _ _ _ _ _ _ q32 q21 (Int.negSucc 1) (Int.ofNat 2) rfl
                                                                                have q384 := Oom.fuse_cancel _ _ _ _ _ _ q383 q327 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q385 := Oom.fuse_both _ _ _ _ _ _ q384 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                have q386 := Oom.fuse_pos _ _ _ _ _ _ q385 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q382
                                                                                have q387 := Oom.fuse_left _ _ _ _ _ _ q319 q327 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                let q388 := @Oom.L (@Finset.sum (Vec t.k) ℕ _ (@Finset.univ (Vec t.k) (Fintype.ofFinite (Vec t.k))) (fun i => q320))
                                                                                have q389 := Oom.fuse_cancel _ _ _ _ _ _ q387 q388 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q390 := Oom.fuse_both _ _ _ _ _ _ q389 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q391 := Oom.fuse_neg _ _ _ _ _ _ q390 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q386
                                                                                have q392 := @Oom.sum_bound (Vec t.k) (Fintype.ofFinite (Vec t.k)) (fun i => q320)
                                                                                have q393 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q388 (Oom.dot (Int.ofNat 1) q327 Oom.dotZ)))) _
                                                                                  (Oom.Laws.L_leRow _ _ q392) q391
                                                                                have q394 := Oom.fuse_cancel _ _ _ _ _ _ q383 q388 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q395 := Oom.fuse_both _ _ _ _ _ _ q394 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                have q396 := Oom.fuse_pos _ _ _ _ _ _ q395 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q393)
                                                                                have q397 := Oom.fuse_left _ _ _ _ _ _ q319 q388 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q398 := Oom.fuse_cancel _ _ _ _ _ _ q397 q321 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q399 := Oom.fuse_both _ _ _ _ _ _ q398 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q400 := Oom.fuse_neg _ _ _ _ _ _ q399 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q396
                                                                                have q401 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q321 (Oom.dot (Int.ofNat 1) q388 Oom.dotZ)))) _
                                                                                  (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) q400
                                                                                have q402 := Oom.fuse_cancel _ _ _ _ _ _ q383 q321 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q403 := Oom.fuse_both _ _ _ _ _ _ q402 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                have q404 := Oom.fuse_pos _ _ _ _ _ _ q403 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q401)
                                                                                have q405 := Oom.fuse_neg _ _ _ _ _ _ q324 rfl rfl rfl false false q404
                                                                                have q406 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q318 (Oom.dot (Int.ofNat 1) q321 Oom.dotZ)))) _
                                                                                  (@Oom.Laws.L_leRow q315 _ (@Oom.eq_le q315 _ (@width_pi _ _ _ q12 q187))) q405
                                                                                have q407 := Oom.fuse_both _ _ _ _ _ _ q32 q21 (Int.negSucc 2) (Int.ofNat 2) (Int.negSucc 0) rfl
                                                                                have q408 := Oom.fuse_cancel _ _ _ _ _ _ q407 q318 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q409 := Oom.fuse_both _ _ _ _ _ _ q408 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                                have q410 := Oom.fuse_pos _ _ _ _ _ _ q409 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q200 (Oom.FM.Forward.toHolds _ _ q406)
                                                                                have q411 := Oom.fuse_left _ _ _ _ _ _ q172 q318 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                let q412 := Oom.L (q315 + q316)
                                                                                have q413 := Oom.fuse_cancel _ _ _ _ _ _ q411 q412 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q414 := Oom.fuse_both _ _ _ _ _ _ q413 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                                have q415 := Oom.fuse_neg _ _ _ _ _ _ q414 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q410
                                                                                let q417 := width (f.D.ty × Bool → t.g.market.S.ty)
                                                                                let q418 := peak fun (i : Vec t.k) => q417
                                                                                let q419 := Oom.L (q205 * q418)
                                                                                let q420 := Oom.L q418
                                                                                have q423 := fun (q416 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q419 (Oom.dot (Int.ofNat 1) q420 q207))))
                                                                                  (q421 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q419 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q205 q418 _ rfl)
                                                                                  (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q419 _ _ _ (@Oom.Order.step _ _ _ q420 _ q207 rfl) rfl) q416) q421
                                                                                have q424 := Oom.fuse_left _ _ _ _ _ _ q172 (Oom.L q205) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q425 := Oom.fuse_left _ _ _ _ _ _ q424 q420 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q426 := Oom.fuse_cancel _ _ _ _ _ _ q425 q419 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q427 := Oom.fuse_both _ _ _ _ _ _ q426 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                                have q429 := peak_le (fun (q428 : Vec t.k) => Nat.le_refl q417)
                                                                                let q431 := Nat.card (f.D.ty × Bool)
                                                                                let q432 := peak fun (i : f.D.ty × Bool) => q320
                                                                                let q433 := Oom.L (q431 * q432)
                                                                                let q434 := Oom.L q432
                                                                                let q435 := Oom.dot (Int.ofNat 1) (Oom.L q431) Oom.dotZ
                                                                                have q438 := fun (q430 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q433 (Oom.dot (Int.ofNat 1) q434 q435))))
                                                                                  (q436 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q433 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q431 q432 _ rfl)
                                                                                  (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q433 _ _ _ (@Oom.Order.step _ _ _ q434 _ q435 rfl) rfl) q430) q436
                                                                                have q439 := Oom.fuse_left _ _ _ _ _ _ q319 (Oom.L q431) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q440 := Oom.fuse_left _ _ _ _ _ _ q439 q434 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q441 := Oom.fuse_cancel _ _ _ _ _ _ q440 q433 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q442 := Oom.fuse_both _ _ _ _ _ _ q441 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                                have q443 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_prod f.D.ty Bool))
                                                                                let q445 := Oom.L (Nat.card f.D.ty * Nat.card Bool)
                                                                                have q447 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (Nat.card f.D.ty * Nat.card Bool))
                                                                                have q449 := fun (q444 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q445 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card Bool)) (Oom.dot
                                                                                  (Int.ofNat 1) (Oom.L (Nat.card f.D.ty)) Oom.dotZ))))) (q446 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q445 Oom.dotZ))) =>
                                                                                  And.left q447 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q445 _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q444) q446
                                                                                have q450 := Oom.fuse_left _ _ _ _ _ _ q22 (Oom.L (Nat.card f.D.ty)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q451 := Oom.fuse_left _ _ _ _ _ _ q450 (Oom.L (Nat.card Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q452 := Oom.fuse_cancel _ _ _ _ _ _ q451 q445 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q453 := Oom.fuse_both _ _ _ _ _ _ q452 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                                have q454 := Oom.fuse_cancel _ _ _ _ _ _ q233 (Oom.L (Nat.card f.D.ty)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q455 := Oom.fuse_both _ _ _ _ _ _ q454 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q456 := Oom.fuse_neg _ _ _ _ _ _ q455 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q232
                                                                                have q457 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card f.D.ty)) q237))) _
                                                                                  (Oom.Laws.L_leRow _ _ (@Format.dirs c f)) q456
                                                                                have q458 := Oom.fuse_cancel _ _ _ _ _ _ q33 (Oom.L (Nat.card f.D.ty)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q459 := Oom.fuse_both _ _ _ _ _ _ q458 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                have q460 := Oom.fuse_pos _ _ _ _ _ _ q459 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q457)
                                                                                have q461 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ Oom.card_bool)
                                                                                have q462 := Oom.fuse_left _ _ _ _ _ _ q20 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q463 := Oom.fuse_cancel _ _ _ _ _ _ q462 (Oom.L (Nat.card Bool)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q464 := Oom.fuse_both _ _ _ _ _ _ q463 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q465 := Oom.fuse_cancel _ _ _ _ _ _ q32 (Oom.L 2) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q466 := Oom.fuse_both _ _ _ _ _ _ q465 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                                                have q467 := Oom.fuse_pos _ _ _ _ _ _ q466 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 2 rfl 1 (@Eq.refl Bool true)))
                                                                                have q468 := Oom.fuse_neg _ _ _ _ _ _ q464 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q467
                                                                                have q469 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card Bool)) (Oom.dot (Int.ofNat 1)
                                                                                  (Oom.L 2) Oom.dotZ)))) _ q461 q468
                                                                                have q470 := Oom.fuse_left _ _ _ _ _ _ q215 (Oom.L (Nat.card f.D.ty)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q471 := Oom.fuse_cancel _ _ _ _ _ _ q470 (Oom.L (Nat.card Bool)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q472 := Oom.fuse_both _ _ _ _ _ _ q471 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q473 := Oom.fuse_pos _ _ _ _ _ _ q472 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q460 (Oom.FM.Forward.toHolds _ _ q469)
                                                                                have q474 := Oom.fuse_neg _ _ _ _ _ _ q453 rfl rfl rfl false false q473
                                                                                have q475 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000002)
                                                                                have q476 := Oom.fuse_cancel _ _ _ _ _ _ q475 q21 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                have q477 := Oom.fuse_both _ _ _ _ _ _ q476 Oom.dotU (Int.negSucc 1) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                                                have q478 := Oom.fuse_pos _ _ _ _ _ _ q477 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q66
                                                                                have q479 := Oom.fuse_cancel _ _ _ _ _ _ q22 q445 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q480 := Oom.fuse_both _ _ _ _ _ _ q479 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 1) rfl
                                                                                have q481 := Oom.fuse_neg _ _ _ _ _ _ q480 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q478
                                                                                have q482 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q449 q474 q481)
                                                                                have q483 := Oom.fuse_cancel _ _ _ _ _ _ q33 q445 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q484 := Oom.fuse_both _ _ _ _ _ _ q483 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                                                have q485 := Oom.fuse_pos _ _ _ _ _ _ q484 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q482
                                                                                have q486 := Oom.fuse_left _ _ _ _ _ _ q22 q445 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q487 := Oom.fuse_cancel _ _ _ _ _ _ q486 (Oom.L q431) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q488 := Oom.fuse_both _ _ _ _ _ _ q487 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                                have q489 := Oom.fuse_neg _ _ _ _ _ _ q488 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q485
                                                                                have q490 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q431) (Oom.dot
                                                                                  (Int.ofNat 1) q445 Oom.dotZ)))) _ q443 q489
                                                                                have q491 := Oom.fuse_cancel _ _ _ _ _ _ q33 (Oom.L q431) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q492 := Oom.fuse_both _ _ _ _ _ _ q491 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                                                have q493 := Oom.fuse_pos _ _ _ _ _ _ q492 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q490)
                                                                                have q495 := peak_le (fun (q494 : f.D.ty × Bool) => Nat.le_refl q320)
                                                                                have q496 := Oom.fuse_cancel _ _ _ _ _ _ q367 q434 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q497 := Oom.fuse_both _ _ _ _ _ _ q496 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q498 := Oom.fuse_neg _ _ _ _ _ _ q497 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q366
                                                                                have q499 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q434 q371))) _ (Oom.Laws.L_leRow _ _ q495) q498
                                                                                have q500 := Oom.fuse_left _ _ _ _ _ _ q336 (Oom.L q431) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q501 := Oom.fuse_cancel _ _ _ _ _ _ q500 q434 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q502 := Oom.fuse_both _ _ _ _ _ _ q501 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                                have q503 := Oom.fuse_pos _ _ _ _ _ _ q502 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q493 (Oom.FM.Forward.toHolds _ _ q499)
                                                                                have q504 := Oom.fuse_neg _ _ _ _ _ _ q442 rfl rfl rfl false false q503
                                                                                have q505 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2)
                                                                                have q506 := Oom.fuse_right _ _ _ _ _ _ q505 q21 (Int.ofNat 2) (Int.negSucc 0) rfl
                                                                                have q507 := Oom.fuse_cancel _ _ _ _ _ _ q506 q433 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q508 := Oom.fuse_both _ _ _ _ _ _ q507 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q509 := Oom.fuse_neg _ _ _ _ _ _ q508 rfl rfl rfl false false q200
                                                                                have q510 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q438 q504 q509)
                                                                                have q511 := Oom.fuse_cancel _ _ _ _ _ _ q383 q433 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q512 := Oom.fuse_both _ _ _ _ _ _ q511 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                                                have q513 := Oom.fuse_pos _ _ _ _ _ _ q512 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q510
                                                                                have q514 := Oom.fuse_left _ _ _ _ _ _ q319 q433 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                let q515 := @Oom.L (@Finset.sum (f.D.ty × Bool) ℕ _ (@Finset.univ (f.D.ty × Bool) (Fintype.ofFinite (f.D.ty × Bool))) (fun i => q320))
                                                                                have q516 := Oom.fuse_cancel _ _ _ _ _ _ q514 q515 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q517 := Oom.fuse_both _ _ _ _ _ _ q516 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                                have q518 := Oom.fuse_neg _ _ _ _ _ _ q517 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q513
                                                                                have q519 := @Oom.sum_bound (f.D.ty × Bool) (Fintype.ofFinite (f.D.ty × Bool)) (fun i => q320)
                                                                                have q520 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q515 (Oom.dot (Int.ofNat 1) q433 Oom.dotZ)))) _
                                                                                  (Oom.Laws.L_leRow _ _ q519) q518
                                                                                have q521 := Oom.fuse_cancel _ _ _ _ _ _ q383 q515 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q522 := Oom.fuse_both _ _ _ _ _ _ q521 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                                                have q523 := Oom.fuse_pos _ _ _ _ _ _ q522 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q520)
                                                                                have q524 := Oom.fuse_left _ _ _ _ _ _ q319 q515 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                let q525 := Oom.L (tally fun (i : f.D.ty × Bool) => q320)
                                                                                have q526 := Oom.fuse_cancel _ _ _ _ _ _ q524 q525 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q527 := Oom.fuse_both _ _ _ _ _ _ q526 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                                have q528 := Oom.fuse_neg _ _ _ _ _ _ q527 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q523
                                                                                have q529 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q525 (Oom.dot (Int.ofNat 1) q515 Oom.dotZ)))) _
                                                                                  (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) q528
                                                                                have q530 := Oom.fuse_cancel _ _ _ _ _ _ q383 q525 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q531 := Oom.fuse_both _ _ _ _ _ _ q530 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                                                have q532 := Oom.fuse_pos _ _ _ _ _ _ q531 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q529)
                                                                                have q533 := Oom.fuse_left _ _ _ _ _ _ q319 q525 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                let q534 := Oom.L q417
                                                                                have q535 := Oom.fuse_cancel _ _ _ _ _ _ q533 q534 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q536 := Oom.fuse_both _ _ _ _ _ _ q535 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                                have q537 := Oom.fuse_neg _ _ _ _ _ _ q536 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q532
                                                                                have q538 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q534 (Oom.dot (Int.ofNat 1) q525 Oom.dotZ)))) _
                                                                                  (@Oom.Laws.L_leRow q417 _ (@Oom.eq_le q417 _ (@width_pi _ _ _ q189 q191))) q537
                                                                                have q539 := Oom.fuse_cancel _ _ _ _ _ _ q383 q534 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q540 := Oom.fuse_both _ _ _ _ _ _ q539 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                                                have q541 := Oom.fuse_pos _ _ _ _ _ _ q540 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q538)
                                                                                have q542 := Oom.fuse_left _ _ _ _ _ _ q319 q534 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q543 := Oom.fuse_cancel _ _ _ _ _ _ q542 q420 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q544 := Oom.fuse_both _ _ _ _ _ _ q543 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                                have q545 := Oom.fuse_neg _ _ _ _ _ _ q544 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q541
                                                                                have q546 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q420 (Oom.dot (Int.ofNat 1) q534 Oom.dotZ)))) _
                                                                                  (Oom.Laws.L_leRow _ _ q429) q545
                                                                                have q547 := Oom.fuse_left _ _ _ _ _ _ q407 (Oom.L q205) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q548 := Oom.fuse_cancel _ _ _ _ _ _ q547 q420 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q549 := Oom.fuse_both _ _ _ _ _ _ q548 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q550 := Oom.fuse_pos _ _ _ _ _ _ q549 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q258 (Oom.FM.Forward.toHolds _ _ q546)
                                                                                have q551 := Oom.fuse_neg _ _ _ _ _ _ q427 rfl rfl rfl false false q550
                                                                                have q552 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 3000000000000000002)
                                                                                have q553 := Oom.fuse_cancel _ _ _ _ _ _ q552 q21 (Int.negSucc 2) (Int.ofNat 1) rfl
                                                                                have q554 := Oom.fuse_both _ _ _ _ _ _ q553 Oom.dotU (Int.negSucc 1) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                                                have q555 := Oom.fuse_pos _ _ _ _ _ _ q554 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q66
                                                                                have q556 := Oom.fuse_cancel _ _ _ _ _ _ q172 q419 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q557 := Oom.fuse_both _ _ _ _ _ _ q556 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 1) rfl
                                                                                have q558 := Oom.fuse_neg _ _ _ _ _ _ q557 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q555
                                                                                have q559 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q423 q551 q558)
                                                                                have q560 := Oom.fuse_cancel _ _ _ _ _ _ q32 q21 (Int.negSucc 2) (Int.ofNat 3) rfl
                                                                                have q561 := Oom.fuse_cancel _ _ _ _ _ _ q560 q419 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q562 := Oom.fuse_both _ _ _ _ _ _ q561 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                                                have q563 := Oom.fuse_pos _ _ _ _ _ _ q562 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q559
                                                                                have q564 := Oom.fuse_left _ _ _ _ _ _ q172 q419 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                let q565 := @Oom.L (@Finset.sum (Vec t.k) ℕ _ (@Finset.univ (Vec t.k) (Fintype.ofFinite (Vec t.k))) (fun i => q417))
                                                                                have q566 := Oom.fuse_cancel _ _ _ _ _ _ q564 q565 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q567 := Oom.fuse_both _ _ _ _ _ _ q566 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                                have q568 := Oom.fuse_neg _ _ _ _ _ _ q567 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q563
                                                                                have q569 := @Oom.sum_bound (Vec t.k) (Fintype.ofFinite (Vec t.k)) (fun i => q417)
                                                                                have q570 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q565 (Oom.dot (Int.ofNat 1) q419 Oom.dotZ)))) _
                                                                                  (Oom.Laws.L_leRow _ _ q569) q568
                                                                                have q571 := Oom.fuse_cancel _ _ _ _ _ _ q560 q565 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q572 := Oom.fuse_both _ _ _ _ _ _ q571 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                                                have q573 := Oom.fuse_pos _ _ _ _ _ _ q572 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q570)
                                                                                have q574 := Oom.fuse_left _ _ _ _ _ _ q172 q565 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                let q575 := Oom.L (tally fun (i : Vec t.k) => q417)
                                                                                have q576 := Oom.fuse_cancel _ _ _ _ _ _ q574 q575 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q577 := Oom.fuse_both _ _ _ _ _ _ q576 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                                have q578 := Oom.fuse_neg _ _ _ _ _ _ q577 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q573
                                                                                have q579 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q575 (Oom.dot (Int.ofNat 1) q565 Oom.dotZ)))) _
                                                                                  (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) q578
                                                                                have q580 := Oom.fuse_cancel _ _ _ _ _ _ q560 q575 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q581 := Oom.fuse_both _ _ _ _ _ _ q580 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                                                have q582 := Oom.fuse_pos _ _ _ _ _ _ q581 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q579)
                                                                                have q583 := Oom.fuse_left _ _ _ _ _ _ q172 q575 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                let q584 := Oom.L q316
                                                                                have q585 := Oom.fuse_cancel _ _ _ _ _ _ q583 q584 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q586 := Oom.fuse_both _ _ _ _ _ _ q585 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                                have q587 := Oom.fuse_neg _ _ _ _ _ _ q586 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q582
                                                                                have q588 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q584 (Oom.dot (Int.ofNat 1) q575 Oom.dotZ)))) _
                                                                                  (@Oom.Laws.L_leRow q316 _ (@Oom.eq_le q316 _ (@width_pi _ _ _ q12 q192))) q587
                                                                                have q589 := Oom.fuse_cancel _ _ _ _ _ _ q560 q584 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q590 := Oom.fuse_both _ _ _ _ _ _ q589 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                                                have q591 := Oom.fuse_pos _ _ _ _ _ _ q590 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q588)
                                                                                have q592 := Oom.fuse_left _ _ _ _ _ _ q172 q584 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q593 := Oom.fuse_cancel _ _ _ _ _ _ q592 q412 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q594 := Oom.fuse_both _ _ _ _ _ _ q593 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                                have q595 := Oom.fuse_neg _ _ _ _ _ _ q594 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q591
                                                                                have q596 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q412 (Oom.dot (Int.ofNat 1) q318 Oom.dotZ))))
                                                                                  (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q412 (Oom.dot (Int.ofNat 1) q584 Oom.dotZ)))) _ (And.left q317) q415 q595
                                                                                have q597 := Oom.fuse_cancel _ _ _ _ _ _ q560 q412 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q598 := Oom.fuse_both _ _ _ _ _ _ q597 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                                                                                have q599 := Oom.fuse_pos _ _ _ _ _ _ q598 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q596)
                                                                                have q600 := Oom.fuse_left _ _ _ _ _ _ q172 q412 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                let q601 := Oom.L q195
                                                                                have q602 := Oom.fuse_cancel _ _ _ _ _ _ q600 q601 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q603 := Oom.fuse_both _ _ _ _ _ _ q602 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                                                have q604 := Oom.fuse_neg _ _ _ _ _ _ q603 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q599
                                                                                have q605 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q601 (Oom.dot (Int.ofNat 1) q412 Oom.dotZ)))) _
                                                                                  (@Oom.Laws.L_leRow q195 _ (@Oom.eq_le q195 _ (@width_prod _ _ _ _ (@instFinitePinForall _ _ _ q12 q187) (@instFinitePinForall _ _ _ q12 q192)))) q604
                                                                                have q606 := Oom.fuse_cancel _ _ _ _ _ _ q560 q601 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q607 := Oom.fuse_both _ _ _ _ _ _ q606 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                                                                                have q608 := Oom.fuse_pos _ _ _ _ _ _ q607 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q605)
                                                                                have q609 := Oom.fuse_left _ _ _ _ _ _ q172 q601 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q610 := Oom.fuse_cancel _ _ _ _ _ _ q609 q311 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q611 := Oom.fuse_both _ _ _ _ _ _ q610 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                                                have q612 := Oom.fuse_neg _ _ _ _ _ _ q611 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q608
                                                                                have q613 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q311 (Oom.dot (Int.ofNat 1) q301 Oom.dotZ))))
                                                                                  (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q311 (Oom.dot (Int.ofNat 1) q601 Oom.dotZ)))) _ (And.left q196) q314 q612
                                                                                have q614 := Oom.fuse_cancel _ _ _ _ _ _ q560 q311 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q615 := Oom.fuse_both _ _ _ _ _ _ q614 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
                                                                                have q616 := Oom.fuse_pos _ _ _ _ _ _ q615 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q613)
                                                                                have q617 := Oom.fuse_left _ _ _ _ _ _ q172 q311 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                let q618 := Oom.L (width ((Vec t.k → Bool) × (Vec t.k → t.g.market.S.ty) × (Vec t.k → f.D.ty × Bool → t.g.market.S.ty)))
                                                                                have q619 := Oom.fuse_cancel _ _ _ _ _ _ q617 q618 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q620 := Oom.fuse_both _ _ _ _ _ _ q619 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                                                                have q621 := Oom.fuse_neg _ _ _ _ _ _ q620 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q616
                                                                                have q622 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q618 (Oom.dot
                                                                                  (Int.ofNat 1) q311 Oom.dotZ)))) _ q194 q621
                                                                                have q623 := Oom.fuse_cancel _ _ _ _ _ _ q560 q618 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q624 := Oom.fuse_both _ _ _ _ _ _ q623 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
                                                                                have q625 := Oom.fuse_pos _ _ _ _ _ _ q624 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q622)
                                                                                have q626 := Oom.fuse_left _ _ _ _ _ _ q172 q618 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q627 := Oom.fuse_cancel _ _ _ _ _ _ q626 q181 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q628 := Oom.fuse_both _ _ _ _ _ _ q627 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                                                                have q629 := Oom.fuse_neg _ _ _ _ _ _ q628 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q625
                                                                                have q630 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q181 (Oom.dot (Int.ofNat 1) q618 Oom.dotZ)))) _
                                                                                  (@Oom.Laws.L_leRow q173 _ (@Oom.eq_le q173 _ (@Layout.bus_width _ _ _))) q629
                                                                                have q631 := Oom.fuse_pos _ _ _ _ _ _ q183 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q630)
                                                                                have q632 := Oom.fuse_left _ _ _ _ _ _ q172 q181 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q633 := Oom.fuse_cancel _ _ _ _ _ _ q632 q175 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q634 := Oom.fuse_both _ _ _ _ _ _ q633 Oom.dotU (Int.ofNat 1) (Int.ofNat 6) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
                                                                                have q635 := Oom.fuse_neg _ _ _ _ _ _ q634 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q631
                                                                                let q637 := width (Routes t.g t.k f.D.ty t.D.ty)
                                                                                let q638 := peak fun (i : Bool) => q637
                                                                                let q639 := Oom.L (Nat.card Bool * q638)
                                                                                let q640 := Oom.L q638
                                                                                have q643 := fun (q636 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q639 (Oom.dot (Int.ofNat 1) q640 (Oom.dot (Int.ofNat 1) (Oom.L
                                                                                  (Nat.card Bool)) Oom.dotZ))))) (q641 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q639 Oom.dotZ))) => And.left
                                                                                  (@Oom.Laws.L_mulRow_up _ q638 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q639 _ _ _ (@Oom.Order.step _ _ _ q640 _ _ rfl) rfl) q636) q641
                                                                                have q644 := Oom.fuse_left _ _ _ _ _ _ q172 (Oom.L (Nat.card Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q645 := Oom.fuse_left _ _ _ _ _ _ q644 q640 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q646 := Oom.fuse_cancel _ _ _ _ _ _ q645 q639 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q647 := Oom.fuse_both _ _ _ _ _ _ q646 Oom.dotU (Int.ofNat 0) (Int.ofNat 5) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
                                                                                have q649 := Oom.Laws.L_leRow _ _ (peak_le (fun (q648 : Bool) => Nat.le_refl q637))
                                                                                have q652 := @instFinitePinOption _ _ (Circuit.instFinitePinTy t.D)
                                                                                have q653 := @instFinitePinProd _ _ _ _ q652 (Circuit.instFinitePinTy t.g.T)
                                                                                have q654 := @instFinitePinForall _ _ _ q189 (fun (q651 : f.D.ty × Bool) => q653)
                                                                                have q655 := @instFinitePinForall _ _ _ q12 (fun (q650 : Vec t.k) => q654)
                                                                                have q657 := @instFinitePinForall _ _ _ (@Finite.of_fintype q3.ty q3.fin) (fun (q656 : q3.ty) => q653)
                                                                                have q658 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@width_prod _ _ _ _ q655 q657))
                                                                                let q659 := width (Vec t.k → f.D.ty × Bool → Option t.D.ty × t.g.T.ty)
                                                                                let q660 := width (q3.ty → Option t.D.ty × t.g.T.ty)
                                                                                have q661 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q659 + q660))
                                                                                let q663 := width (f.D.ty × Bool → Option t.D.ty × t.g.T.ty)
                                                                                let q664 := peak fun (i : Vec t.k) => q663
                                                                                let q665 := Oom.L (q205 * q664)
                                                                                let q666 := Oom.L q664
                                                                                have q669 := fun (q662 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q665 (Oom.dot (Int.ofNat 1) q666 q207))))
                                                                                  (q667 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q665 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q205 q664 _ rfl)
                                                                                  (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q665 _ _ _ (@Oom.Order.step _ _ _ q666 _ q207 rfl) rfl) q662) q667
                                                                                have q671 := peak_le (fun (q670 : Vec t.k) => Nat.le_refl q663)
                                                                                let q673 := width (Option t.D.ty × t.g.T.ty)
                                                                                let q674 := peak fun (i : f.D.ty × Bool) => q673
                                                                                let q675 := Oom.L (q431 * q674)
                                                                                let q676 := Oom.L q674
                                                                                have q679 := fun (q672 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q675 (Oom.dot (Int.ofNat 1) q676 q435))))
                                                                                  (q677 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q675 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q431 q674 _ rfl)
                                                                                  (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q675 _ _ _ (@Oom.Order.step _ _ _ q676 _ q435 rfl) rfl) q672) q677
                                                                                have q681 := peak_le (fun (q680 : f.D.ty × Bool) => Nat.le_refl q673)
                                                                                let q682 := width (Option t.D.ty)
                                                                                let q683 := width t.g.T.ty
                                                                                have q684 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q682 + q683))
                                                                                have q685 := Oom.eq_le _ _ (@width_option _ _ (Circuit.instFinitePinTy t.D))
                                                                                have q686 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (width t.D.ty + 1))
                                                                                have q687 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Circuit.width_alpha t.D))
                                                                                let q688 := Nat.card t.D.ty
                                                                                have q689 := Oom.fuse_cancel _ _ _ _ _ _ q233 (Oom.L q688) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q690 := Oom.fuse_both _ _ _ _ _ _ q689 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q691 := Oom.fuse_neg _ _ _ _ _ _ q690 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q232
                                                                                have q692 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q688) q237))) _ (Oom.Laws.L_leRow _ _
                                                                                  (@dirs c f t)) q691
                                                                                have q693 := Oom.fuse_cancel _ _ _ _ _ _ q33 (Oom.L q688) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q694 := Oom.fuse_both _ _ _ _ _ _ q693 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                have q695 := Oom.fuse_pos _ _ _ _ _ _ q694 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q692)
                                                                                have q696 := Oom.fuse_left _ _ _ _ _ _ q22 (Oom.L q688) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q697 := Oom.fuse_cancel _ _ _ _ _ _ q696 (Oom.L (Nat.clog 2 q688)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q698 := Oom.fuse_both _ _ _ _ _ _ q697 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q699 := Oom.fuse_neg _ _ _ _ _ _ q698 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q695
                                                                                have q700 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 q688)) (Oom.dot (Int.ofNat 1)
                                                                                  (Oom.L q688) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.C.self q688)) q699
                                                                                have q701 := Oom.fuse_cancel _ _ _ _ _ _ q33 (Oom.L (Nat.clog 2 q688)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q702 := Oom.fuse_both _ _ _ _ _ _ q701 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                have q703 := Oom.fuse_pos _ _ _ _ _ _ q702 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q700)
                                                                                have q704 := Oom.fuse_left _ _ _ _ _ _ q22 (Oom.L (Nat.clog 2 q688)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q705 := Oom.fuse_cancel _ _ _ _ _ _ q704 (Oom.L (width t.D.ty)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q706 := Oom.fuse_both _ _ _ _ _ _ q705 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q707 := Oom.fuse_neg _ _ _ _ _ _ q706 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q703
                                                                                have q708 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (width t.D.ty)) (Oom.dot (Int.ofNat 1) (Oom.L
                                                                                  (Nat.clog 2 q688)) Oom.dotZ)))) _ q687 q707
                                                                                have q709 := Oom.fuse_cancel _ _ _ _ _ _ q33 (Oom.L (width t.D.ty)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q710 := Oom.fuse_both _ _ _ _ _ _ q709 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                have q711 := Oom.fuse_pos _ _ _ _ _ _ q710 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q708)
                                                                                have q712 := Oom.fuse_left _ _ _ _ _ _ q22 (Oom.L (width t.D.ty)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                let q713 := Oom.L (width t.D.ty + 1)
                                                                                have q714 := Oom.fuse_cancel _ _ _ _ _ _ q712 q713 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q715 := Oom.fuse_both _ _ _ _ _ _ q714 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q716 := Oom.fuse_neg _ _ _ _ _ _ q715 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q711
                                                                                have q717 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000)
                                                                                have q718 := Oom.fuse_cancel _ _ _ _ _ _ q717 q21 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                have q719 := Oom.fuse_both _ _ _ _ _ _ q718 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                                                have q720 := Oom.fuse_pos _ _ _ _ _ _ q719 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q66
                                                                                have q721 := Oom.fuse_cancel _ _ _ _ _ _ q215 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q722 := Oom.fuse_both _ _ _ _ _ _ q721 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                have q723 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true)
                                                                                have q724 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) q723
                                                                                have q725 := Oom.fuse_pos _ _ _ _ _ _ q722 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q720 q724
                                                                                have q726 := Oom.fuse_left _ _ _ _ _ _ q22 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q727 := Oom.fuse_cancel _ _ _ _ _ _ q726 q713 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q728 := Oom.fuse_both _ _ _ _ _ _ q727 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q729 := Oom.fuse_neg _ _ _ _ _ _ q728 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q725
                                                                                have q730 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q713 (Oom.dot (Int.ofNat 1) (Oom.L
                                                                                  (width t.D.ty)) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q713 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _
                                                                                  (And.left q686) q716 q729
                                                                                have q731 := Oom.fuse_cancel _ _ _ _ _ _ q33 q713 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q732 := Oom.fuse_both _ _ _ _ _ _ q731 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                                                have q733 := Oom.fuse_pos _ _ _ _ _ _ q732 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q730)
                                                                                have q734 := Oom.fuse_left _ _ _ _ _ _ q22 q713 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q735 := Oom.fuse_cancel _ _ _ _ _ _ q734 (Oom.L q682) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q736 := Oom.fuse_both _ _ _ _ _ _ q735 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                                have q737 := Oom.fuse_neg _ _ _ _ _ _ q736 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q733
                                                                                have q738 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q682) (Oom.dot
                                                                                  (Int.ofNat 1) q713 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q685) q737
                                                                                have q739 := Oom.fuse_cancel _ _ _ _ _ _ q33 (Oom.L q682) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q740 := Oom.fuse_both _ _ _ _ _ _ q739 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                                                have q741 := Oom.fuse_pos _ _ _ _ _ _ q740 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q738)
                                                                                have q742 := Oom.fuse_left _ _ _ _ _ _ q22 (Oom.L q682) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                let q743 := Oom.L (q682 + q683)
                                                                                have q744 := Oom.fuse_cancel _ _ _ _ _ _ q742 q743 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q745 := Oom.fuse_both _ _ _ _ _ _ q744 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                                have q746 := Oom.fuse_neg _ _ _ _ _ _ q745 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q741
                                                                                let q747 := Nat.card t.g.T.ty
                                                                                have q748 := Oom.fuse_cancel _ _ _ _ _ _ q242 (Oom.L q747) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q749 := Oom.fuse_both _ _ _ _ _ _ q748 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q750 := Oom.fuse_neg _ _ _ _ _ _ q749 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q241
                                                                                have q751 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q747) q246))) _ (Oom.Laws.L_leRow _ _
                                                                                  (@labels c f t)) q750
                                                                                have q752 := Oom.fuse_cancel _ _ _ _ _ _ q33 (Oom.L q747) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q753 := Oom.fuse_both _ _ _ _ _ _ q752 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                have q754 := Oom.fuse_pos _ _ _ _ _ _ q753 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q751)
                                                                                have q755 := Oom.fuse_left _ _ _ _ _ _ q22 (Oom.L q747) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                let q756 := Oom.L (Nat.clog 2 q747)
                                                                                have q757 := Oom.fuse_cancel _ _ _ _ _ _ q755 q756 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q758 := Oom.fuse_both _ _ _ _ _ _ q757 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q759 := Oom.fuse_neg _ _ _ _ _ _ q758 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q754
                                                                                have q760 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q756 (Oom.dot (Int.ofNat 1)
                                                                                  (Oom.L q747) Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.C.self _)) q759
                                                                                have q761 := Oom.fuse_cancel _ _ _ _ _ _ q33 q756 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q762 := Oom.fuse_both _ _ _ _ _ _ q761 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                have q763 := Oom.fuse_pos _ _ _ _ _ _ q762 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q760)
                                                                                have q764 := Oom.fuse_left _ _ _ _ _ _ q22 q756 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q765 := Oom.fuse_cancel _ _ _ _ _ _ q764 (Oom.L q683) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q766 := Oom.fuse_both _ _ _ _ _ _ q765 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q767 := Oom.fuse_neg _ _ _ _ _ _ q766 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q763
                                                                                have q768 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q683) (Oom.dot
                                                                                  (Int.ofNat 1) q756 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q683 _ (@Oom.eq_le q683 _ (@Circuit.width_alpha _))) q767
                                                                                have q769 := Oom.fuse_cancel _ _ _ _ _ _ q33 (Oom.L q683) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q770 := Oom.fuse_both _ _ _ _ _ _ q769 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                                have q771 := Oom.fuse_pos _ _ _ _ _ _ q770 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl)
                                                                                  (Oom.FM.Forward.toHolds _ _ q768)
                                                                                have q772 := Oom.fuse_left _ _ _ _ _ _ q22 (Oom.L q683) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q773 := Oom.fuse_cancel _ _ _ _ _ _ q772 q743 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q774 := Oom.fuse_both _ _ _ _ _ _ q773 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                                have q775 := Oom.fuse_neg _ _ _ _ _ _ q774 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q771
                                                                                have q776 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q743 (Oom.dot (Int.ofNat 1) (Oom.L q682) Oom.dotZ))))
                                                                                  (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q743 (Oom.dot (Int.ofNat 1) (Oom.L q683) Oom.dotZ)))) _ (And.left q684) q746 q775
                                                                                have q777 := Oom.fuse_cancel _ _ _ _ _ _ q33 q743 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q778 := Oom.fuse_both _ _ _ _ _ _ q777 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                                                                                have q779 := Oom.fuse_pos _ _ _ _ _ _ q778 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q776)
                                                                                have q780 := Oom.fuse_left _ _ _ _ _ _ q22 q743 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                let q781 := Oom.L q673
                                                                                have q782 := Oom.fuse_cancel _ _ _ _ _ _ q780 q781 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q783 := Oom.fuse_both _ _ _ _ _ _ q782 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                                                have q784 := Oom.fuse_neg _ _ _ _ _ _ q783 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q779
                                                                                have q785 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q781 (Oom.dot (Int.ofNat 1) q743 Oom.dotZ)))) _
                                                                                  (@Oom.Laws.L_leRow q673 _ (@Oom.eq_le q673 _ (@width_prod _ _ _ _ q652 (Circuit.instFinitePinTy t.g.T)))) q784
                                                                                have q786 := Oom.fuse_cancel _ _ _ _ _ _ q33 q781 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q787 := Oom.fuse_both _ _ _ _ _ _ q786 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                                                                                have q788 := Oom.fuse_pos _ _ _ _ _ _ q787 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q785)
                                                                                have q789 := Oom.fuse_left _ _ _ _ _ _ q22 q781 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q790 := Oom.fuse_cancel _ _ _ _ _ _ q789 q676 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q791 := Oom.fuse_both _ _ _ _ _ _ q790 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                                                have q792 := Oom.fuse_neg _ _ _ _ _ _ q791 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q788
                                                                                let q793 := Oom.dot (Int.ofNat 1) q781 Oom.dotZ
                                                                                have q794 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q676 q793))) _ (Oom.Laws.L_leRow _ _ q681) q792
                                                                                have q795 := Oom.fuse_cancel _ _ _ _ _ _ q500 q676 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q796 := Oom.fuse_both _ _ _ _ _ _ q795 Oom.dotU (Int.negSucc 2) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                                have q797 := Oom.fuse_pos _ _ _ _ _ _ q796 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q493 (Oom.FM.Forward.toHolds _ _ q794)
                                                                                have q798 := Oom.fuse_left _ _ _ _ _ _ q439 q676 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q799 := Oom.fuse_cancel _ _ _ _ _ _ q798 q675 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q800 := Oom.fuse_both _ _ _ _ _ _ q799 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                                                                have q801 := Oom.fuse_neg _ _ _ _ _ _ q800 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q797
                                                                                have q802 := Oom.FM.Forward.lift2 _ _ _ q679 q801 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q506 q675 _ _ (@Eq.refl ℤ
                                                                                  (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q478)
                                                                                have q803 := Oom.fuse_cancel _ _ _ _ _ _ q383 q675 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q804 := Oom.fuse_both _ _ _ _ _ _ q803 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
                                                                                have q805 := Oom.fuse_pos _ _ _ _ _ _ q804 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q802)
                                                                                have q806 := Oom.fuse_left _ _ _ _ _ _ q319 q675 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                let q807 := @Oom.L (@Finset.sum (f.D.ty × Bool) ℕ _ (@Finset.univ (f.D.ty × Bool) (Fintype.ofFinite (f.D.ty × Bool))) (fun i => q673))
                                                                                have q808 := Oom.fuse_cancel _ _ _ _ _ _ q806 q807 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q809 := Oom.fuse_both _ _ _ _ _ _ q808 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                                                                have q810 := Oom.fuse_neg _ _ _ _ _ _ q809 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q805
                                                                                have q811 := @Oom.sum_bound (f.D.ty × Bool) (Fintype.ofFinite (f.D.ty × Bool)) (fun i => q673)
                                                                                have q812 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q807 (Oom.dot (Int.ofNat 1) q675 Oom.dotZ)))) _
                                                                                  (Oom.Laws.L_leRow _ _ q811) q810
                                                                                have q813 := Oom.fuse_cancel _ _ _ _ _ _ q383 q807 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q814 := Oom.fuse_both _ _ _ _ _ _ q813 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
                                                                                have q815 := Oom.fuse_pos _ _ _ _ _ _ q814 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q812)
                                                                                have q816 := Oom.fuse_left _ _ _ _ _ _ q319 q807 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                let q817 := Oom.L (tally fun (i : f.D.ty × Bool) => q673)
                                                                                have q818 := Oom.fuse_cancel _ _ _ _ _ _ q816 q817 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q819 := Oom.fuse_both _ _ _ _ _ _ q818 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                                                                have q820 := Oom.fuse_neg _ _ _ _ _ _ q819 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q815
                                                                                have q821 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q817 (Oom.dot (Int.ofNat 1) q807 Oom.dotZ)))) _
                                                                                  (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) q820
                                                                                have q822 := Oom.fuse_cancel _ _ _ _ _ _ q383 q817 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q823 := Oom.fuse_both _ _ _ _ _ _ q822 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
                                                                                have q824 := Oom.fuse_pos _ _ _ _ _ _ q823 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q821)
                                                                                have q825 := Oom.fuse_left _ _ _ _ _ _ q319 q817 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                let q826 := Oom.L q663
                                                                                have q827 := Oom.fuse_cancel _ _ _ _ _ _ q825 q826 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q828 := Oom.fuse_both _ _ _ _ _ _ q827 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                                                                have q829 := Oom.fuse_neg _ _ _ _ _ _ q828 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q824
                                                                                have q830 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q826 (Oom.dot (Int.ofNat 1) q817 Oom.dotZ)))) _
                                                                                  (@Oom.Laws.L_leRow q663 _ (@Oom.eq_le q663 _ (@width_pi _ _ _ q189 (fun (q651 : f.D.ty × Bool) => q653)))) q829
                                                                                have q831 := Oom.fuse_cancel _ _ _ _ _ _ q383 q826 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q832 := Oom.fuse_both _ _ _ _ _ _ q831 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
                                                                                have q833 := Oom.fuse_pos _ _ _ _ _ _ q832 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q830)
                                                                                have q834 := Oom.fuse_left _ _ _ _ _ _ q319 q826 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q835 := Oom.fuse_cancel _ _ _ _ _ _ q834 q666 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q836 := Oom.fuse_both _ _ _ _ _ _ q835 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                                                                have q837 := Oom.fuse_neg _ _ _ _ _ _ q836 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q833
                                                                                have q838 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q666 (Oom.dot (Int.ofNat 1) q826 Oom.dotZ)))) _
                                                                                  (Oom.Laws.L_leRow _ _ q671) q837
                                                                                have q839 := Oom.fuse_cancel _ _ _ _ _ _ q547 q666 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q840 := Oom.fuse_both _ _ _ _ _ _ q839 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q841 := Oom.fuse_pos _ _ _ _ _ _ q840 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q258 (Oom.FM.Forward.toHolds _ _ q838)
                                                                                have q842 := Oom.fuse_left _ _ _ _ _ _ q424 q666 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q843 := Oom.fuse_cancel _ _ _ _ _ _ q842 q665 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q844 := Oom.fuse_both _ _ _ _ _ _ q843 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                                                                have q845 := Oom.fuse_neg _ _ _ _ _ _ q844 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q841
                                                                                have q846 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 3000000000000000004)
                                                                                have q847 := Oom.fuse_cancel _ _ _ _ _ _ q846 q21 (Int.negSucc 2) (Int.ofNat 1) rfl
                                                                                have q848 := Oom.fuse_both _ _ _ _ _ _ q847 Oom.dotU (Int.negSucc 3) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                                                have q849 := Oom.fuse_pos _ _ _ _ _ _ q848 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q66
                                                                                have q850 := Oom.fuse_cancel _ _ _ _ _ _ q172 q665 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q851 := Oom.fuse_both _ _ _ _ _ _ q850 Oom.dotU (Int.negSucc 0) (Int.ofNat 3) (Int.negSucc 3) rfl
                                                                                have q852 := Oom.fuse_neg _ _ _ _ _ _ q851 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q849
                                                                                have q853 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q669 q845 q852)
                                                                                have q854 := Oom.fuse_cancel _ _ _ _ _ _ q560 q665 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q855 := Oom.fuse_both _ _ _ _ _ _ q854 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
                                                                                have q856 := Oom.fuse_pos _ _ _ _ _ _ q855 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q853
                                                                                have q857 := Oom.fuse_left _ _ _ _ _ _ q172 q665 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                let q858 := @Oom.L (@Finset.sum (Vec t.k) ℕ _ (@Finset.univ (Vec t.k) (Fintype.ofFinite (Vec t.k))) (fun i => q663))
                                                                                have q859 := Oom.fuse_cancel _ _ _ _ _ _ q857 q858 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q860 := Oom.fuse_both _ _ _ _ _ _ q859 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                                                                have q861 := Oom.fuse_neg _ _ _ _ _ _ q860 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q856
                                                                                have q862 := @Oom.sum_bound (Vec t.k) (Fintype.ofFinite (Vec t.k)) (fun i => q663)
                                                                                have q863 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q858 (Oom.dot (Int.ofNat 1) q665 Oom.dotZ)))) _
                                                                                  (Oom.Laws.L_leRow _ _ q862) q861
                                                                                have q864 := Oom.fuse_cancel _ _ _ _ _ _ q560 q858 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q865 := Oom.fuse_both _ _ _ _ _ _ q864 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
                                                                                have q866 := Oom.fuse_pos _ _ _ _ _ _ q865 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q863)
                                                                                have q867 := Oom.fuse_left _ _ _ _ _ _ q172 q858 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                let q868 := Oom.L (tally fun (i : Vec t.k) => q663)
                                                                                have q869 := Oom.fuse_cancel _ _ _ _ _ _ q867 q868 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q870 := Oom.fuse_both _ _ _ _ _ _ q869 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                                                                have q871 := Oom.fuse_neg _ _ _ _ _ _ q870 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q866
                                                                                have q872 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q868 (Oom.dot (Int.ofNat 1) q858 Oom.dotZ)))) _
                                                                                  (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) q871
                                                                                have q873 := Oom.fuse_cancel _ _ _ _ _ _ q560 q868 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q874 := Oom.fuse_both _ _ _ _ _ _ q873 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
                                                                                have q875 := Oom.fuse_pos _ _ _ _ _ _ q874 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q872)
                                                                                have q876 := Oom.fuse_left _ _ _ _ _ _ q172 q868 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                let q877 := Oom.L q659
                                                                                have q878 := Oom.fuse_cancel _ _ _ _ _ _ q876 q877 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q879 := Oom.fuse_both _ _ _ _ _ _ q878 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                                                                have q880 := Oom.fuse_neg _ _ _ _ _ _ q879 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q875
                                                                                have q881 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q877 (Oom.dot (Int.ofNat 1) q868 Oom.dotZ)))) _
                                                                                  (@Oom.Laws.L_leRow q659 _ (@Oom.eq_le q659 _ (@width_pi _ _ _ q12 (fun (q650 : Vec t.k) => q654)))) q880
                                                                                have q882 := Oom.fuse_cancel _ _ _ _ _ _ q560 q877 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q883 := Oom.fuse_both _ _ _ _ _ _ q882 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
                                                                                have q884 := Oom.fuse_pos _ _ _ _ _ _ q883 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q881)
                                                                                have q885 := Oom.fuse_left _ _ _ _ _ _ q172 q877 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                let q886 := Oom.L (q659 + q660)
                                                                                have q887 := Oom.fuse_cancel _ _ _ _ _ _ q885 q886 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q888 := Oom.fuse_both _ _ _ _ _ _ q887 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                                                                have q889 := Oom.fuse_neg _ _ _ _ _ _ q888 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q884
                                                                                let q891 := Nat.card q3.ty
                                                                                let q892 := peak fun (i : q3.ty) => q673
                                                                                let q893 := Oom.L (q891 * q892)
                                                                                let q894 := Oom.L q892
                                                                                let q895 := Oom.dot (Int.ofNat 1) (Oom.L q891) Oom.dotZ
                                                                                have q898 := fun (q890 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q893 (Oom.dot (Int.ofNat 1) q894 q895))))
                                                                                  (q896 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q893 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q891 q892 _ rfl)
                                                                                  (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q893 _ _ _ (@Oom.Order.step _ _ _ q894 _ q895 rfl) rfl) q890) q896
                                                                                have q899 := Oom.fuse_left _ _ _ _ _ _ q319 (Oom.L q891) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q900 := Oom.fuse_left _ _ _ _ _ _ q899 q894 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q901 := Oom.fuse_cancel _ _ _ _ _ _ q900 q893 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q902 := Oom.fuse_both _ _ _ _ _ _ q901 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                                                have q903 := Oom.fuse_cancel _ _ _ _ _ _ q242 (Oom.L q891) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q904 := Oom.fuse_both _ _ _ _ _ _ q903 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q905 := Oom.fuse_neg _ _ _ _ _ _ q904 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q241
                                                                                have q906 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q891) q246))) _ (Oom.Laws.L_leRow _ _
                                                                                  (@edges c f t)) q905
                                                                                have q907 := Oom.fuse_cancel _ _ _ _ _ _ q33 (Oom.L q891) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q908 := Oom.fuse_both _ _ _ _ _ _ q907 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                have q909 := Oom.fuse_pos _ _ _ _ _ _ q908 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q906)
                                                                                have q911 := Oom.Laws.L_leRow _ _ (peak_le (fun (q910 : q3.ty) => Nat.le_refl q673))
                                                                                have q912 := Oom.fuse_cancel _ _ _ _ _ _ q789 q894 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q913 := Oom.fuse_both _ _ _ _ _ _ q912 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                                                have q914 := Oom.fuse_neg _ _ _ _ _ _ q913 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q788
                                                                                have q915 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q894 q793))) _ q911 q914
                                                                                have q916 := Oom.fuse_left _ _ _ _ _ _ q336 (Oom.L q891) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q917 := Oom.fuse_cancel _ _ _ _ _ _ q916 q894 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q918 := Oom.fuse_both _ _ _ _ _ _ q917 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q919 := Oom.fuse_pos _ _ _ _ _ _ q918 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q909 (Oom.FM.Forward.toHolds _ _ q915)
                                                                                have q920 := Oom.fuse_neg _ _ _ _ _ _ q902 rfl rfl rfl false false q919
                                                                                have q921 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 2000000000000000003)
                                                                                have q922 := Oom.fuse_cancel _ _ _ _ _ _ q921 q21 (Int.negSucc 1) (Int.ofNat 1) rfl
                                                                                have q923 := Oom.fuse_both _ _ _ _ _ _ q922 Oom.dotU (Int.negSucc 2) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                                                have q924 := Oom.fuse_pos _ _ _ _ _ _ q923 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q66
                                                                                have q925 := Oom.fuse_cancel _ _ _ _ _ _ q319 q893 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q926 := Oom.fuse_both _ _ _ _ _ _ q925 Oom.dotU (Int.negSucc 0) (Int.ofNat 2) (Int.negSucc 2) rfl
                                                                                have q927 := Oom.fuse_neg _ _ _ _ _ _ q926 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q924
                                                                                have q928 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q898 q920 q927)
                                                                                have q929 := Oom.fuse_cancel _ _ _ _ _ _ q383 q893 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q930 := Oom.fuse_both _ _ _ _ _ _ q929 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                                                                                have q931 := Oom.fuse_pos _ _ _ _ _ _ q930 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q928
                                                                                have q932 := Oom.fuse_left _ _ _ _ _ _ q319 q893 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q933 := @Finite.of_fintype q3.ty q3.fin
                                                                                let q934 := @Oom.L (@Finset.sum q3.ty ℕ _ (@Finset.univ q3.ty (Fintype.ofFinite q3.ty)) (fun i => q673))
                                                                                have q935 := Oom.fuse_cancel _ _ _ _ _ _ q932 q934 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q936 := Oom.fuse_both _ _ _ _ _ _ q935 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                                                have q937 := Oom.fuse_neg _ _ _ _ _ _ q936 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q931
                                                                                have q938 := @Oom.sum_bound q3.ty (Fintype.ofFinite q3.ty) (fun i => q673)
                                                                                have q939 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q934 (Oom.dot (Int.ofNat 1) q893 Oom.dotZ)))) _
                                                                                  (Oom.Laws.L_leRow _ _ q938) q937
                                                                                have q940 := Oom.fuse_cancel _ _ _ _ _ _ q383 q934 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q941 := Oom.fuse_both _ _ _ _ _ _ q940 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                                                                                have q942 := Oom.fuse_pos _ _ _ _ _ _ q941 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q939)
                                                                                have q943 := Oom.fuse_left _ _ _ _ _ _ q319 q934 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                let q944 := Oom.L (tally fun (i : q3.ty) => q673)
                                                                                have q945 := Oom.fuse_cancel _ _ _ _ _ _ q943 q944 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q946 := Oom.fuse_both _ _ _ _ _ _ q945 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                                                have q947 := Oom.fuse_neg _ _ _ _ _ _ q946 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q942
                                                                                have q948 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q944 (Oom.dot (Int.ofNat 1) q934 Oom.dotZ)))) _
                                                                                  (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) q947
                                                                                have q949 := Oom.fuse_cancel _ _ _ _ _ _ q383 q944 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q950 := Oom.fuse_both _ _ _ _ _ _ q949 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                                                                                have q951 := Oom.fuse_pos _ _ _ _ _ _ q950 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q948)
                                                                                have q952 := Oom.fuse_left _ _ _ _ _ _ q319 q944 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                let q953 := Oom.L q660
                                                                                have q954 := Oom.fuse_cancel _ _ _ _ _ _ q952 q953 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q955 := Oom.fuse_both _ _ _ _ _ _ q954 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                                                have q956 := Oom.fuse_neg _ _ _ _ _ _ q955 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q951
                                                                                have q957 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q953 (Oom.dot (Int.ofNat 1) q944 Oom.dotZ)))) _
                                                                                  (@Oom.Laws.L_leRow q660 _ (@Oom.eq_le q660 _ (@width_pi _ _ _ (@Finite.of_fintype q3.ty q3.fin) (fun (q656 : q3.ty) => q653)))) q956
                                                                                have q958 := Oom.fuse_cancel _ _ _ _ _ _ q407 q953 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q959 := Oom.fuse_both _ _ _ _ _ _ q958 Oom.dotU (Int.negSucc 2) (Int.ofNat 2) (Int.negSucc 0) rfl
                                                                                have q960 := Oom.fuse_pos _ _ _ _ _ _ q959 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q200 (Oom.FM.Forward.toHolds _ _ q957)
                                                                                have q961 := Oom.fuse_left _ _ _ _ _ _ q172 q953 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q962 := Oom.fuse_cancel _ _ _ _ _ _ q961 q886 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q963 := Oom.fuse_both _ _ _ _ _ _ q962 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                                                                have q964 := Oom.fuse_neg _ _ _ _ _ _ q963 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q960
                                                                                have q965 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q886 (Oom.dot (Int.ofNat 1) q877 Oom.dotZ))))
                                                                                  (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q886 (Oom.dot (Int.ofNat 1) q953 Oom.dotZ)))) _ (And.left q661) q889 q964
                                                                                have q966 := Oom.fuse_cancel _ _ _ _ _ _ q560 q886 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q967 := Oom.fuse_both _ _ _ _ _ _ q966 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
                                                                                have q968 := Oom.fuse_pos _ _ _ _ _ _ q967 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q965)
                                                                                have q969 := Oom.fuse_left _ _ _ _ _ _ q172 q886 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                let q970 := Oom.L (width ((Vec t.k → f.D.ty × Bool → Option t.D.ty × t.g.T.ty) × (q3.ty → Option t.D.ty × t.g.T.ty)))
                                                                                have q971 := Oom.fuse_cancel _ _ _ _ _ _ q969 q970 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q972 := Oom.fuse_both _ _ _ _ _ _ q971 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                                                                                have q973 := Oom.fuse_neg _ _ _ _ _ _ q972 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q968
                                                                                have q974 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q970 (Oom.dot
                                                                                  (Int.ofNat 1) q886 Oom.dotZ)))) _ q658 q973
                                                                                have q975 := Oom.fuse_cancel _ _ _ _ _ _ q560 q970 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q976 := Oom.fuse_both _ _ _ _ _ _ q975 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
                                                                                have q977 := Oom.fuse_pos _ _ _ _ _ _ q976 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q974)
                                                                                have q978 := Oom.fuse_left _ _ _ _ _ _ q172 q970 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                let q979 := Oom.L q637
                                                                                have q980 := Oom.fuse_cancel _ _ _ _ _ _ q978 q979 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q981 := Oom.fuse_both _ _ _ _ _ _ q980 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                                                                                have q982 := Oom.fuse_neg _ _ _ _ _ _ q981 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q977
                                                                                have q983 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q979 (Oom.dot (Int.ofNat 1) q970 Oom.dotZ)))) _
                                                                                  (@Oom.Laws.L_leRow q637 _ (@Oom.eq_le q637 _ (@Routes.bus_width _ _ _ _ _))) q982
                                                                                have q984 := Oom.fuse_cancel _ _ _ _ _ _ q560 q979 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q985 := Oom.fuse_both _ _ _ _ _ _ q984 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
                                                                                have q986 := Oom.fuse_pos _ _ _ _ _ _ q985 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q983)
                                                                                have q987 := Oom.fuse_left _ _ _ _ _ _ q172 q979 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q988 := Oom.fuse_cancel _ _ _ _ _ _ q987 q640 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q989 := Oom.fuse_both _ _ _ _ _ _ q988 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                                                                                have q990 := Oom.fuse_neg _ _ _ _ _ _ q989 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q986
                                                                                have q991 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q640 (Oom.dot
                                                                                  (Int.ofNat 1) q979 Oom.dotZ)))) _ q649 q990
                                                                                have q992 := Oom.fuse_left _ _ _ _ _ _ q560 (Oom.L (Nat.card Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q993 := Oom.fuse_cancel _ _ _ _ _ _ q992 q640 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q994 := Oom.fuse_both _ _ _ _ _ _ q993 Oom.dotU (Int.negSucc 4) (Int.ofNat 4) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                                have q995 := Oom.fuse_cancel _ _ _ _ _ _ q32 (Oom.L (Nat.card Bool)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q996 := Oom.fuse_both _ _ _ _ _ _ q995 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                                                have q997 := Oom.fuse_pos _ _ _ _ _ _ q996 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q469)
                                                                                have q998 := Oom.fuse_pos _ _ _ _ _ _ q994 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q997 (Oom.FM.Forward.toHolds _ _ q991)
                                                                                have q999 := Oom.fuse_neg _ _ _ _ _ _ q647 rfl rfl rfl false false q998
                                                                                have q1000 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 3)
                                                                                have q1001 := Oom.fuse_right _ _ _ _ _ _ q1000 q21 (Int.ofNat 3) (Int.negSucc 0) rfl
                                                                                have q1002 := Oom.fuse_cancel _ _ _ _ _ _ q1001 q639 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q1003 := Oom.fuse_both _ _ _ _ _ _ q1002 Oom.dotU (Int.negSucc 0) (Int.ofNat 5) (Int.negSucc 1) rfl
                                                                                have q1004 := Oom.fuse_neg _ _ _ _ _ _ q1003 rfl rfl rfl false false q478
                                                                                have q1005 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q643 q999 q1004)
                                                                                have q1006 := Oom.fuse_cancel _ _ _ _ _ _ q560 q639 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q1007 := Oom.fuse_both _ _ _ _ _ _ q1006 Oom.dotU (Int.negSucc 4) (Int.ofNat 5) (Int.ofNat 0) rfl
                                                                                have q1008 := Oom.fuse_pos _ _ _ _ _ _ q1007 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1005
                                                                                have q1009 := Oom.fuse_left _ _ _ _ _ _ q172 q639 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                let q1010 := @Oom.L (@Finset.sum Bool ℕ _ (@Finset.univ Bool (Fintype.ofFinite Bool)) (fun i => q637))
                                                                                have q1011 := Oom.fuse_cancel _ _ _ _ _ _ q1009 q1010 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q1012 := Oom.fuse_both _ _ _ _ _ _ q1011 Oom.dotU (Int.ofNat 0) (Int.ofNat 5) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
                                                                                have q1013 := Oom.fuse_neg _ _ _ _ _ _ q1012 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1008
                                                                                have q1014 := @Oom.sum_bound Bool (Fintype.ofFinite Bool) (fun i => q637)
                                                                                have q1015 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1010 (Oom.dot (Int.ofNat 1) q639 Oom.dotZ)))) _
                                                                                  (Oom.Laws.L_leRow _ _ q1014) q1013
                                                                                have q1016 := Oom.fuse_cancel _ _ _ _ _ _ q560 q1010 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q1017 := Oom.fuse_both _ _ _ _ _ _ q1016 Oom.dotU (Int.negSucc 4) (Int.ofNat 5) (Int.ofNat 0) rfl
                                                                                have q1018 := Oom.fuse_pos _ _ _ _ _ _ q1017 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero
                                                                                  (Oom.FM.Forward.toHolds _ _ q1015)
                                                                                have q1019 := Oom.fuse_left _ _ _ _ _ _ q172 q1010 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                let q1020 := Oom.L (tally fun (i : Bool) => q637)
                                                                                have q1021 := Oom.fuse_cancel _ _ _ _ _ _ q1019 q1020 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q1022 := Oom.fuse_both _ _ _ _ _ _ q1021 Oom.dotU (Int.ofNat 0) (Int.ofNat 5) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
                                                                                have q1023 := Oom.fuse_neg _ _ _ _ _ _ q1022 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1018
                                                                                have q1024 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1020 (Oom.dot (Int.ofNat 1) q1010 Oom.dotZ)))) _
                                                                                  (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) q1023
                                                                                have q1025 := Oom.fuse_cancel _ _ _ _ _ _ q560 q1020 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q1026 := Oom.fuse_both _ _ _ _ _ _ q1025 Oom.dotU (Int.negSucc 4) (Int.ofNat 5) (Int.ofNat 0) rfl
                                                                                have q1027 := Oom.fuse_pos _ _ _ _ _ _ q1026 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero
                                                                                  (Oom.FM.Forward.toHolds _ _ q1024)
                                                                                have q1028 := Oom.fuse_left _ _ _ _ _ _ q172 q1020 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                let q1029 := Oom.L q174
                                                                                have q1030 := Oom.fuse_cancel _ _ _ _ _ _ q1028 q1029 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q1031 := Oom.fuse_both _ _ _ _ _ _ q1030 Oom.dotU (Int.ofNat 0) (Int.ofNat 5) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
                                                                                have q1032 := Oom.fuse_neg _ _ _ _ _ _ q1031 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1027
                                                                                have q1033 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1029 (Oom.dot (Int.ofNat 1) q1020 Oom.dotZ)))) _
                                                                                  (@Oom.Laws.L_leRow q174 _ (@Oom.eq_le q174 _ (@width_pi Bool _ _ Bool.instFinite (fun (q6 : Bool) => q7)))) q1032
                                                                                have q1034 := Oom.fuse_cancel _ _ _ _ _ _ q560 q1029 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q1035 := Oom.fuse_both _ _ _ _ _ _ q1034 Oom.dotU (Int.negSucc 4) (Int.ofNat 5) (Int.ofNat 0) rfl
                                                                                have q1036 := Oom.fuse_pos _ _ _ _ _ _ q1035 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero
                                                                                  (Oom.FM.Forward.toHolds _ _ q1033)
                                                                                have q1037 := Oom.fuse_left _ _ _ _ _ _ q172 q1029 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q1038 := Oom.fuse_cancel _ _ _ _ _ _ q1037 q175 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q1039 := Oom.fuse_both _ _ _ _ _ _ q1038 Oom.dotU (Int.ofNat 1) (Int.ofNat 6) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
                                                                                have q1040 := Oom.fuse_neg _ _ _ _ _ _ q1039 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1036
                                                                                have q1041 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q175 (Oom.dot (Int.ofNat 1) q181 Oom.dotZ))))
                                                                                  (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q175 (Oom.dot (Int.ofNat 1) q1029 Oom.dotZ)))) _ (And.left
                                                                                  (@Oom.Laws.L_add_up q173 q174 _ rfl)) q635 q1040
                                                                                have q1042 := Oom.fuse_cancel _ _ _ _ _ _ q560 q175 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q1043 := Oom.fuse_both _ _ _ _ _ _ q1042 Oom.dotU (Int.negSucc 5) (Int.ofNat 6) (Int.ofNat 0) rfl
                                                                                have q1044 := Oom.fuse_pos _ _ _ _ _ _ q1043 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero
                                                                                  (Oom.FM.Forward.toHolds _ _ q1041)
                                                                                have q1045 := Oom.fuse_neg _ _ _ _ _ _ q178 rfl rfl rfl false false q1044
                                                                                have q1046 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q42 (Oom.dot (Int.ofNat 1) q175 Oom.dotZ)))) _
                                                                                  (@Oom.Laws.L_leRow q37 _ (@Oom.eq_le q37 _ (@width_prod _ _ _ _ q5 q8))) q1045
                                                                                have q1047 := Oom.fuse_pos _ _ _ _ _ _ q44 rfl rfl rfl true _ q171 (Oom.FM.Forward.toHolds _ _ q1046)
                                                                                let q1048 := Oom.L (q37 + q38)
                                                                                have q1049 := Oom.fuse_left _ _ _ _ _ _ q24 q42 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q1050 := Oom.fuse_cancel _ _ _ _ _ _ q1049 q1048 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1051 := Oom.fuse_both _ _ _ _ _ _ q1050 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1052 := Oom.fuse_neg _ _ _ _ _ _ q1051 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1047
                                                                                let q1054 := width (Fin q2 → Bool)
                                                                                let q1055 := Oom.L (q205 * peak fun (i : Vec t.k) => q1054)
                                                                                let q1056 := Oom.L (peak fun (i : Vec t.k) => q1054)
                                                                                have q1059 := fun (q1053 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1055 (Oom.dot (Int.ofNat 1) q1056 q207))))
                                                                                  (q1057 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1055 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q205 _ _ rfl)
                                                                                  (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1055 _ _ _ (@Oom.Order.step _ _ _ q1056 _ q207 rfl) rfl) q1053) q1057
                                                                                have q1060 := Oom.fuse_left _ _ _ _ _ _ q24 (Oom.L q205) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q1061 := Oom.fuse_left _ _ _ _ _ _ q1060 q1056 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                                have q1062 := Oom.fuse_cancel _ _ _ _ _ _ q1061 q1055 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1063 := Oom.fuse_both _ _ _ _ _ _ q1062 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1064 := Oom.fuse_cancel _ _ _ _ _ _ q215 q23 (Int.negSucc 20) (Int.ofNat 21) rfl
                                                                                have q1065 := Oom.fuse_left _ _ _ _ _ _ q1064 (Oom.L q205) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q1066 := Oom.fuse_cancel _ _ _ _ _ _ q1065 q1056 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1067 := Oom.fuse_both _ _ _ _ _ _ q1066 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1069 := peak_le (fun (q1068 : Vec t.k) => Nat.le_refl q1054)
                                                                                have q1070 := Oom.fuse_right _ _ _ _ _ _ q20 q23 (Int.ofNat 21) (Int.negSucc 20) rfl
                                                                                have q1071 := Oom.fuse_left _ _ _ _ _ _ q1070 (Oom.L q1054) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q1072 := Oom.fuse_cancel _ _ _ _ _ _ q1071 q1056 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q1073 := Oom.fuse_both _ _ _ _ _ _ q1072 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1074 := @width_pi _ _ _ (@Finite.of_fintype (Fin q2) (Fin.fintype q2)) (fun (q14 : Fin q2) => instFinitePinBool)
                                                                                have q1075 := @Finite.of_fintype (Fin q2) (Fin.fintype q2)
                                                                                have q1076 := @Eq.refl ℕ (@Finset.sum (Fin q2) ℕ _ (@Finset.univ (Fin q2) (Fintype.ofFinite (Fin q2))) (fun i => width Bool))
                                                                                have q1077 := Oom.eq_le (tally fun (i : Fin q2) => width Bool) _ q1076
                                                                                let q1079 := Oom.L (Nat.card (Fin q2) * peak fun (i : Fin q2) => width Bool)
                                                                                have q1082 := fun (q1078 : Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) q1079 (Oom.dot (Int.ofNat (nat_lit 1))
                                                                                  (Oom.L (peak fun (i : Fin q2) => width Bool)) (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L (Nat.card (Fin q2))) Oom.dotZ))))) (q1080 : Oom.Miss false (Oom.dot
                                                                                  (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1079 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _
                                                                                  (@Oom.Order.ins _ q1079 _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q1078) q1080
                                                                                have q1083 := Oom.fuse_left _ _ _ _ _ _ q1070 (Oom.L (Nat.card (Fin q2))) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q1084 := Oom.fuse_left _ _ _ _ _ _ q1083 (Oom.L (peak fun (i : Fin q2) => width Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q1085 := Oom.fuse_cancel _ _ _ _ _ _ q1084 q1079 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1086 := Oom.fuse_both _ _ _ _ _ _ q1085 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1087 := Oom.fuse_left _ _ _ _ _ _ q32 q23 (Int.negSucc 20) (Int.negSucc 20) rfl
                                                                                have q1088 := Oom.fuse_left _ _ _ _ _ _ q1087 (Oom.L (Nat.card (Fin q2))) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q1089 := Oom.fuse_cancel _ _ _ _ _ _ q1088 (Oom.L (peak fun (i : Fin q2) => width Bool)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q1090 := Oom.fuse_both _ _ _ _ _ _ q1089 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1091 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin q2))
                                                                                let q1093 := Oom.L (f.progress * c.p ^ 20)
                                                                                let q1094 := Oom.L (c.p ^ 20)
                                                                                have q1097 := fun (q1092 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1093 (Oom.dot (Int.ofNat 1) q1094 (Oom.dot (Int.ofNat 1)
                                                                                  (Oom.L f.progress) Oom.dotZ))))) (q1095 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1093 Oom.dotZ))) => And.left
                                                                                  (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1093 _ _ _ (@Oom.Order.step _ _ _ q1094 _ _ rfl) rfl) q1092) q1095
                                                                                have q1098 := Oom.fuse_left _ _ _ _ _ _ q1070 (Oom.L f.progress) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q1099 := Oom.fuse_left _ _ _ _ _ _ q1098 q1094 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q1100 := Oom.fuse_cancel _ _ _ _ _ _ q1099 q1093 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1101 := Oom.fuse_both _ _ _ _ _ _ q1100 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1102 := Oom.fuse_both _ _ _ _ _ _ q32 q23 (Int.negSucc 20) (Int.ofNat 20) (Int.negSucc 0) rfl
                                                                                have q1103 := Oom.fuse_left _ _ _ _ _ _ q1102 (Oom.L f.progress) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q1104 := Oom.fuse_cancel _ _ _ _ _ _ q1103 q1094 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q1105 := Oom.fuse_both _ _ _ _ _ _ q1104 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1106 := Oom.fuse_right _ _ _ _ _ _ q20 q23 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                let q1107 := Oom.L c.p
                                                                                have q1108 := Oom.fuse_left _ _ _ _ _ _ q1106 q1107 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q1109 := Oom.fuse_cancel _ _ _ _ _ _ q1108 (Oom.L f.progress) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q1110 := Oom.fuse_both _ _ _ _ _ _ q1109 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1111 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.p_eq c))
                                                                                have q1112 := Oom.fuse_cancel _ _ _ _ _ _ q32 q23 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                let q1113 := 2 ^ c.dp
                                                                                have q1114 := Oom.fuse_cancel _ _ _ _ _ _ q1112 (Oom.L q1113) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q1115 := Oom.fuse_both _ _ _ _ _ _ q1114 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                have q1116 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q1113) (Oom.dot (Int.ofNat 1) q23 Oom.dotZ)))
                                                                                  (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ q1113))
                                                                                have q1117 := Oom.fuse_pos _ _ _ _ _ _ q1115 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1116
                                                                                have q1118 := Oom.fuse_left _ _ _ _ _ _ q1106 (Oom.L q1113) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q1119 := Oom.fuse_cancel _ _ _ _ _ _ q1118 q1107 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q1120 := Oom.fuse_both _ _ _ _ _ _ q1119 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1121 := Oom.fuse_neg _ _ _ _ _ _ q1120 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1117
                                                                                have q1122 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1107 (Oom.dot (Int.ofNat 1)
                                                                                  (Oom.L q1113) Oom.dotZ)))) _ q1111 q1121
                                                                                have q1123 := Oom.fuse_cancel _ _ _ _ _ _ q1112 q1107 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q1124 := Oom.fuse_both _ _ _ _ _ _ q1123 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                have q1125 := Oom.fuse_pos _ _ _ _ _ _ q1124 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero
                                                                                  (Oom.FM.Forward.toHolds _ _ q1122)
                                                                                have q1126 := Oom.fuse_neg _ _ _ _ _ _ q1110 rfl rfl rfl false false q1125
                                                                                have q1127 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L f.progress) (Oom.dot
                                                                                  (Int.ofNat 1) q1107 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (@Format.early c f)) q1126
                                                                                have q1128 := Oom.fuse_cancel _ _ _ _ _ _ q1112 (Oom.L f.progress) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q1129 := Oom.fuse_both _ _ _ _ _ _ q1128 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                have q1130 := Oom.fuse_pos _ _ _ _ _ _ q1129 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero
                                                                                  (Oom.FM.Forward.toHolds _ _ q1127)
                                                                                have q1131 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.p ^ 20 :)) _ (@Eq.refl ℕ 20) (@Eq.refl Bool true)
                                                                                have q1132 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 20)
                                                                                have q1133 := Oom.fuse_right _ _ _ _ _ _ q1132 q23 (Int.ofNat 20) (Int.negSucc 0) rfl
                                                                                have q1134 := Oom.fuse_left _ _ _ _ _ _ q1133 q1107 (Int.ofNat 20) (Int.ofNat 1) rfl
                                                                                have q1135 := Oom.fuse_cancel _ _ _ _ _ _ q1134 q1094 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q1136 := Oom.fuse_both _ _ _ _ _ _ q1135 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                have q1137 := Oom.fuse_neg _ _ _ _ _ _ q1136 rfl rfl rfl false false q1125
                                                                                have q1138 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 20) (Int.ofNat 1)
                                                                                have q1139 := Oom.fuse_right _ _ _ _ _ _ q1138 (Oom.V c.dS) (Int.negSucc 999999999999999999999999999999999999)
                                                                                  (Int.negSucc 19999999999999999999999999999999999999) rfl
                                                                                have q1140 := Oom.fuse_cancel _ _ _ _ _ _ q1139 q23 (Int.negSucc 19) (Int.ofNat 1) rfl
                                                                                have q1141 := Oom.fuse_both _ _ _ _ _ _ q1140 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                                have q1142 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 20000000000000000000000000000000000000) (Int.ofNat 1)
                                                                                have q1143 := Oom.fuse_right _ _ _ _ _ _ q1142 q21 (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                                                  (Int.negSucc 19999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                                                                                have q1144 := Oom.fuse_cancel _ _ _ _ _ _ q1143 (Oom.V c.dS) (Int.negSucc 19999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1145 := Oom.fuse_both _ _ _ _ _ _ q1144 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                                have q1146 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                                  (Int.ofNat 20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                                                have q1147 := Oom.fuse_cancel _ _ _ _ _ _ q1146 q21 (Int.negSucc 19999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                                  (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1148 := @Eq.refl ℤ (Int.negSucc 20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                                have q1149 := Oom.fuse_both _ _ _ _ _ _ q1147 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1148
                                                                                have q1150 := Oom.fuse_pos _ _ _ _ _ _ q1149 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q66
                                                                                have q1151 := Oom.fuse_pos _ _ _ _ _ _ q1145 rfl rfl rfl true _ q1150 q132
                                                                                have q1152 := Oom.fuse_pos _ _ _ _ _ _ q1141 rfl rfl rfl true _ q1151 q170
                                                                                have q1153 := Oom.fuse_right _ _ _ _ _ _ q20 q23 (Int.ofNat 20) (Int.negSucc 19) rfl
                                                                                have q1154 := Oom.fuse_cancel _ _ _ _ _ _ q1153 q1094 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q1155 := Oom.fuse_both _ _ _ _ _ _ q1154 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                                have q1156 := Oom.fuse_neg _ _ _ _ _ _ q1155 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1152
                                                                                have q1157 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1094 (Oom.dot (Int.ofNat 20) q1107 Oom.dotZ))))
                                                                                  (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1094 Oom.dotZ))) _ q1131 q1137 q1156
                                                                                have q1158 := Oom.fuse_pos _ _ _ _ _ _ q1105 rfl rfl rfl true _ q1130 (Oom.FM.Forward.toHolds _ _ q1157)
                                                                                have q1159 := Oom.fuse_neg _ _ _ _ _ _ q1101 rfl rfl rfl false false q1158
                                                                                have q1160 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 21) (Int.ofNat 1)
                                                                                have q1161 := Oom.fuse_right _ _ _ _ _ _ q1160 (Oom.V c.dS) (Int.negSucc 999999999999999999999999999999999999)
                                                                                  (Int.negSucc 20999999999999999999999999999999999999) rfl
                                                                                have q1162 := Oom.fuse_cancel _ _ _ _ _ _ q1161 q23 (Int.negSucc 20) (Int.ofNat 1) rfl
                                                                                have q1163 := Oom.fuse_both _ _ _ _ _ _ q1162 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                                have q1164 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 21000000000000000000000000000000000000) (Int.ofNat 1)
                                                                                have q1165 := Oom.fuse_right _ _ _ _ _ _ q1164 q21 (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                                                  (Int.negSucc 20999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                                                                                have q1166 := Oom.fuse_cancel _ _ _ _ _ _ q1165 (Oom.V c.dS) (Int.negSucc 20999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1167 := Oom.fuse_both _ _ _ _ _ _ q1166 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                                have q1168 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 21000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                                  (Int.ofNat 21000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                                                have q1169 := Oom.fuse_cancel _ _ _ _ _ _ q1168 q21 (Int.negSucc 20999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                                  (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1170 := @Eq.refl ℤ (Int.negSucc 21000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                                have q1171 := Oom.fuse_both _ _ _ _ _ _ q1169 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1170
                                                                                have q1172 := Oom.fuse_pos _ _ _ _ _ _ q1171 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q66
                                                                                have q1173 := Oom.fuse_pos _ _ _ _ _ _ q1167 rfl rfl rfl true _ q1172 q132
                                                                                have q1174 := Oom.fuse_pos _ _ _ _ _ _ q1163 rfl rfl rfl true _ q1173 q170
                                                                                have q1175 := Oom.fuse_cancel _ _ _ _ _ _ q1070 q1093 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q1176 := Oom.fuse_both _ _ _ _ _ _ q1175 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                                have q1177 := Oom.fuse_neg _ _ _ _ _ _ q1176 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1174
                                                                                have q1178 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1097 q1159 q1177)
                                                                                have q1179 := Oom.fuse_cancel _ _ _ _ _ _ q32 q23 (Int.negSucc 20) (Int.ofNat 21) rfl
                                                                                have q1180 := Oom.fuse_cancel _ _ _ _ _ _ q1179 q1093 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q1181 := Oom.fuse_both _ _ _ _ _ _ q1180 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                have q1182 := Oom.fuse_pos _ _ _ _ _ _ q1181 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1178
                                                                                have q1183 := Oom.fuse_left _ _ _ _ _ _ q1070 q1093 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q1184 := Oom.fuse_cancel _ _ _ _ _ _ q1183 (Oom.L q2) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q1185 := Oom.fuse_both _ _ _ _ _ _ q1184 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1186 := Oom.fuse_neg _ _ _ _ _ _ q1185 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1182
                                                                                have q1187 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q2) (Oom.dot
                                                                                  (Int.ofNat 1) q1093 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q2 _ (@Oom.eq_le q2 _ rfl)) q1186
                                                                                have q1188 := Oom.fuse_cancel _ _ _ _ _ _ q1179 (Oom.L q2) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q1189 := Oom.fuse_both _ _ _ _ _ _ q1188 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                have q1190 := Oom.fuse_pos _ _ _ _ _ _ q1189 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero
                                                                                  (Oom.FM.Forward.toHolds _ _ q1187)
                                                                                have q1191 := Oom.fuse_left _ _ _ _ _ _ q1070 (Oom.L q2) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q1192 := Oom.fuse_cancel _ _ _ _ _ _ q1191 (Oom.L (Nat.card (Fin q2))) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q1193 := Oom.fuse_both _ _ _ _ _ _ q1192 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1194 := Oom.fuse_neg _ _ _ _ _ _ q1193 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1190
                                                                                have q1195 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card (Fin q2))) (Oom.dot (Int.ofNat 1)
                                                                                  (Oom.L q2) Oom.dotZ)))) _ q1091 q1194
                                                                                have q1196 := Oom.fuse_cancel _ _ _ _ _ _ q1179 (Oom.L (Nat.card (Fin q2))) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q1197 := Oom.fuse_both _ _ _ _ _ _ q1196 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                have q1198 := Oom.fuse_pos _ _ _ _ _ _ q1197 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero
                                                                                  (Oom.FM.Forward.toHolds _ _ q1195)
                                                                                have q1200 := peak_le (fun (q1199 : Fin q2) => Nat.le_refl (width Bool))
                                                                                have q1201 := Oom.fuse_cancel _ _ _ _ _ _ q272 (Oom.L (peak fun (i : Fin q2) => width Bool)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q1202 := Oom.fuse_both _ _ _ _ _ _ q1201 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                have q1203 := Oom.fuse_neg _ _ _ _ _ _ q1202 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q271
                                                                                have q1204 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) (Oom.L (peak fun (i : Fin q2) =>
                                                                                  width Bool)) (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L (width Bool)) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q1200) q1203
                                                                                have q1205 := Oom.fuse_pos _ _ _ _ _ _ q1090 rfl rfl rfl true _ q1198 (Oom.FM.Forward.toHolds _ _ q1204)
                                                                                have q1206 := Oom.fuse_neg _ _ _ _ _ _ q1086 rfl rfl rfl false false q1205
                                                                                have q1207 := Oom.FM.Forward.lift2 _ _ _ q1082 q1206 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q1070 q1079 _ _
                                                                                  (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1174)
                                                                                have q1208 := Oom.fuse_cancel _ _ _ _ _ _ q1179 q1079 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q1209 := Oom.fuse_both _ _ _ _ _ _ q1208 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                have q1210 := Oom.fuse_pos _ _ _ _ _ _ q1209 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero
                                                                                  (Oom.FM.Forward.toHolds _ _ q1207)
                                                                                have q1211 := Oom.fuse_left _ _ _ _ _ _ q1070 q1079 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q1212 := Oom.fuse_cancel _ _ _ _ _ _ q1211 (@Oom.L (@Finset.sum (Fin q2) ℕ _ (@Finset.univ (Fin q2) (Fintype.ofFinite (Fin q2))) (fun i => width Bool)))
                                                                                  (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q1213 := Oom.fuse_both _ _ _ _ _ _ q1212 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1214 := Oom.fuse_neg _ _ _ _ _ _ q1213 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1210
                                                                                have q1215 := @Oom.sum_bound (Fin q2) (Fintype.ofFinite (Fin q2)) (fun i => width Bool)
                                                                                have q1216 := Oom.FM.Forward.lift1 (@Oom.Miss false (@Oom.dot (Int.ofNat 0) Oom.dotU (@Oom.dot (Int.negSucc 0) (@Oom.L (@Finset.sum (Fin q2) ℕ _ (@Finset.univ
                                                                                  (Fin q2) (Fintype.ofFinite (Fin q2))) (fun i => width Bool))) (Oom.dot (Int.ofNat 1) q1079 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q1215) q1214
                                                                                have q1217 := Oom.fuse_cancel _ _ _ _ _ _ q1179 (@Oom.L (@Finset.sum (Fin q2) ℕ _ (@Finset.univ (Fin q2) (Fintype.ofFinite (Fin q2))) (fun i => width Bool)))
                                                                                  (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q1218 := Oom.fuse_both _ _ _ _ _ _ q1217 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                have q1219 := Oom.fuse_pos _ _ _ _ _ _ q1218 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero
                                                                                  (Oom.FM.Forward.toHolds _ _ q1216)
                                                                                have q1220 := Oom.fuse_left _ _ _ _ _ _ q1070 (@Oom.L (@Finset.sum (Fin q2) ℕ _ (@Finset.univ (Fin q2) (Fintype.ofFinite (Fin q2))) (fun i => width Bool)))
                                                                                  (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q1221 := Oom.fuse_cancel _ _ _ _ _ _ q1220 (Oom.L (tally fun (i : Fin q2) => width Bool)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q1222 := Oom.fuse_both _ _ _ _ _ _ q1221 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1223 := Oom.fuse_neg _ _ _ _ _ _ q1222 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1219
                                                                                have q1224 := Oom.FM.Forward.lift1 (@Oom.Miss false (@Oom.dot (Int.ofNat 0) Oom.dotU (@Oom.dot (Int.negSucc 0) (Oom.L (tally fun (i : Fin q2) => width Bool))
                                                                                  (@Oom.dot (Int.ofNat 1) (@Oom.L (@Finset.sum (Fin q2) ℕ _ (@Finset.univ (Fin q2) (Fintype.ofFinite (Fin q2))) (fun i => width Bool))) Oom.dotZ)))) _
                                                                                  (Oom.Laws.L_leRow _ _ q1077) q1223
                                                                                have q1225 := Oom.fuse_cancel _ _ _ _ _ _ q1179 (Oom.L (tally fun (i : Fin q2) => width Bool)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q1226 := Oom.fuse_both _ _ _ _ _ _ q1225 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                have q1227 := Oom.fuse_pos _ _ _ _ _ _ q1226 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero
                                                                                  (Oom.FM.Forward.toHolds _ _ q1224)
                                                                                have q1228 := Oom.fuse_left _ _ _ _ _ _ q1070 (Oom.L (tally fun (i : Fin q2) => width Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q1229 := Oom.fuse_cancel _ _ _ _ _ _ q1228 (Oom.L q1054) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q1230 := Oom.fuse_both _ _ _ _ _ _ q1229 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1231 := Oom.fuse_neg _ _ _ _ _ _ q1230 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1227
                                                                                have q1232 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) (Oom.L q1054) (Oom.dot
                                                                                  (Int.ofNat (nat_lit 1)) (Oom.L (tally fun (i : Fin q2) => width Bool)) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q1074)) q1231
                                                                                have q1233 := Oom.fuse_cancel _ _ _ _ _ _ q1179 (Oom.L q1054) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q1234 := Oom.fuse_both _ _ _ _ _ _ q1233 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                have q1235 := Oom.fuse_pos _ _ _ _ _ _ q1234 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero
                                                                                  (Oom.FM.Forward.toHolds _ _ q1232)
                                                                                have q1236 := Oom.fuse_neg _ _ _ _ _ _ q1073 rfl rfl rfl false false q1235
                                                                                have q1237 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1056 (Oom.dot (Int.ofNat 1)
                                                                                  (Oom.L q1054) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q1069) q1236
                                                                                have q1238 := Oom.fuse_pos _ _ _ _ _ _ q1067 rfl rfl rfl true _ q258 (Oom.FM.Forward.toHolds _ _ q1237)
                                                                                have q1239 := Oom.fuse_neg _ _ _ _ _ _ q1063 rfl rfl rfl false false q1238
                                                                                have q1240 := Oom.fuse_left _ _ _ _ _ _ q1160 q21 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q1241 := Oom.fuse_right _ _ _ _ _ _ q1240 (Oom.V c.dS) (Int.negSucc 999999999999999999999999999999999999)
                                                                                  (Int.negSucc 20999999999999999999999999999999999999) rfl
                                                                                have q1242 := Oom.fuse_cancel _ _ _ _ _ _ q1241 q23 (Int.negSucc 20) (Int.ofNat 1) rfl
                                                                                have q1243 := Oom.fuse_both _ _ _ _ _ _ q1242 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                                have q1244 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 21000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                                                  (Int.ofNat 21000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000001)
                                                                                have q1245 := Oom.fuse_cancel _ _ _ _ _ _ q1244 q21 (Int.negSucc 21000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                                  (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1246 := @Eq.refl ℤ (Int.negSucc 21000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000)
                                                                                have q1247 := Oom.fuse_both _ _ _ _ _ _ q1245 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1246
                                                                                have q1248 := Oom.fuse_pos _ _ _ _ _ _ q1247 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q66
                                                                                have q1249 := Oom.fuse_both _ _ _ _ _ _ q1164 q21 (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                                                  (Int.negSucc 21000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) rfl
                                                                                have q1250 := Oom.fuse_cancel _ _ _ _ _ _ q1249 (Oom.V c.dS) (Int.negSucc 20999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1251 := Oom.fuse_both _ _ _ _ _ _ q1250 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                                have q1252 := Oom.fuse_pos _ _ _ _ _ _ q1251 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1248 q132
                                                                                have q1253 := Oom.fuse_pos _ _ _ _ _ _ q1243 rfl rfl rfl true _ q1252 q170
                                                                                have q1254 := Oom.fuse_cancel _ _ _ _ _ _ q24 q1055 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q1255 := Oom.fuse_both _ _ _ _ _ _ q1254 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                                have q1256 := Oom.fuse_neg _ _ _ _ _ _ q1255 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1253
                                                                                have q1257 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1059 q1239 q1256)
                                                                                have q1258 := Oom.fuse_cancel _ _ _ _ _ _ q34 q1055 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q1259 := Oom.fuse_both _ _ _ _ _ _ q1258 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1260 := Oom.fuse_pos _ _ _ _ _ _ q1259 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1257
                                                                                let q1261 := @Oom.L (@Finset.sum (Vec t.k) ℕ _ (@Finset.univ (Vec t.k) (Fintype.ofFinite (Vec t.k))) (fun i => q1054))
                                                                                have q1262 := Oom.fuse_left _ _ _ _ _ _ q24 q1055 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q1263 := Oom.fuse_cancel _ _ _ _ _ _ q1262 q1261 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1264 := Oom.fuse_both _ _ _ _ _ _ q1263 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1265 := Oom.fuse_neg _ _ _ _ _ _ q1264 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1260
                                                                                have q1266 := @Oom.sum_bound (Vec t.k) (Fintype.ofFinite (Vec t.k)) (fun i => q1054)
                                                                                have q1267 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1261 (Oom.dot (Int.ofNat 1) q1055 Oom.dotZ)))) _
                                                                                  (Oom.Laws.L_leRow _ _ q1266) q1265
                                                                                have q1268 := Oom.fuse_cancel _ _ _ _ _ _ q34 q1261 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q1269 := Oom.fuse_both _ _ _ _ _ _ q1268 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1270 := Oom.fuse_pos _ _ _ _ _ _ q1269 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero
                                                                                  (Oom.FM.Forward.toHolds _ _ q1267)
                                                                                let q1271 := Oom.L (tally fun (i : Vec t.k) => q1054)
                                                                                have q1272 := Oom.fuse_left _ _ _ _ _ _ q24 q1261 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q1273 := Oom.fuse_cancel _ _ _ _ _ _ q1272 q1271 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1274 := Oom.fuse_both _ _ _ _ _ _ q1273 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1275 := Oom.fuse_neg _ _ _ _ _ _ q1274 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1270
                                                                                have q1276 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1271 (Oom.dot (Int.ofNat 1) q1261 Oom.dotZ)))) _
                                                                                  (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) q1275
                                                                                have q1277 := Oom.fuse_cancel _ _ _ _ _ _ q34 q1271 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q1278 := Oom.fuse_both _ _ _ _ _ _ q1277 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1279 := Oom.fuse_pos _ _ _ _ _ _ q1278 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero
                                                                                  (Oom.FM.Forward.toHolds _ _ q1276)
                                                                                let q1280 := Oom.L q38
                                                                                have q1281 := Oom.fuse_left _ _ _ _ _ _ q24 q1271 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q1282 := Oom.fuse_cancel _ _ _ _ _ _ q1281 q1280 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1283 := Oom.fuse_both _ _ _ _ _ _ q1282 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1284 := Oom.fuse_neg _ _ _ _ _ _ q1283 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1279
                                                                                have q1285 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1280 (Oom.dot (Int.ofNat 1) q1271 Oom.dotZ)))) _
                                                                                  (@Oom.Laws.L_leRow q38 _ (@Oom.eq_le q38 _ (@width_pi _ _ _ q12 (fun (q13 : Vec t.k) => q15)))) q1284
                                                                                have q1286 := Oom.fuse_cancel _ _ _ _ _ _ q34 q1280 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q1287 := Oom.fuse_both _ _ _ _ _ _ q1286 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1288 := Oom.fuse_pos _ _ _ _ _ _ q1287 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero
                                                                                  (Oom.FM.Forward.toHolds _ _ q1285)
                                                                                have q1289 := Oom.fuse_left _ _ _ _ _ _ q24 q1280 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q1290 := Oom.fuse_cancel _ _ _ _ _ _ q1289 q1048 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1291 := Oom.fuse_both _ _ _ _ _ _ q1290 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1292 := Oom.fuse_neg _ _ _ _ _ _ q1291 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1288
                                                                                have q1293 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1048 (Oom.dot (Int.ofNat 1) q42 Oom.dotZ))))
                                                                                  (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1048 (Oom.dot (Int.ofNat 1) q1280 Oom.dotZ)))) _ q39 q1052 q1292
                                                                                have q1294 := Oom.fuse_cancel _ _ _ _ _ _ q34 q1048 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q1295 := Oom.fuse_both _ _ _ _ _ _ q1294 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1296 := Oom.fuse_pos _ _ _ _ _ _ q1295 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero
                                                                                  (Oom.FM.Forward.toHolds _ _ q1293)
                                                                                let q1297 := Oom.L q25
                                                                                have q1298 := Oom.fuse_left _ _ _ _ _ _ q24 q1048 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q1299 := Oom.fuse_cancel _ _ _ _ _ _ q1298 q1297 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1300 := Oom.fuse_both _ _ _ _ _ _ q1299 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                                have q1301 := Oom.fuse_neg _ _ _ _ _ _ q1300 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1296
                                                                                have q1302 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1297 (Oom.dot (Int.ofNat 1) q1048 Oom.dotZ)))) _
                                                                                  (@Oom.Laws.L_leRow q25 _ (@Oom.eq_le q25 _ (@width_prod _ _ _ _ (@instFinitePinProd _ _ _ _ q5 q8) q16))) q1301
                                                                                have q1303 := Oom.fuse_cancel _ _ _ _ _ _ q34 q1297 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q1304 := Oom.fuse_both _ _ _ _ _ _ q1303 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1305 := Oom.fuse_pos _ _ _ _ _ _ q1304 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero
                                                                                  (Oom.FM.Forward.toHolds _ _ q1302)
                                                                                have q1306 := Oom.fuse_left _ _ _ _ _ _ q24 q1297 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q1307 := Oom.fuse_cancel _ _ _ _ _ _ q1306 q27 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1308 := Oom.fuse_both _ _ _ _ _ _ q1307 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                                have q1309 := Oom.fuse_neg _ _ _ _ _ _ q1308 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1305
                                                                                let q1310 := Oom.L q26
                                                                                have q1311 := Oom.fuse_both _ _ _ _ _ _ q32 q21 (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 1) rfl
                                                                                have q1312 := Oom.fuse_right _ _ _ _ _ _ q1311 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q1313 := Oom.fuse_left _ _ _ _ _ _ q1312 q23 (Int.negSucc 20) (Int.negSucc 20) rfl
                                                                                have q1314 := Oom.fuse_cancel _ _ _ _ _ _ q1313 q1310 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1315 := Oom.fuse_both _ _ _ _ _ _ q1314 Oom.dotU (Int.negSucc 0) (Int.ofNat 14) (Int.ofNat 13) rfl
                                                                                have q1316 := Oom.fuse_left _ _ _ _ _ _ q1160 q21 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q1317 := Oom.fuse_both _ _ _ _ _ _ q1316 (Oom.V c.dS) (Int.ofNat 1) (Int.negSucc 999999999999999999999999999999999999)
                                                                                  (Int.negSucc 20999999999999999999999999999999999998) rfl
                                                                                have q1318 := Oom.fuse_cancel _ _ _ _ _ _ q1317 q23 (Int.negSucc 20) (Int.ofNat 1) rfl
                                                                                have q1319 := Oom.fuse_both _ _ _ _ _ _ q1318 Oom.dotU (Int.ofNat 13) (Int.ofNat 0) (Int.ofNat 13) (@Eq.refl ℤ (Int.ofNat 13))
                                                                                have q1320 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 20999999999999999999999999999999999999) (Int.ofNat 1)
                                                                                have q1321 := Oom.fuse_both _ _ _ _ _ _ q1320 q21 (Int.ofNat 1) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                                                  (Int.negSucc 20999999999999999999999999999999999998999999999999999999999999999999999999999999999999999998) rfl
                                                                                have q1322 := Oom.fuse_cancel _ _ _ _ _ _ q1321 (Oom.V c.dS) (Int.negSucc 20999999999999999999999999999999999998) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1323 := Oom.fuse_both _ _ _ _ _ _ q1322 Oom.dotU (Int.ofNat 13) (Int.ofNat 0) (Int.ofNat 13) (@Eq.refl ℤ (Int.ofNat 13))
                                                                                have q1324 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 20999999999999999999999999999999999998999999999999999999999999999999999999999999999999999999)
                                                                                  (Int.ofNat 20999999999999999999999999999999999998999999999999999999999999999999999999999999999999999998999999999999999987)
                                                                                have q1325 := Oom.fuse_cancel _ _ _ _ _ _ q1324 q21 (Int.negSucc 20999999999999999999999999999999999998999999999999999999999999999999999999999999999999999998)
                                                                                  (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1326 := @Eq.refl ℤ (Int.negSucc 20999999999999999999999999999999999998999999999999999999999999999999999999999999999999999998999999999999999986)
                                                                                have q1327 := Oom.fuse_both _ _ _ _ _ _ q1325 Oom.dotU (Int.ofNat 13) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1326
                                                                                have q1328 := Oom.fuse_pos _ _ _ _ _ _ q1327 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q66
                                                                                have q1329 := Oom.fuse_pos _ _ _ _ _ _ q1323 rfl rfl rfl true _ q1328 q132
                                                                                have q1330 := Oom.fuse_pos _ _ _ _ _ _ q1319 rfl rfl rfl true _ q1329 q170
                                                                                have q1331 := Oom.fuse_right _ _ _ _ _ _ q319 (Oom.V c.dS) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                let q1332 := cap c + 1
                                                                                let q1333 := Oom.L (width (((q3.ty → Fin q1332) × Signed (cap c)) × Fin q1332 × Fin q1332))
                                                                                have q1334 := Oom.fuse_left _ _ _ _ _ _ q1331 q1333 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q1335 := Oom.fuse_cancel _ _ _ _ _ _ q1334 q1310 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1336 := Oom.fuse_both _ _ _ _ _ _ q1335 Oom.dotU (Int.ofNat 0) (Int.ofNat 14) (Int.negSucc 13) (@Eq.refl ℤ (Int.negSucc 13))
                                                                                have q1338 := @instFinitePinForall _ _ _ q933 (fun (q1337 : q3.ty) => @instFinitePinFin q1332)
                                                                                have q1339 := @instFinitePinProd _ _ _ _ q1338 (@Signed.instFinitePin (cap c))
                                                                                have q1340 := @instFinitePinProd _ _ _ _ (@instFinitePinFin q1332) (@instFinitePinFin q1332)
                                                                                have q1341 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@width_prod _ _ _ _ q1339 q1340))
                                                                                let q1342 := width ((q3.ty → Fin q1332) × Signed (cap c))
                                                                                let q1343 := width (Fin q1332 × Fin q1332)
                                                                                have q1344 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q1342 + q1343))
                                                                                let q1345 := width (q3.ty → Fin q1332)
                                                                                let q1346 := width (Signed (cap c))
                                                                                have q1347 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q1345 + q1346))
                                                                                let q1349 := width (Fin q1332)
                                                                                let q1350 := peak fun (i : q3.ty) => q1349
                                                                                let q1351 := Oom.L (q891 * q1350)
                                                                                let q1352 := Oom.L q1350
                                                                                have q1355 := fun (q1348 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1351 (Oom.dot (Int.ofNat 1) q1352 q895))))
                                                                                  (q1353 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1351 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q891 q1350 _ rfl)
                                                                                  (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1351 _ _ _ (@Oom.Order.step _ _ _ q1352 _ q895 rfl) rfl) q1348) q1353
                                                                                have q1356 := Oom.fuse_left _ _ _ _ _ _ q1331 (Oom.L q891) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q1357 := Oom.fuse_left _ _ _ _ _ _ q1356 q1352 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                                have q1358 := Oom.fuse_cancel _ _ _ _ _ _ q1357 q1351 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1359 := Oom.fuse_both _ _ _ _ _ _ q1358 Oom.dotU (Int.ofNat 0) (Int.ofNat 12) (Int.negSucc 11) (@Eq.refl ℤ (Int.negSucc 11))
                                                                                have q1360 := Oom.fuse_cancel _ _ _ _ _ _ q336 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                have q1361 := Oom.fuse_left _ _ _ _ _ _ q1360 (Oom.L q891) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q1362 := Oom.fuse_cancel _ _ _ _ _ _ q1361 q1352 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1363 := Oom.fuse_both _ _ _ _ _ _ q1362 Oom.dotU (Int.negSucc 11) (Int.ofNat 12) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1365 := peak_le (fun (q1364 : q3.ty) => Nat.le_refl q1349)
                                                                                have q1366 := Oom.fuse_right _ _ _ _ _ _ q22 (Oom.V c.dS) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q1367 := Oom.fuse_left _ _ _ _ _ _ q1366 (Oom.L q1349) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q1368 := Oom.fuse_cancel _ _ _ _ _ _ q1367 q1352 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1369 := Oom.fuse_both _ _ _ _ _ _ q1368 Oom.dotU (Int.ofNat 0) (Int.ofNat 12) (Int.negSucc 11) (@Eq.refl ℤ (Int.negSucc 11))
                                                                                have q1370 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@width_fin q1332))
                                                                                let q1371 := Nat.clog 2 (cap c)
                                                                                let q1372 := max q1371 (Nat.clog 2 1)
                                                                                have q1373 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q1372 + 1)))
                                                                                let q1375 := Oom.L (Nat.clog 2 c.p * shield 2040)
                                                                                have q1378 := fun (q1374 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1375 (Oom.dot (Int.ofNat 1) (Oom.L (shield 2040)) (Oom.dot
                                                                                  (Int.ofNat 1) (Oom.L (Nat.clog 2 c.p)) Oom.dotZ))))) (q1376 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1375 Oom.dotZ))) =>
                                                                                  And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1375 _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q1374) q1376
                                                                                have q1379 := Oom.fuse_left _ _ _ _ _ _ q1366 (Oom.L (Nat.clog 2 c.p)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q1380 := Oom.fuse_left _ _ _ _ _ _ q1379 (Oom.L (shield 2040)) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                                have q1381 := Oom.fuse_cancel _ _ _ _ _ _ q1380 q1375 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1382 := Oom.fuse_both _ _ _ _ _ _ q1381 Oom.dotU (Int.ofNat 0) (Int.ofNat 11) (Int.negSucc 10) (@Eq.refl ℤ (Int.negSucc 10))
                                                                                have q1383 := Oom.fuse_left _ _ _ _ _ _ q215 (Oom.V c.dS) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q1384 := Oom.fuse_left _ _ _ _ _ _ q1383 (Oom.L (Nat.clog 2 c.p)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q1385 := Oom.fuse_cancel _ _ _ _ _ _ q1384 (Oom.L (shield 2040)) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1386 := Oom.fuse_both _ _ _ _ _ _ q1385 Oom.dotU (Int.negSucc 10) (Int.ofNat 11) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1387 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (Oom.eq_le _ _ (Scale.p_eq c)))
                                                                                have q1388 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.C.two c.dp))
                                                                                have q1389 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.dp_eq c))
                                                                                let q1391 := Oom.L (c.M * c.S)
                                                                                have q1393 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (c.M * c.S))
                                                                                have q1395 := fun (q1390 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1391 (Oom.dot (Int.ofNat 1) (Oom.L c.S) q237))))
                                                                                  (q1392 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1391 Oom.dotZ))) => And.left q1393 (@Oom.Order.restore _ _ _ _
                                                                                  (@Oom.Order.ins _ q1391 _ _ _ (@Oom.Order.step _ _ _ _ _ q237 rfl) rfl) q1390) q1392
                                                                                have q1396 := Oom.fuse_left _ _ _ _ _ _ q1366 (Oom.L c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q1397 := Oom.fuse_left _ _ _ _ _ _ q1396 (Oom.L c.S) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                                have q1398 := Oom.fuse_cancel _ _ _ _ _ _ q1397 q1391 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1399 := Oom.fuse_both _ _ _ _ _ _ q1398 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1400 := Oom.fuse_cancel _ _ _ _ _ _ q215 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                have q1401 := Oom.fuse_left _ _ _ _ _ _ q1400 (Oom.L c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q1402 := Oom.fuse_cancel _ _ _ _ _ _ q1401 (Oom.L c.S) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1403 := Oom.fuse_both _ _ _ _ _ _ q1402 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1404 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.S_eq c))
                                                                                have q1405 := Oom.fuse_right _ _ _ _ _ _ q20 (Oom.V c.dS) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q1406 := Oom.fuse_left _ _ _ _ _ _ q1405 (Oom.L (2 ^ c.dS) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q1407 := Oom.fuse_cancel _ _ _ _ _ _ q1406 (Oom.L c.S) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q1408 := Oom.fuse_both _ _ _ _ _ _ q1407 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1409 := Oom.fuse_cancel _ _ _ _ _ _ q32 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                have q1410 := Oom.fuse_cancel _ _ _ _ _ _ q1409 (Oom.L (2 ^ c.dS) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q1411 := Oom.fuse_both _ _ _ _ _ _ q1410 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                have q1412 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dS :))
                                                                                have q1413 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dS)) (Oom.dot (Int.ofNat 1)
                                                                                  (Oom.V c.dS) Oom.dotZ)) :) q1412
                                                                                have q1414 := Oom.fuse_pos _ _ _ _ _ _ q1411 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1413
                                                                                have q1415 := Oom.fuse_neg _ _ _ _ _ _ q1408 rfl rfl rfl false false q1414
                                                                                have q1416 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.S) (Oom.dot (Int.ofNat 1) (Oom.L
                                                                                  (2 ^ c.dS)) Oom.dotZ))) :) _ q1404 q1415
                                                                                have q1417 := Oom.fuse_pos _ _ _ _ _ _ q1403 rfl rfl rfl true _ q232 (Oom.FM.Forward.toHolds _ _ q1416)
                                                                                have q1418 := Oom.fuse_neg _ _ _ _ _ _ q1399 rfl rfl rfl false false q1417
                                                                                have q1419 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000001)
                                                                                  (Int.ofNat 1000000000000000000000000000000000000000000000000000001000000000000000001)
                                                                                have q1420 := Oom.fuse_cancel _ _ _ _ _ _ q1419 q21 (Int.negSucc 1000000000000000000000000000000000000000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ
                                                                                  (Int.ofNat 0))
                                                                                have q1421 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000001000000000000000000)
                                                                                have q1422 := Oom.fuse_both _ _ _ _ _ _ q1420 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1421
                                                                                have q1423 := Oom.fuse_pos _ _ _ _ _ _ q1422 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q66
                                                                                have q1424 := Oom.fuse_both _ _ _ _ _ _ q32 q21 (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                                                  (Int.negSucc 1000000000000000000000000000000000000000000000000000000) rfl
                                                                                have q1425 := Oom.fuse_cancel _ _ _ _ _ _ q1424 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1426 := Oom.fuse_both _ _ _ _ _ _ q1425 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                                have q1427 := Oom.fuse_pos _ _ _ _ _ _ q1426 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1423 q132
                                                                                have q1428 := Oom.fuse_cancel _ _ _ _ _ _ q1366 q1391 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q1429 := Oom.fuse_both _ _ _ _ _ _ q1428 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                                have q1430 := Oom.fuse_neg _ _ _ _ _ _ q1429 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1427
                                                                                have q1431 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1395 q1418 q1430)
                                                                                have q1432 := Oom.fuse_cancel _ _ _ _ _ _ q33 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                have q1433 := Oom.fuse_cancel _ _ _ _ _ _ q1432 q1391 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q1434 := Oom.fuse_both _ _ _ _ _ _ q1433 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1435 := Oom.fuse_pos _ _ _ _ _ _ q1434 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1431
                                                                                have q1436 := Oom.fuse_left _ _ _ _ _ _ q1366 q1391 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q1437 := Oom.fuse_cancel _ _ _ _ _ _ q1436 (Oom.L c.dp) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1438 := Oom.fuse_both _ _ _ _ _ _ q1437 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1439 := Oom.fuse_neg _ _ _ _ _ _ q1438 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1435
                                                                                have q1440 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.dp) (Oom.dot
                                                                                  (Int.ofNat 1) q1391 Oom.dotZ)))) _ q1389 q1439
                                                                                have q1441 := Oom.fuse_cancel _ _ _ _ _ _ q1432 (Oom.L c.dp) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q1442 := Oom.fuse_both _ _ _ _ _ _ q1441 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1443 := Oom.fuse_pos _ _ _ _ _ _ q1442 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero
                                                                                  (Oom.FM.Forward.toHolds _ _ q1440)
                                                                                have q1444 := Oom.fuse_left _ _ _ _ _ _ q1366 (Oom.L c.dp) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q1445 := Oom.fuse_cancel _ _ _ _ _ _ q1444 (Oom.L (Nat.clog 2 q1113)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1446 := Oom.fuse_both _ _ _ _ _ _ q1445 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1447 := Oom.fuse_neg _ _ _ _ _ _ q1446 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1443
                                                                                have q1448 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 q1113)) (Oom.dot (Int.ofNat 1)
                                                                                  (Oom.L c.dp) Oom.dotZ)))) _ q1388 q1447
                                                                                have q1449 := Oom.fuse_cancel _ _ _ _ _ _ q1432 (Oom.L (Nat.clog 2 q1113)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q1450 := Oom.fuse_both _ _ _ _ _ _ q1449 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1451 := Oom.fuse_pos _ _ _ _ _ _ q1450 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero
                                                                                  (Oom.FM.Forward.toHolds _ _ q1448)
                                                                                have q1452 := Oom.fuse_left _ _ _ _ _ _ q1366 (Oom.L (Nat.clog 2 q1113)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q1453 := Oom.fuse_cancel _ _ _ _ _ _ q1452 (Oom.L (Nat.clog 2 c.p)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1454 := Oom.fuse_both _ _ _ _ _ _ q1453 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1455 := Oom.fuse_neg _ _ _ _ _ _ q1454 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1451
                                                                                have q1456 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 c.p)) (Oom.dot (Int.ofNat 1)
                                                                                  (Oom.L (Nat.clog 2 q1113)) Oom.dotZ)))) _ q1387 q1455
                                                                                have q1457 := Oom.fuse_cancel _ _ _ _ _ _ q1432 (Oom.L (Nat.clog 2 c.p)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q1458 := Oom.fuse_both _ _ _ _ _ _ q1457 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1459 := Oom.fuse_pos _ _ _ _ _ _ q1458 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero
                                                                                  (Oom.FM.Forward.toHolds _ _ q1456)
                                                                                have q1460 := Oom.fuse_pos _ _ _ _ _ _ q1386 rfl rfl rfl true _ q1459 (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 2040 (@shield_eq _) 11
                                                                                  (@Eq.refl Bool true)))
                                                                                have q1461 := Oom.fuse_neg _ _ _ _ _ _ q1382 rfl rfl rfl false false q1460
                                                                                have q1462 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000001)
                                                                                  (Int.ofNat 1000000000000000000000000000000000000000000000000000001000000000000000012)
                                                                                have q1463 := Oom.fuse_cancel _ _ _ _ _ _ q1462 q21 (Int.negSucc 1000000000000000000000000000000000000000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ
                                                                                  (Int.ofNat 0))
                                                                                have q1464 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000001000000000000000011)
                                                                                have q1465 := Oom.fuse_both _ _ _ _ _ _ q1463 Oom.dotU (Int.negSucc 11) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1464
                                                                                have q1466 := Oom.fuse_pos _ _ _ _ _ _ q1465 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q66
                                                                                have q1467 := Oom.fuse_both _ _ _ _ _ _ q1425 Oom.dotU (Int.negSucc 11) (Int.ofNat 0) (Int.negSucc 11) rfl
                                                                                have q1468 := Oom.fuse_pos _ _ _ _ _ _ q1467 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1466 q132
                                                                                have q1469 := Oom.fuse_cancel _ _ _ _ _ _ q1366 q1375 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q1470 := Oom.fuse_both _ _ _ _ _ _ q1469 Oom.dotU (Int.negSucc 0) (Int.ofNat 11) (Int.negSucc 11) (@Eq.refl ℤ (Int.negSucc 11))
                                                                                have q1471 := Oom.fuse_neg _ _ _ _ _ _ q1470 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1468
                                                                                have q1472 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1378 q1461 q1471)
                                                                                have q1473 := Oom.fuse_cancel _ _ _ _ _ _ q1432 q1375 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q1474 := Oom.fuse_both _ _ _ _ _ _ q1473 Oom.dotU (Int.negSucc 10) (Int.ofNat 11) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1475 := Oom.fuse_pos _ _ _ _ _ _ q1474 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1472
                                                                                let q1476 := Oom.L (Nat.clog 2 (c.p ^ shield 2040))
                                                                                have q1477 := Oom.fuse_left _ _ _ _ _ _ q1366 q1375 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q1478 := Oom.fuse_cancel _ _ _ _ _ _ q1477 q1476 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1479 := Oom.fuse_both _ _ _ _ _ _ q1478 Oom.dotU (Int.ofNat 0) (Int.ofNat 11) (Int.negSucc 10) (@Eq.refl ℤ (Int.negSucc 10))
                                                                                have q1480 := Oom.fuse_neg _ _ _ _ _ _ q1479 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1475
                                                                                have q1481 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1476 (Oom.dot (Int.ofNat 1) q1375 Oom.dotZ)))) _
                                                                                  (@Oom.Laws.L_leRow _ _ (@Oom.C.pow _ _)) q1480
                                                                                have q1482 := Oom.fuse_cancel _ _ _ _ _ _ q1432 q1476 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q1483 := Oom.fuse_both _ _ _ _ _ _ q1482 Oom.dotU (Int.negSucc 10) (Int.ofNat 11) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1484 := Oom.fuse_pos _ _ _ _ _ _ q1483 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero
                                                                                  (Oom.FM.Forward.toHolds _ _ q1481)
                                                                                have q1485 := Oom.fuse_left _ _ _ _ _ _ q1366 q1476 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q1486 := Oom.fuse_cancel _ _ _ _ _ _ q1485 (Oom.L q1371) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1487 := Oom.fuse_both _ _ _ _ _ _ q1486 Oom.dotU (Int.ofNat 0) (Int.ofNat 11) (Int.negSucc 10) (@Eq.refl ℤ (Int.negSucc 10))
                                                                                have q1488 := Oom.fuse_neg _ _ _ _ _ _ q1487 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1484
                                                                                have q1489 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q1371) (Oom.dot
                                                                                  (Int.ofNat 1) q1476 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q1371 _ (@Oom.Push.cLog _ _ (@Oom.eq_le _ _ rfl))) q1488
                                                                                have q1490 := Oom.fuse_cancel _ _ _ _ _ _ q1432 (Oom.L q1371) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q1491 := Oom.fuse_both _ _ _ _ _ _ q1490 Oom.dotU (Int.negSucc 10) (Int.ofNat 11) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1492 := Oom.fuse_pos _ _ _ _ _ _ q1491 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero
                                                                                  (Oom.FM.Forward.toHolds _ _ q1489)
                                                                                let q1493 := Oom.L q1372
                                                                                have q1494 := Oom.fuse_left _ _ _ _ _ _ q1366 (Oom.L q1371) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q1495 := Oom.fuse_cancel _ _ _ _ _ _ q1494 q1493 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1496 := Oom.fuse_both _ _ _ _ _ _ q1495 Oom.dotU (Int.ofNat 0) (Int.ofNat 11) (Int.negSucc 10) (@Eq.refl ℤ (Int.negSucc 10))
                                                                                have q1497 := Oom.fuse_neg _ _ _ _ _ _ q1496 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1492
                                                                                have q1498 := Oom.C.num _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                                                have q1499 := Oom.fuse_left _ _ _ _ _ _ q20 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q1500 := Oom.fuse_cancel _ _ _ _ _ _ q1499 (Oom.L (Nat.clog 2 1)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q1501 := Oom.fuse_both _ _ _ _ _ _ q1500 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                have q1502 := Oom.fuse_cancel _ _ _ _ _ _ q32 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q1503 := Oom.fuse_both _ _ _ _ _ _ q1502 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                                                                have q1504 := Oom.fuse_pos _ _ _ _ _ _ q1503 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                                                                                have q1505 := Oom.fuse_neg _ _ _ _ _ _ q1501 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1504
                                                                                have q1506 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 1)) (Oom.dot (Int.ofNat 1)
                                                                                  (Oom.L 0) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q1498)) q1505
                                                                                have q1507 := Oom.fuse_cancel _ _ _ _ _ _ q1383 (Oom.L (Nat.clog 2 1)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q1508 := Oom.fuse_both _ _ _ _ _ _ q1507 Oom.dotU (Int.negSucc 10) (Int.negSucc 0) (Int.negSucc 11) (@Eq.refl ℤ (Int.negSucc 11))
                                                                                have q1509 := Oom.fuse_pos _ _ _ _ _ _ q1508 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1468 (Oom.FM.Forward.toHolds _ _ q1506)
                                                                                have q1510 := Oom.fuse_left _ _ _ _ _ _ q1366 (Oom.L (Nat.clog 2 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q1511 := Oom.fuse_cancel _ _ _ _ _ _ q1510 q1493 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1512 := Oom.fuse_both _ _ _ _ _ _ q1511 Oom.dotU (Int.ofNat 0) (Int.ofNat 11) (Int.negSucc 10) (@Eq.refl ℤ (Int.negSucc 10))
                                                                                have q1513 := Oom.fuse_neg _ _ _ _ _ _ q1512 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1509
                                                                                let q1514 := Oom.dot (Int.ofNat 1) (Oom.L q1371) Oom.dotZ
                                                                                have q1515 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1493 q1514))) (Oom.Miss false (Oom.dot
                                                                                  (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1493 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) Oom.dotZ)))) _ (Oom.Laws.L_max_up _ _ _
                                                                                  (@Eq.refl ℕ q1372)) q1497 q1513
                                                                                have q1516 := Oom.fuse_cancel _ _ _ _ _ _ q1432 q1493 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q1517 := Oom.fuse_both _ _ _ _ _ _ q1516 Oom.dotU (Int.negSucc 10) (Int.ofNat 11) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1518 := Oom.fuse_pos _ _ _ _ _ _ q1517 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero
                                                                                  (Oom.FM.Forward.toHolds _ _ q1515)
                                                                                let q1519 := Oom.L (q1372 + 1)
                                                                                have q1520 := Oom.fuse_left _ _ _ _ _ _ q1366 q1493 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q1521 := Oom.fuse_cancel _ _ _ _ _ _ q1520 q1519 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1522 := Oom.fuse_both _ _ _ _ _ _ q1521 Oom.dotU (Int.ofNat 1) (Int.ofNat 12) (Int.negSucc 10) (@Eq.refl ℤ (Int.negSucc 10))
                                                                                have q1523 := Oom.fuse_neg _ _ _ _ _ _ q1522 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1518
                                                                                have q1524 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000001)
                                                                                  (Int.ofNat 1000000000000000000000000000000000000000000000000000001000000000000000011)
                                                                                have q1525 := Oom.fuse_cancel _ _ _ _ _ _ q1524 q21 (Int.negSucc 1000000000000000000000000000000000000000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ
                                                                                  (Int.ofNat 0))
                                                                                have q1526 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000001000000000000000010)
                                                                                have q1527 := Oom.fuse_both _ _ _ _ _ _ q1525 Oom.dotU (Int.negSucc 10) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1526
                                                                                have q1528 := Oom.fuse_pos _ _ _ _ _ _ q1527 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q66
                                                                                have q1529 := Oom.fuse_both _ _ _ _ _ _ q1425 Oom.dotU (Int.negSucc 10) (Int.ofNat 0) (Int.negSucc 10) rfl
                                                                                have q1530 := Oom.fuse_pos _ _ _ _ _ _ q1529 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1528 q132
                                                                                have q1531 := Oom.fuse_cancel _ _ _ _ _ _ q1383 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q1532 := Oom.fuse_both _ _ _ _ _ _ q1531 Oom.dotU (Int.negSucc 10) (Int.ofNat 0) (Int.negSucc 10) (@Eq.refl ℤ (Int.negSucc 10))
                                                                                have q1533 := Oom.fuse_pos _ _ _ _ _ _ q1532 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1530 q724
                                                                                have q1534 := Oom.fuse_left _ _ _ _ _ _ q1366 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q1535 := Oom.fuse_cancel _ _ _ _ _ _ q1534 q1519 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1536 := Oom.fuse_both _ _ _ _ _ _ q1535 Oom.dotU (Int.ofNat 1) (Int.ofNat 12) (Int.negSucc 10) (@Eq.refl ℤ (Int.negSucc 10))
                                                                                have q1537 := Oom.fuse_neg _ _ _ _ _ _ q1536 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1533
                                                                                have q1538 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1519 (Oom.dot (Int.ofNat 1) q1493 Oom.dotZ))))
                                                                                  (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1519 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ q1373 q1523 q1537
                                                                                have q1539 := Oom.fuse_cancel _ _ _ _ _ _ q1432 q1519 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q1540 := Oom.fuse_both _ _ _ _ _ _ q1539 Oom.dotU (Int.negSucc 11) (Int.ofNat 12) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1541 := Oom.fuse_pos _ _ _ _ _ _ q1540 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero
                                                                                  (Oom.FM.Forward.toHolds _ _ q1538)
                                                                                have q1542 := Oom.fuse_left _ _ _ _ _ _ q1366 q1519 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q1543 := Oom.fuse_cancel _ _ _ _ _ _ q1542 (Oom.L (Nat.clog 2 q1332)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1544 := Oom.fuse_both _ _ _ _ _ _ q1543 Oom.dotU (Int.ofNat 0) (Int.ofNat 12) (Int.negSucc 11) (@Eq.refl ℤ (Int.negSucc 11))
                                                                                have q1545 := Oom.fuse_neg _ _ _ _ _ _ q1544 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1541
                                                                                have q1546 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 q1332)) (Oom.dot
                                                                                  (Int.ofNat 1) q1519 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.C.add _ _)) q1545
                                                                                have q1547 := Oom.fuse_cancel _ _ _ _ _ _ q1432 (Oom.L (Nat.clog 2 q1332)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q1548 := Oom.fuse_both _ _ _ _ _ _ q1547 Oom.dotU (Int.negSucc 11) (Int.ofNat 12) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1549 := Oom.fuse_pos _ _ _ _ _ _ q1548 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero
                                                                                  (Oom.FM.Forward.toHolds _ _ q1546)
                                                                                have q1550 := Oom.fuse_left _ _ _ _ _ _ q1366 (Oom.L (Nat.clog 2 q1332)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q1551 := Oom.fuse_cancel _ _ _ _ _ _ q1550 (Oom.L q1349) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1552 := Oom.fuse_both _ _ _ _ _ _ q1551 Oom.dotU (Int.ofNat 0) (Int.ofNat 12) (Int.negSucc 11) (@Eq.refl ℤ (Int.negSucc 11))
                                                                                have q1553 := Oom.fuse_neg _ _ _ _ _ _ q1552 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1549
                                                                                have q1554 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q1349) (Oom.dot (Int.ofNat 1) (Oom.L
                                                                                  (Nat.clog 2 q1332)) Oom.dotZ)))) _ q1370 q1553
                                                                                have q1555 := Oom.fuse_cancel _ _ _ _ _ _ q1432 (Oom.L q1349) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q1556 := Oom.fuse_both _ _ _ _ _ _ q1555 Oom.dotU (Int.negSucc 11) (Int.ofNat 12) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1557 := Oom.fuse_pos _ _ _ _ _ _ q1556 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero
                                                                                  (Oom.FM.Forward.toHolds _ _ q1554)
                                                                                have q1558 := Oom.fuse_neg _ _ _ _ _ _ q1369 rfl rfl rfl false false q1557
                                                                                let q1559 := Oom.dot (Int.ofNat 1) (Oom.L q1349) Oom.dotZ
                                                                                have q1560 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1352 q1559))) _ (Oom.Laws.L_leRow _ _ q1365) q1558
                                                                                have q1561 := Oom.fuse_pos _ _ _ _ _ _ q1363 rfl rfl rfl true _ q909 (Oom.FM.Forward.toHolds _ _ q1560)
                                                                                have q1562 := Oom.fuse_neg _ _ _ _ _ _ q1359 rfl rfl rfl false false q1561
                                                                                have q1563 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000002)
                                                                                  (Int.ofNat 1000000000000000000000000000000000000000000000000000002000000000000000013)
                                                                                have q1564 := Oom.fuse_cancel _ _ _ _ _ _ q1563 q21 (Int.negSucc 1000000000000000000000000000000000000000000000000000001) (Int.ofNat 1) (@Eq.refl ℤ
                                                                                  (Int.ofNat 0))
                                                                                have q1565 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000002000000000000000012)
                                                                                have q1566 := Oom.fuse_both _ _ _ _ _ _ q1564 Oom.dotU (Int.negSucc 12) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1565
                                                                                have q1567 := Oom.fuse_pos _ _ _ _ _ _ q1566 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q66
                                                                                have q1568 := Oom.fuse_both _ _ _ _ _ _ q32 q21 (Int.negSucc 1) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                                                  (Int.negSucc 1000000000000000000000000000000000000000000000000000001) rfl
                                                                                have q1569 := Oom.fuse_cancel _ _ _ _ _ _ q1568 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1570 := Oom.fuse_both _ _ _ _ _ _ q1569 Oom.dotU (Int.negSucc 12) (Int.ofNat 0) (Int.negSucc 12) (@Eq.refl ℤ (Int.negSucc 12))
                                                                                have q1571 := Oom.fuse_pos _ _ _ _ _ _ q1570 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1567 q132
                                                                                have q1572 := Oom.fuse_cancel _ _ _ _ _ _ q1331 q1351 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q1573 := Oom.fuse_both _ _ _ _ _ _ q1572 Oom.dotU (Int.negSucc 0) (Int.ofNat 12) (Int.negSucc 12) (@Eq.refl ℤ (Int.negSucc 12))
                                                                                have q1574 := Oom.fuse_neg _ _ _ _ _ _ q1573 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1571
                                                                                have q1575 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1355 q1562 q1574)
                                                                                have q1576 := Oom.fuse_cancel _ _ _ _ _ _ q383 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                have q1577 := Oom.fuse_cancel _ _ _ _ _ _ q1576 q1351 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q1578 := Oom.fuse_both _ _ _ _ _ _ q1577 Oom.dotU (Int.negSucc 11) (Int.ofNat 12) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1579 := Oom.fuse_pos _ _ _ _ _ _ q1578 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1575
                                                                                let q1580 := @Oom.L (@Finset.sum q3.ty ℕ _ (@Finset.univ q3.ty (Fintype.ofFinite q3.ty)) (fun i => q1349))
                                                                                have q1581 := Oom.fuse_left _ _ _ _ _ _ q1331 q1351 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q1582 := Oom.fuse_cancel _ _ _ _ _ _ q1581 q1580 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1583 := Oom.fuse_both _ _ _ _ _ _ q1582 Oom.dotU (Int.ofNat 0) (Int.ofNat 12) (Int.negSucc 11) (@Eq.refl ℤ (Int.negSucc 11))
                                                                                have q1584 := Oom.fuse_neg _ _ _ _ _ _ q1583 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1579
                                                                                have q1585 := @Oom.sum_bound q3.ty (Fintype.ofFinite q3.ty) (fun i => q1349)
                                                                                have q1586 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1580 (Oom.dot (Int.ofNat 1) q1351 Oom.dotZ)))) _
                                                                                  (Oom.Laws.L_leRow _ _ q1585) q1584
                                                                                have q1587 := Oom.fuse_cancel _ _ _ _ _ _ q1576 q1580 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q1588 := Oom.fuse_both _ _ _ _ _ _ q1587 Oom.dotU (Int.negSucc 11) (Int.ofNat 12) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1589 := Oom.fuse_pos _ _ _ _ _ _ q1588 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero
                                                                                  (Oom.FM.Forward.toHolds _ _ q1586)
                                                                                let q1590 := Oom.L (tally fun (i : q3.ty) => q1349)
                                                                                have q1591 := Oom.fuse_left _ _ _ _ _ _ q1331 q1580 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q1592 := Oom.fuse_cancel _ _ _ _ _ _ q1591 q1590 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1593 := Oom.fuse_both _ _ _ _ _ _ q1592 Oom.dotU (Int.ofNat 0) (Int.ofNat 12) (Int.negSucc 11) (@Eq.refl ℤ (Int.negSucc 11))
                                                                                have q1594 := Oom.fuse_neg _ _ _ _ _ _ q1593 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1589
                                                                                have q1595 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1590 (Oom.dot (Int.ofNat 1) q1580 Oom.dotZ)))) _
                                                                                  (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) q1594
                                                                                have q1596 := Oom.fuse_cancel _ _ _ _ _ _ q1576 q1590 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q1597 := Oom.fuse_both _ _ _ _ _ _ q1596 Oom.dotU (Int.negSucc 11) (Int.ofNat 12) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1598 := Oom.fuse_pos _ _ _ _ _ _ q1597 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero
                                                                                  (Oom.FM.Forward.toHolds _ _ q1595)
                                                                                let q1599 := Oom.L q1345
                                                                                have q1600 := Oom.fuse_left _ _ _ _ _ _ q1331 q1590 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q1601 := Oom.fuse_cancel _ _ _ _ _ _ q1600 q1599 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1602 := Oom.fuse_both _ _ _ _ _ _ q1601 Oom.dotU (Int.ofNat 0) (Int.ofNat 12) (Int.negSucc 11) (@Eq.refl ℤ (Int.negSucc 11))
                                                                                have q1603 := Oom.fuse_neg _ _ _ _ _ _ q1602 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1598
                                                                                have q1604 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1599 (Oom.dot (Int.ofNat 1) q1590 Oom.dotZ)))) _
                                                                                  (@Oom.Laws.L_leRow q1345 _ (@Oom.eq_le q1345 _ (@width_pi _ _ _ q933 (fun (q1337 : q3.ty) => @instFinitePinFin q1332)))) q1603
                                                                                have q1605 := Oom.fuse_cancel _ _ _ _ _ _ q1576 q1599 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q1606 := Oom.fuse_both _ _ _ _ _ _ q1605 Oom.dotU (Int.negSucc 11) (Int.ofNat 12) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1607 := Oom.fuse_pos _ _ _ _ _ _ q1606 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero
                                                                                  (Oom.FM.Forward.toHolds _ _ q1604)
                                                                                let q1608 := Oom.L (q1345 + q1346)
                                                                                have q1609 := Oom.fuse_left _ _ _ _ _ _ q1331 q1599 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q1610 := Oom.fuse_cancel _ _ _ _ _ _ q1609 q1608 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1611 := Oom.fuse_both _ _ _ _ _ _ q1610 Oom.dotU (Int.ofNat 1) (Int.ofNat 13) (Int.negSucc 11) (@Eq.refl ℤ (Int.negSucc 11))
                                                                                have q1612 := Oom.fuse_neg _ _ _ _ _ _ q1611 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1607
                                                                                have q1613 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 999999999999999999)
                                                                                have q1614 := Oom.fuse_cancel _ _ _ _ _ _ q1613 q21 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                have q1615 := Oom.fuse_both _ _ _ _ _ _ q1614 Oom.dotU (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                                                have q1616 := Oom.fuse_pos _ _ _ _ _ _ q1615 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q66
                                                                                let q1617 := Nat.clog 2 (2 * cap c)
                                                                                let q1618 := max q1617 (Nat.clog 2 1)
                                                                                have q1619 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q1618 + 1)))
                                                                                have q1620 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (Nat.clog 2 2 + q1371))
                                                                                have q1621 := Oom.C.num _ _ (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                                                have q1622 := Oom.fuse_cancel _ _ _ _ _ _ q263 (Oom.L (Nat.clog 2 2)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q1623 := Oom.fuse_both _ _ _ _ _ _ q1622 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                have q1624 := Oom.fuse_neg _ _ _ _ _ _ q1623 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q268
                                                                                have q1625 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 2)) (Oom.dot (Int.ofNat 1)
                                                                                  (Oom.L 1) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q1621)) q1624
                                                                                have q1626 := Oom.fuse_cancel _ _ _ _ _ _ q1383 (Oom.L (Nat.clog 2 2)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q1627 := Oom.fuse_both _ _ _ _ _ _ q1626 Oom.dotU (Int.negSucc 10) (Int.ofNat 0) (Int.negSucc 10) (@Eq.refl ℤ (Int.negSucc 10))
                                                                                have q1628 := Oom.fuse_pos _ _ _ _ _ _ q1627 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1530 (Oom.FM.Forward.toHolds _ _ q1625)
                                                                                let q1629 := Oom.L (Nat.clog 2 2 + q1371)
                                                                                have q1630 := Oom.fuse_left _ _ _ _ _ _ q1366 (Oom.L (Nat.clog 2 2)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q1631 := Oom.fuse_cancel _ _ _ _ _ _ q1630 q1629 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1632 := Oom.fuse_both _ _ _ _ _ _ q1631 Oom.dotU (Int.ofNat 1) (Int.ofNat 12) (Int.negSucc 10) (@Eq.refl ℤ (Int.negSucc 10))
                                                                                have q1633 := Oom.fuse_neg _ _ _ _ _ _ q1632 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1628
                                                                                have q1634 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1629 (Oom.dot (Int.ofNat 1) (Oom.L
                                                                                  (Nat.clog 2 2)) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1629 q1514))) _ (And.left q1620) q1633
                                                                                  (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ q1514 _ _ q1494 q1629 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ
                                                                                  (Int.negSucc 10))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1492)
                                                                                have q1635 := Oom.fuse_cancel _ _ _ _ _ _ q1432 q1629 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q1636 := Oom.fuse_both _ _ _ _ _ _ q1635 Oom.dotU (Int.negSucc 11) (Int.ofNat 12) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1637 := Oom.fuse_pos _ _ _ _ _ _ q1636 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero
                                                                                  (Oom.FM.Forward.toHolds _ _ q1634)
                                                                                have q1638 := Oom.fuse_left _ _ _ _ _ _ q1366 q1629 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q1639 := Oom.fuse_cancel _ _ _ _ _ _ q1638 (Oom.L q1617) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1640 := Oom.fuse_both _ _ _ _ _ _ q1639 Oom.dotU (Int.ofNat 0) (Int.ofNat 12) (Int.negSucc 11) (@Eq.refl ℤ (Int.negSucc 11))
                                                                                have q1641 := Oom.fuse_neg _ _ _ _ _ _ q1640 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1637
                                                                                have q1642 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q1617) (Oom.dot
                                                                                  (Int.ofNat 1) q1629 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q1617 _ (@Oom.C.mul _ _)) q1641
                                                                                have q1643 := Oom.fuse_cancel _ _ _ _ _ _ q1432 (Oom.L q1617) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q1644 := Oom.fuse_both _ _ _ _ _ _ q1643 Oom.dotU (Int.negSucc 11) (Int.ofNat 12) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1645 := Oom.fuse_pos _ _ _ _ _ _ q1644 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero
                                                                                  (Oom.FM.Forward.toHolds _ _ q1642)
                                                                                let q1646 := Oom.L q1618
                                                                                have q1647 := Oom.fuse_left _ _ _ _ _ _ q1366 (Oom.L q1617) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q1648 := Oom.fuse_cancel _ _ _ _ _ _ q1647 q1646 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1649 := Oom.fuse_both _ _ _ _ _ _ q1648 Oom.dotU (Int.ofNat 0) (Int.ofNat 12) (Int.negSucc 11) (@Eq.refl ℤ (Int.negSucc 11))
                                                                                have q1650 := Oom.fuse_neg _ _ _ _ _ _ q1649 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1645
                                                                                have q1651 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000001)
                                                                                  (Int.ofNat 1000000000000000000000000000000000000000000000000000001000000000000000013)
                                                                                have q1652 := Oom.fuse_cancel _ _ _ _ _ _ q1651 q21 (Int.negSucc 1000000000000000000000000000000000000000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ
                                                                                  (Int.ofNat 0))
                                                                                have q1653 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000001000000000000000012)
                                                                                have q1654 := Oom.fuse_both _ _ _ _ _ _ q1652 Oom.dotU (Int.negSucc 12) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1653
                                                                                have q1655 := Oom.fuse_pos _ _ _ _ _ _ q1654 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q66
                                                                                have q1656 := Oom.fuse_both _ _ _ _ _ _ q1425 Oom.dotU (Int.negSucc 12) (Int.ofNat 0) (Int.negSucc 12) rfl
                                                                                have q1657 := Oom.fuse_pos _ _ _ _ _ _ q1656 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1655 q132
                                                                                have q1658 := Oom.fuse_both _ _ _ _ _ _ q1507 Oom.dotU (Int.negSucc 11) (Int.negSucc 0) (Int.negSucc 12) rfl
                                                                                have q1659 := Oom.fuse_pos _ _ _ _ _ _ q1658 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1657 (Oom.FM.Forward.toHolds _ _ q1506)
                                                                                have q1660 := Oom.fuse_cancel _ _ _ _ _ _ q1510 q1646 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q1661 := Oom.fuse_both _ _ _ _ _ _ q1660 Oom.dotU (Int.ofNat 0) (Int.ofNat 12) (Int.negSucc 11) (@Eq.refl ℤ (Int.negSucc 11))
                                                                                have q1662 := Oom.fuse_neg _ _ _ _ _ _ q1661 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1659
                                                                                have q1663 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1646 (Oom.dot (Int.ofNat 1)
                                                                                  (Oom.L q1617) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1646 (Oom.dot (Int.ofNat 1) (Oom.L
                                                                                  (Nat.clog 2 1)) Oom.dotZ)))) _ (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q1618)) q1650 q1662
                                                                                have q1664 := Oom.fuse_cancel _ _ _ _ _ _ q1432 q1646 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q1665 := Oom.fuse_both _ _ _ _ _ _ q1664 Oom.dotU (Int.negSucc 11) (Int.ofNat 12) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1666 := Oom.fuse_pos _ _ _ _ _ _ q1665 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero
                                                                                  (Oom.FM.Forward.toHolds _ _ q1663)
                                                                                let q1667 := Oom.L (q1618 + 1)
                                                                                have q1668 := Oom.fuse_left _ _ _ _ _ _ q1366 q1646 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q1669 := Oom.fuse_cancel _ _ _ _ _ _ q1668 q1667 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1670 := Oom.fuse_both _ _ _ _ _ _ q1669 Oom.dotU (Int.ofNat 1) (Int.ofNat 13) (Int.negSucc 11) (@Eq.refl ℤ (Int.negSucc 11))
                                                                                have q1671 := Oom.fuse_neg _ _ _ _ _ _ q1670 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1666
                                                                                have q1672 := Oom.fuse_cancel _ _ _ _ _ _ q1534 q1667 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q1673 := Oom.fuse_both _ _ _ _ _ _ q1672 Oom.dotU (Int.ofNat 1) (Int.ofNat 13) (Int.negSucc 11) (@Eq.refl ℤ (Int.negSucc 11))
                                                                                have q1674 := Oom.fuse_both _ _ _ _ _ _ q1531 Oom.dotU (Int.negSucc 11) (Int.ofNat 0) (Int.negSucc 11) rfl
                                                                                have q1675 := Oom.fuse_pos _ _ _ _ _ _ q1674 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1468 q724
                                                                                have q1676 := Oom.fuse_neg _ _ _ _ _ _ q1673 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1675
                                                                                have q1677 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1667 (Oom.dot (Int.ofNat 1) q1646 Oom.dotZ))))
                                                                                  (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1667 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ q1619 q1671 q1676
                                                                                have q1678 := Oom.fuse_cancel _ _ _ _ _ _ q1432 q1667 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q1679 := Oom.fuse_both _ _ _ _ _ _ q1678 Oom.dotU (Int.negSucc 12) (Int.ofNat 13) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1680 := Oom.fuse_pos _ _ _ _ _ _ q1679 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero
                                                                                  (Oom.FM.Forward.toHolds _ _ q1677)
                                                                                let q1681 := Oom.L (Nat.clog 2 (2 * cap c + 1))
                                                                                have q1682 := Oom.fuse_left _ _ _ _ _ _ q1366 q1667 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q1683 := Oom.fuse_cancel _ _ _ _ _ _ q1682 q1681 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1684 := Oom.fuse_both _ _ _ _ _ _ q1683 Oom.dotU (Int.ofNat 0) (Int.ofNat 13) (Int.negSucc 12) (@Eq.refl ℤ (Int.negSucc 12))
                                                                                have q1685 := Oom.fuse_neg _ _ _ _ _ _ q1684 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1680
                                                                                have q1686 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1681 (Oom.dot (Int.ofNat 1) q1667 Oom.dotZ)))) _
                                                                                  (@Oom.Laws.L_leRow _ _ (@Oom.C.add _ _)) q1685
                                                                                have q1687 := Oom.fuse_cancel _ _ _ _ _ _ q1432 q1681 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q1688 := Oom.fuse_both _ _ _ _ _ _ q1687 Oom.dotU (Int.negSucc 12) (Int.ofNat 13) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1689 := Oom.fuse_pos _ _ _ _ _ _ q1688 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero
                                                                                  (Oom.FM.Forward.toHolds _ _ q1686)
                                                                                have q1690 := Oom.fuse_left _ _ _ _ _ _ q1366 q1681 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q1691 := Oom.fuse_cancel _ _ _ _ _ _ q1690 (Oom.L q1346) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1692 := Oom.fuse_both _ _ _ _ _ _ q1691 Oom.dotU (Int.ofNat 0) (Int.ofNat 13) (Int.negSucc 12) (@Eq.refl ℤ (Int.negSucc 12))
                                                                                have q1693 := Oom.fuse_neg _ _ _ _ _ _ q1692 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1689
                                                                                have q1694 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q1346) (Oom.dot
                                                                                  (Int.ofNat 1) q1681 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q1346 _ (@Oom.eq_le q1346 _ (@Signed.width_eq _))) q1693
                                                                                have q1695 := Oom.fuse_cancel _ _ _ _ _ _ q1360 (Oom.L q1346) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q1696 := Oom.fuse_both _ _ _ _ _ _ q1695 Oom.dotU (Int.negSucc 11) (Int.ofNat 13) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                                have q1697 := Oom.fuse_pos _ _ _ _ _ _ q1696 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1616 (Oom.FM.Forward.toHolds _ _ q1694)
                                                                                have q1698 := Oom.fuse_left _ _ _ _ _ _ q1331 (Oom.L q1346) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q1699 := Oom.fuse_cancel _ _ _ _ _ _ q1698 q1608 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1700 := Oom.fuse_both _ _ _ _ _ _ q1699 Oom.dotU (Int.ofNat 1) (Int.ofNat 13) (Int.negSucc 11) (@Eq.refl ℤ (Int.negSucc 11))
                                                                                have q1701 := Oom.fuse_neg _ _ _ _ _ _ q1700 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1697
                                                                                have q1702 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1608 (Oom.dot (Int.ofNat 1) q1599 Oom.dotZ))))
                                                                                  (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1608 (Oom.dot (Int.ofNat 1) (Oom.L q1346) Oom.dotZ)))) _
                                                                                  (And.left q1347) q1612 q1701
                                                                                have q1703 := Oom.fuse_cancel _ _ _ _ _ _ q1576 q1608 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q1704 := Oom.fuse_both _ _ _ _ _ _ q1703 Oom.dotU (Int.negSucc 12) (Int.ofNat 13) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1705 := Oom.fuse_pos _ _ _ _ _ _ q1704 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero
                                                                                  (Oom.FM.Forward.toHolds _ _ q1702)
                                                                                let q1706 := Oom.L q1342
                                                                                have q1707 := Oom.fuse_left _ _ _ _ _ _ q1331 q1608 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q1708 := Oom.fuse_cancel _ _ _ _ _ _ q1707 q1706 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1709 := Oom.fuse_both _ _ _ _ _ _ q1708 Oom.dotU (Int.ofNat 0) (Int.ofNat 13) (Int.negSucc 12) (@Eq.refl ℤ (Int.negSucc 12))
                                                                                have q1710 := Oom.fuse_neg _ _ _ _ _ _ q1709 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1705
                                                                                have q1711 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1706 (Oom.dot (Int.ofNat 1) q1608 Oom.dotZ)))) _
                                                                                  (@Oom.Laws.L_leRow q1342 _ (@Oom.eq_le q1342 _ (@width_prod _ _ _ _ q1338 (@Signed.instFinitePin (cap c))))) q1710
                                                                                have q1712 := Oom.fuse_cancel _ _ _ _ _ _ q1576 q1706 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q1713 := Oom.fuse_both _ _ _ _ _ _ q1712 Oom.dotU (Int.negSucc 12) (Int.ofNat 13) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1714 := Oom.fuse_pos _ _ _ _ _ _ q1713 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero
                                                                                  (Oom.FM.Forward.toHolds _ _ q1711)
                                                                                let q1715 := Oom.L (q1342 + q1343)
                                                                                have q1716 := Oom.fuse_left _ _ _ _ _ _ q1331 q1706 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q1717 := Oom.fuse_cancel _ _ _ _ _ _ q1716 q1715 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1718 := Oom.fuse_both _ _ _ _ _ _ q1717 Oom.dotU (Int.ofNat 1) (Int.ofNat 14) (Int.negSucc 12) (@Eq.refl ℤ (Int.negSucc 12))
                                                                                have q1719 := Oom.fuse_neg _ _ _ _ _ _ q1718 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1714
                                                                                let q1720 := Oom.L (q1349 + q1349)
                                                                                let q1721 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1720 q1559)
                                                                                have q1722 := Oom.fuse_cancel _ _ _ _ _ _ q1367 q1720 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q1723 := Oom.fuse_both _ _ _ _ _ _ q1722 Oom.dotU (Int.ofNat 1) (Int.ofNat 13) (Int.negSucc 11) (@Eq.refl ℤ (Int.negSucc 11))
                                                                                have q1724 := Oom.fuse_neg _ _ _ _ _ _ q1723 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1557
                                                                                have q1725 := Oom.FM.Forward.lift2 (Oom.Miss false q1721) (Oom.Miss false q1721) _ (And.left (@Oom.Laws.L_add_up q1349 q1349 _ rfl)) q1724 q1724
                                                                                have q1726 := Oom.fuse_cancel _ _ _ _ _ _ q1432 q1720 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q1727 := Oom.fuse_both _ _ _ _ _ _ q1726 Oom.dotU (Int.negSucc 12) (Int.ofNat 13) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1728 := Oom.fuse_pos _ _ _ _ _ _ q1727 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero
                                                                                  (Oom.FM.Forward.toHolds _ _ q1725)
                                                                                let q1729 := Oom.L q1343
                                                                                have q1730 := Oom.fuse_left _ _ _ _ _ _ q1366 q1720 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q1731 := Oom.fuse_cancel _ _ _ _ _ _ q1730 q1729 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1732 := Oom.fuse_both _ _ _ _ _ _ q1731 Oom.dotU (Int.ofNat 0) (Int.ofNat 13) (Int.negSucc 12) (@Eq.refl ℤ (Int.negSucc 12))
                                                                                have q1733 := Oom.fuse_neg _ _ _ _ _ _ q1732 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1728
                                                                                have q1734 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1729 (Oom.dot (Int.ofNat 1) q1720 Oom.dotZ)))) _
                                                                                  (@Oom.Laws.L_leRow q1343 _ (@Oom.eq_le q1343 _ (@width_prod _ _ _ _ (@instFinitePinFin q1332) (@instFinitePinFin q1332)))) q1733
                                                                                have q1735 := Oom.fuse_cancel _ _ _ _ _ _ q1360 q1729 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q1736 := Oom.fuse_both _ _ _ _ _ _ q1735 Oom.dotU (Int.negSucc 12) (Int.ofNat 13) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1737 := Oom.fuse_pos _ _ _ _ _ _ q1736 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q720 (Oom.FM.Forward.toHolds _ _ q1734)
                                                                                have q1738 := Oom.fuse_left _ _ _ _ _ _ q1331 q1729 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q1739 := Oom.fuse_cancel _ _ _ _ _ _ q1738 q1715 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1740 := Oom.fuse_both _ _ _ _ _ _ q1739 Oom.dotU (Int.ofNat 1) (Int.ofNat 14) (Int.negSucc 12) (@Eq.refl ℤ (Int.negSucc 12))
                                                                                have q1741 := Oom.fuse_neg _ _ _ _ _ _ q1740 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1737
                                                                                have q1742 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1715 (Oom.dot (Int.ofNat 1) q1706 Oom.dotZ))))
                                                                                  (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1715 (Oom.dot (Int.ofNat 1) q1729 Oom.dotZ)))) _ (And.left q1344) q1719 q1741
                                                                                have q1743 := Oom.fuse_cancel _ _ _ _ _ _ q1576 q1715 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q1744 := Oom.fuse_both _ _ _ _ _ _ q1743 Oom.dotU (Int.negSucc 13) (Int.ofNat 14) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1745 := Oom.fuse_pos _ _ _ _ _ _ q1744 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero
                                                                                  (Oom.FM.Forward.toHolds _ _ q1742)
                                                                                have q1746 := Oom.fuse_left _ _ _ _ _ _ q1331 q1715 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q1747 := Oom.fuse_cancel _ _ _ _ _ _ q1746 q1333 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1748 := Oom.fuse_both _ _ _ _ _ _ q1747 Oom.dotU (Int.ofNat 0) (Int.ofNat 14) (Int.negSucc 13) (@Eq.refl ℤ (Int.negSucc 13))
                                                                                have q1749 := Oom.fuse_neg _ _ _ _ _ _ q1748 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1745
                                                                                have q1750 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1333 (Oom.dot
                                                                                  (Int.ofNat 1) q1715 Oom.dotZ)))) _ q1341 q1749
                                                                                have q1751 := Oom.fuse_cancel _ _ _ _ _ _ q1576 q1333 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q1752 := Oom.fuse_both _ _ _ _ _ _ q1751 Oom.dotU (Int.negSucc 13) (Int.ofNat 14) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1753 := Oom.fuse_pos _ _ _ _ _ _ q1752 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero
                                                                                  (Oom.FM.Forward.toHolds _ _ q1750)
                                                                                have q1754 := Oom.fuse_neg _ _ _ _ _ _ q1336 rfl rfl rfl false false q1753
                                                                                have q1755 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1310 (Oom.dot (Int.ofNat 1) q1333 Oom.dotZ)))) _
                                                                                  (@Oom.Laws.L_leRow q26 _ (@Oom.eq_le q26 _ (@Stamp.Key.bus_width _ _ _))) q1754
                                                                                have q1756 := Oom.fuse_pos _ _ _ _ _ _ q1315 rfl rfl rfl true _ q1330 (Oom.FM.Forward.toHolds _ _ q1755)
                                                                                have q1757 := Oom.fuse_left _ _ _ _ _ _ q24 q1310 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q1758 := Oom.fuse_cancel _ _ _ _ _ _ q1757 q27 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1759 := Oom.fuse_both _ _ _ _ _ _ q1758 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                                have q1760 := Oom.fuse_neg _ _ _ _ _ _ q1759 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1756
                                                                                have q1761 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q27 (Oom.dot (Int.ofNat 1) q1297 Oom.dotZ))))
                                                                                  (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q27 (Oom.dot (Int.ofNat 1) q1310 Oom.dotZ)))) _ (And.left
                                                                                  (@Oom.Laws.L_add_up q25 q26 _ rfl)) q1309 q1760
                                                                                have q1762 := Oom.fuse_pos _ _ _ _ _ _ q36 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1761)
                                                                                have q1763 := Oom.fuse_neg _ _ _ _ _ _ q31 rfl rfl rfl false false q1762
                                                                                have q1764 := Oom.fuse_left _ _ _ _ _ _ q32 q21 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q1765 := Oom.fuse_both _ _ _ _ _ _ q1764 q23 (Int.ofNat 21) (Int.negSucc 127) (Int.negSucc 106) rfl
                                                                                have q1766 := Oom.fuse_cancel _ _ _ _ _ _ q1765 q29 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                have q1767 := Oom.fuse_both _ _ _ _ _ _ q1766 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                                                                                have q1768 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 107) (Int.ofNat 1)
                                                                                have q1769 := Oom.fuse_left _ _ _ _ _ _ q1768 q21 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q1770 := Oom.fuse_right _ _ _ _ _ _ q1769 (Oom.V c.dS) (Int.negSucc 999999999999999999999999999999999999)
                                                                                  (Int.negSucc 106999999999999999999999999999999999999) rfl
                                                                                have q1771 := Oom.fuse_cancel _ _ _ _ _ _ q1770 q23 (Int.negSucc 106) (Int.ofNat 1) rfl
                                                                                have q1772 := Oom.fuse_both _ _ _ _ _ _ q1771 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) rfl
                                                                                have q1773 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 107000000000000000000000000000000000000) (Int.ofNat 1)
                                                                                have q1774 := Oom.fuse_both _ _ _ _ _ _ q1773 q21 (Int.ofNat 1) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                                                  (Int.negSucc 106999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998) rfl
                                                                                have q1775 := Oom.fuse_cancel _ _ _ _ _ _ q1774 (Oom.V c.dS) (Int.negSucc 106999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1776 := Oom.fuse_both _ _ _ _ _ _ q1775 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                                                                                have q1777 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 106999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                                  (Int.ofNat 106999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998999999999999999998)
                                                                                have q1778 := Oom.fuse_cancel _ _ _ _ _ _ q1777 q21 (Int.negSucc 106999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998)
                                                                                  (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1779 := @Eq.refl ℤ (Int.negSucc 106999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998999999999999999997)
                                                                                have q1780 := Oom.fuse_both _ _ _ _ _ _ q1778 Oom.dotU (Int.ofNat 2) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1779
                                                                                have q1781 := Oom.fuse_pos _ _ _ _ _ _ q1780 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q66
                                                                                have q1782 := Oom.fuse_pos _ _ _ _ _ _ q1776 rfl rfl rfl true _ q1781 q132
                                                                                have q1783 := Oom.fuse_pos _ _ _ _ _ _ q1772 rfl rfl rfl true _ q1782 q170
                                                                                have q1787 := Oom.fuse_right _ _ _ _ _ _ q20 q23 (Int.negSucc 127) (Int.ofNat 128) rfl
                                                                                have q1788 := Oom.fuse_left _ _ _ _ _ _ q1787 (Oom.L (word c)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q1789 := Oom.fuse_cancel _ _ _ _ _ _ q1788 q29 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q1790 := Oom.fuse_both _ _ _ _ _ _ q1789 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                let q1792 := Oom.L (c.p ^ shield 128)
                                                                                have q1793 := Oom.eq_le _ (word c) (@Eq.refl ℕ (c.p ^ shield 128 :))
                                                                                have q1795 := fun (q1791 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (word c)) (Oom.dot (Int.negSucc 0) q1792 Oom.dotZ)))) =>
                                                                                  Oom.Laws.L_leRow _ _ q1793 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q1792 _ _ _ rfl) q1791)
                                                                                have q1796 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.p ^ shield 128 :)) _ (shield_eq 128) (@Eq.refl Bool true)
                                                                                have q1797 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 128)
                                                                                have q1798 := Oom.fuse_right _ _ _ _ _ _ q1797 q23 (Int.negSucc 127) (Int.ofNat 1) rfl
                                                                                have q1799 := Oom.fuse_left _ _ _ _ _ _ q1798 q1107 (Int.negSucc 127) (Int.negSucc 0) rfl
                                                                                have q1800 := Oom.fuse_cancel _ _ _ _ _ _ q1799 q1792 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q1801 := Oom.fuse_both _ _ _ _ _ _ q1800 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                have q1804 := fun (q1802 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1107 (Oom.dot (Int.negSucc 0) (Oom.L q1113) Oom.dotZ)))) =>
                                                                                  Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.p_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q1107 _ _ rfl) q1802)
                                                                                have q1805 := Oom.fuse_right _ _ _ _ _ _ q20 q23 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                have q1806 := Oom.fuse_left _ _ _ _ _ _ q1805 (Oom.L q1113) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q1807 := Oom.fuse_cancel _ _ _ _ _ _ q1806 q1107 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q1808 := Oom.fuse_both _ _ _ _ _ _ q1807 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1809 := Oom.fuse_cancel _ _ _ _ _ _ q32 q23 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q1810 := Oom.fuse_cancel _ _ _ _ _ _ q1809 (Oom.L q1113) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                have q1811 := Oom.fuse_both _ _ _ _ _ _ q1810 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                have q1812 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q1113) (Oom.dot (Int.negSucc 0) q23 Oom.dotZ)))
                                                                                  (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ q1113))
                                                                                have q1813 := Oom.fuse_pos _ _ _ _ _ _ q1811 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1812
                                                                                have q1814 := Oom.fuse_neg _ _ _ _ _ _ q1808 rfl rfl rfl false false q1813
                                                                                have q1815 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1804 q1814)
                                                                                have q1816 := Oom.fuse_cancel _ _ _ _ _ _ q1809 q1107 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                have q1817 := Oom.fuse_both _ _ _ _ _ _ q1816 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                have q1818 := Oom.fuse_pos _ _ _ _ _ _ q1817 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1815
                                                                                have q1819 := Oom.fuse_neg _ _ _ _ _ _ q1801 rfl rfl rfl false false q1818
                                                                                have q1820 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1792 (Oom.dot
                                                                                  (Int.negSucc 127) q1107 Oom.dotZ)))) _ q1796 q1819
                                                                                have q1821 := Oom.fuse_cancel _ _ _ _ _ _ q32 q23 (Int.ofNat 128) (Int.negSucc 127) rfl
                                                                                have q1822 := Oom.fuse_cancel _ _ _ _ _ _ q1821 q1792 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                have q1823 := Oom.fuse_both _ _ _ _ _ _ q1822 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                have q1824 := Oom.fuse_pos _ _ _ _ _ _ q1823 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero
                                                                                  (Oom.FM.Forward.toHolds _ _ q1820)
                                                                                have q1825 := Oom.fuse_left _ _ _ _ _ _ q1787 q1792 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q1826 := Oom.fuse_cancel _ _ _ _ _ _ q1825 (Oom.L (word c)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q1827 := Oom.fuse_both _ _ _ _ _ _ q1826 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q1828 := Oom.fuse_neg _ _ _ _ _ _ q1827 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1824
                                                                                have q1829 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1795 q1828)
                                                                                have q1830 := Oom.fuse_cancel _ _ _ _ _ _ q1821 (Oom.L (word c)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                have q1831 := Oom.fuse_both _ _ _ _ _ _ q1830 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                have q1832 := Oom.fuse_pos _ _ _ _ _ _ q1831 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1829
                                                                                have q1833 := Oom.fuse_neg _ _ _ _ _ _ q1790 rfl rfl rfl true true q1832
                                                                                have q1837 := fun (q1 : Nat.lt (word c) q4) => have q1786 := (fun (q1784 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q29 (Oom.dot
                                                                                  (Int.negSucc 0) (Oom.L (word c)) Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q29 _ _ rfl) q1784) :);
                                                                                  have q1834 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1786 q1833) :);
                                                                                  have q1835 := (Oom.fuse_pos _ _ _ _ _ _ q1767 rfl rfl rfl false _ q1783 q1834 :);
                                                                                  (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q29 (Oom.dot
                                                                                     (Int.ofNat 1) q27 Oom.dotZ)))) _ q19 q1763 q1835 :)
                                                                                exact Nat.le_of_not_gt q1837)))
  have short : width t.Payload ≤ t.next.codeBits := by
    conv_rhs => rw [Format.codeBits, t.progress_next]
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := t.τ ^ shield 100
     let q3 := q2 * f.progress
     let q4 := q3 * c.p ^ 20
     let q5 := t.g.C
     let q6 := t.g.market.S
     let q7 := Format.codeBits f
     let q8 := t.g.market.A
     let q9 := width ((Bool × (q5.ty → q6.ty × ((Layout t.g t.k f.D.ty × (Bool → Routes t.g t.k f.D.ty t.D.ty)) × (Vec t.k → Fin q7 → Bool)) × Stamp.Key q8.ty (cap c) (cap c))) × Fin (cap c))
     have q11 := @Layout.bus_pin t.g t.k _ (@Finite.of_fintype f.D.ty f.D.fin)
     have q13 := @Routes.bus_pin t.g t.k _ _ (@Finite.of_fintype f.D.ty f.D.fin) _ (Circuit.instFinitePinTy t.D)
     have q14 := @instFinitePinForall _ _ _ Bool.instFinite (fun (q12 : Bool) => q13)
     have q16 := @Nat.instNeZeroSucc 1
     have q17 := fun (q15 : Fin t.k) => @Finite.of_fintype (ZMod 2) (ZMod.fintype 2)
     have q18 := @Pi.finite _ _ (@Finite.of_fintype (Fin t.k) (Fin.fintype t.k)) q17
     have q21 := @instFinitePinForall _ _ _ (@Finite.of_fintype (Fin q7) (Fin.fintype q7)) (fun (q20 : Fin q7) => instFinitePinBool)
     have q22 := @instFinitePinForall _ _ _ q18 (fun (q19 : Vec t.k) => q21)
     have q23 := @instFinitePinProd _ _ _ _ (@instFinitePinProd _ _ _ _ q11 q14) q22
     have q24 := @Stamp.Key.bus_pin _ (@Finite.of_fintype q8.ty q8.fin) (cap c) (cap c)
     have q25 := @instFinitePinProd _ _ _ _ (Circuit.instFinitePinTy q6) (@instFinitePinProd _ _ _ _ q23 q24)
     have q26 := @instFinitePinForall _ _ _ (@Finite.of_fintype q5.ty q5.fin) (fun (q10 : q5.ty) => q25)
     have q27 := @width_prod _ _ _ _ (@instFinitePinProd _ _ _ _ instFinitePinBool q26) (@instFinitePinFin (cap c))
     have q28 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
     let q29 := Oom.V c.dp
     have q30 := Oom.fuse_right _ _ _ _ _ _ q28 q29 (Int.ofNat 20) (Int.negSucc 19) rfl
     let q31 := Oom.L f.progress
     have q32 := Oom.fuse_right _ _ _ _ _ _ q30 q31 (Int.ofNat 1) (Int.negSucc 0) rfl
     let q33 := Oom.L t.τ
     have q34 := Oom.fuse_right _ _ _ _ _ _ q32 q33 (Int.ofNat 2) (Int.negSucc 1) rfl
     let q35 := width (Bool × (q5.ty → q6.ty × ((Layout t.g t.k f.D.ty × (Bool → Routes t.g t.k f.D.ty t.D.ty)) × (Vec t.k → Fin q7 → Bool)) × Stamp.Key q8.ty (cap c) (cap c)))
     let q36 := width (Fin (cap c))
     let q37 := Oom.L (q35 + q36)
     have q38 := Oom.fuse_left _ _ _ _ _ _ q34 q37 (Int.ofNat 1) (Int.ofNat 1) rfl
     let q39 := Oom.L q9
     have q40 := Oom.fuse_cancel _ _ _ _ _ _ q38 q39 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q41 := Oom.fuse_both _ _ _ _ _ _ q40 Oom.dotU (Int.ofNat 0) (Int.ofNat 5) (Int.negSucc 4) rfl
     have q42 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
     have q43 := Oom.fuse_cancel _ _ _ _ _ _ q42 q29 (Int.negSucc 19) (Int.ofNat 20) rfl
     have q44 := Oom.fuse_cancel _ _ _ _ _ _ q43 q31 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q45 := Oom.fuse_cancel _ _ _ _ _ _ q44 q33 (Int.negSucc 1) (Int.ofNat 2) rfl
     have q46 := Oom.fuse_cancel _ _ _ _ _ _ q45 q37 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q47 := Oom.fuse_both _ _ _ _ _ _ q46 Oom.dotU (Int.negSucc 4) (Int.ofNat 5) (Int.ofNat 0) rfl
     let q48 := width (q5.ty → q6.ty × ((Layout t.g t.k f.D.ty × (Bool → Routes t.g t.k f.D.ty t.D.ty)) × (Vec t.k → Fin q7 → Bool)) × Stamp.Key q8.ty (cap c) (cap c))
     have q49 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (width Bool + q48))
     have q50 := Oom.fuse_left _ _ _ _ _ _ q42 q29 (Int.negSucc 19) (Int.negSucc 19) rfl
     have q51 := Oom.fuse_left _ _ _ _ _ _ q50 q31 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q52 := Oom.fuse_left _ _ _ _ _ _ q51 q33 (Int.negSucc 1) (Int.negSucc 1) rfl
     have q53 := Oom.fuse_cancel _ _ _ _ _ _ q52 (Oom.L (width Bool)) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q54 := Oom.fuse_both _ _ _ _ _ _ q53 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) rfl
     have q55 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 1)
     have q56 := Oom.fuse_left _ _ _ _ _ _ q55 q29 (Int.negSucc 19) (Int.negSucc 19) rfl
     have q57 := Oom.fuse_left _ _ _ _ _ _ q56 q31 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q58 := Oom.fuse_cancel _ _ _ _ _ _ q57 q33 (Int.negSucc 1) (Int.ofNat 1) rfl
     have q59 := Oom.fuse_both _ _ _ _ _ _ q58 Oom.dotU (Int.negSucc 2) (Int.negSucc 18) (Int.negSucc 40) rfl
     have q60 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 20) (Int.ofNat 1)
     have q61 := Oom.fuse_right _ _ _ _ _ _ q60 (Oom.V c.dS) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 19999999999999999999999999999999999999) rfl
     have q62 := Oom.fuse_cancel _ _ _ _ _ _ q61 q29 (Int.negSucc 19) (Int.ofNat 1) rfl
     have q63 := Oom.fuse_both _ _ _ _ _ _ q62 Oom.dotU (Int.negSucc 40) (Int.ofNat 0) (Int.negSucc 40) (@Eq.refl ℤ (Int.negSucc 40))
     have q64 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 20000000000000000000000000000000000000) (Int.ofNat 1)
     let q65 := Oom.V c.M
     have q66 := Oom.fuse_right _ _ _ _ _ _ q64 q65 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 19999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
     have q67 := Oom.fuse_cancel _ _ _ _ _ _ q66 (Oom.V c.dS) (Int.negSucc 19999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q68 := Oom.fuse_both _ _ _ _ _ _ q67 Oom.dotU (Int.negSucc 40) (Int.ofNat 0) (Int.negSucc 40) (@Eq.refl ℤ (Int.negSucc 40))
     have q71 := fun (q69 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q65 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.M_lower c)
       (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q65 _ _ rfl) q69)
     have q72 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
     have q73 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q72)
     have q74 := Oom.fuse_cancel _ _ _ _ _ _ q42 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q75 := Oom.fuse_both _ _ _ _ _ _ q74 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
     have q76 := Oom.fuse_pos _ _ _ _ _ _ q75 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q73
     have q77 := Oom.fuse_left _ _ _ _ _ _ q28 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q78 := Oom.fuse_cancel _ _ _ _ _ _ q77 q65 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q79 := Oom.fuse_both _ _ _ _ _ _ q78 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
     have q80 := Oom.fuse_neg _ _ _ _ _ _ q79 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q76
     have q81 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q71 q80)
     have q82 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
       (Int.ofNat 20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041)
     have q83 := Oom.fuse_cancel _ _ _ _ _ _ q82 q65 (Int.negSucc 19999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q84 := @Eq.refl ℤ (Int.negSucc 20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040)
     have q85 := Oom.fuse_both _ _ _ _ _ _ q83 Oom.dotU (Int.negSucc 40) (Int.negSucc 999999999999999999) (Int.negSucc 0) q84
     have q86 := Oom.fuse_pos _ _ _ _ _ _ q85 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q81
     let q88 := Oom.V (shield 1000000000000000000 * c.R)
     have q90 := fun (q87 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) q88 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dS_lower c) (@Oom.Order.restore _ _ _ _
       (@Oom.Order.step _ _ q88 _ _ _ rfl) q87)
     have q91 := Oom.fuse_right _ _ _ _ _ _ q28 q65 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) rfl
     have q92 := Oom.fuse_left _ _ _ _ _ _ q91 q88 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q93 := Oom.fuse_cancel _ _ _ _ _ _ q92 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q94 := Oom.fuse_both _ _ _ _ _ _ q93 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q95 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
     have q96 := Oom.fuse_right _ _ _ _ _ _ q95 q65 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
     have q97 := Oom.fuse_left _ _ _ _ _ _ q96 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
     have q98 := Oom.fuse_cancel _ _ _ _ _ _ q97 q88 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q99 := Oom.fuse_both _ _ _ _ _ _ q98 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     let q101 := Oom.V (shield 1000000000000000000 * c.R0)
     have q103 := fun (q100 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) q101 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R_lower c) (@Oom.Order.restore _ _ _ _
       (@Oom.Order.step _ _ q101 _ _ _ rfl) q100)
     have q104 := Oom.fuse_right _ _ _ _ _ _ q28 q65 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
     have q105 := Oom.fuse_left _ _ _ _ _ _ q104 q101 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q106 := Oom.fuse_cancel _ _ _ _ _ _ q105 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q107 := Oom.fuse_both _ _ _ _ _ _ q106 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q108 := Oom.fuse_right _ _ _ _ _ _ q95 q65 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
     have q109 := Oom.fuse_left _ _ _ _ _ _ q108 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
     have q110 := Oom.fuse_cancel _ _ _ _ _ _ q109 q101 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q111 := Oom.fuse_both _ _ _ _ _ _ q110 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q114 := fun (q112 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.M)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R0_lower c)
       (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q112)
     have q115 := Oom.fuse_right _ _ _ _ _ _ q28 q65 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
     have q116 := Oom.fuse_left _ _ _ _ _ _ q115 (Oom.V (shield 1000000000000000000 * c.M)) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q117 := Oom.fuse_cancel _ _ _ _ _ _ q116 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q118 := Oom.fuse_both _ _ _ _ _ _ q117 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q119 := Oom.fuse_cancel _ _ _ _ _ _ q42 q65 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
     have q120 := Oom.fuse_cancel _ _ _ _ _ _ q119 (Oom.V (shield 1000000000000000000 * c.M)) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q121 := Oom.fuse_both _ _ _ _ _ _ q120 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q122 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.M)) (Oom.dot (Int.negSucc 999999999999999999) q65 Oom.dotZ)))
       (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
     have q123 := Oom.fuse_pos _ _ _ _ _ _ q121 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q122
     have q124 := Oom.fuse_neg _ _ _ _ _ _ q118 rfl rfl rfl false false q123
     have q125 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q114 q124)
     have q126 := Oom.fuse_cancel _ _ _ _ _ _ q119 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q127 := Oom.fuse_both _ _ _ _ _ _ q126 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q128 := Oom.fuse_pos _ _ _ _ _ _ q127 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q125
     have q129 := Oom.fuse_neg _ _ _ _ _ _ q111 rfl rfl rfl false false q128
     have q130 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q101 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R0) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
       (shield_eq 1000000000000000000)) q129
     have q131 := Oom.fuse_cancel _ _ _ _ _ _ q42 q65 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
     have q132 := Oom.fuse_cancel _ _ _ _ _ _ q131 q101 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q133 := Oom.fuse_both _ _ _ _ _ _ q132 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q134 := Oom.fuse_pos _ _ _ _ _ _ q133 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q130)
     have q135 := Oom.fuse_neg _ _ _ _ _ _ q107 rfl rfl rfl false false q134
     have q136 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q103 q135)
     have q137 := Oom.fuse_cancel _ _ _ _ _ _ q131 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q138 := Oom.fuse_both _ _ _ _ _ _ q137 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q139 := Oom.fuse_pos _ _ _ _ _ _ q138 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q136
     have q140 := Oom.fuse_neg _ _ _ _ _ _ q99 rfl rfl rfl false false q139
     have q141 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q88 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
       (shield_eq 1000000000000000000)) q140
     have q142 := Oom.fuse_cancel _ _ _ _ _ _ q42 q65 (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
     have q143 := Oom.fuse_cancel _ _ _ _ _ _ q142 q88 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q144 := Oom.fuse_both _ _ _ _ _ _ q143 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q145 := Oom.fuse_pos _ _ _ _ _ _ q144 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q141)
     have q146 := Oom.fuse_neg _ _ _ _ _ _ q94 rfl rfl rfl false false q145
     have q147 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q90 q146)
     have q148 := Oom.fuse_pos _ _ _ _ _ _ q68 rfl rfl rfl true _ q86 q147
     let q150 := Oom.V (shield 1000000000000000000 * c.S)
     have q152 := fun (q149 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q29 (Oom.dot (Int.negSucc 0) q150 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dp_lower c) (@Oom.Order.restore _ _ _ _
       (@Oom.Order.step _ _ q150 q29 _ _ rfl) q149)
     have q153 := Oom.fuse_right _ _ _ _ _ _ q28 (Oom.V c.dS) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
     have q154 := Oom.fuse_left _ _ _ _ _ _ q153 q150 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q155 := Oom.fuse_cancel _ _ _ _ _ _ q154 q29 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q156 := Oom.fuse_both _ _ _ _ _ _ q155 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q157 := Oom.fuse_right _ _ _ _ _ _ q95 (Oom.V c.dS) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
     have q158 := Oom.fuse_left _ _ _ _ _ _ q157 (Oom.V c.S) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
     have q159 := Oom.fuse_cancel _ _ _ _ _ _ q158 q150 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q160 := Oom.fuse_both _ _ _ _ _ _ q159 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q163 := fun (q161 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.S) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.dS)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.S_lower c)
       (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q161)
     have q164 := Oom.fuse_right _ _ _ _ _ _ q28 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
     have q165 := Oom.fuse_left _ _ _ _ _ _ q164 (Oom.V (shield 1000000000000000000 * c.dS)) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q166 := Oom.fuse_cancel _ _ _ _ _ _ q165 (Oom.V c.S) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q167 := Oom.fuse_both _ _ _ _ _ _ q166 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q168 := Oom.fuse_cancel _ _ _ _ _ _ q42 (Oom.V c.dS) (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
     have q169 := Oom.fuse_cancel _ _ _ _ _ _ q168 (Oom.V (shield 1000000000000000000 * c.dS)) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q170 := Oom.fuse_both _ _ _ _ _ _ q169 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q171 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.dS)) (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dS) Oom.dotZ)))
       (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
     have q172 := Oom.fuse_pos _ _ _ _ _ _ q170 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q171
     have q173 := Oom.fuse_neg _ _ _ _ _ _ q167 rfl rfl rfl false false q172
     have q174 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q163 q173)
     have q175 := Oom.fuse_cancel _ _ _ _ _ _ q168 (Oom.V c.S) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q176 := Oom.fuse_both _ _ _ _ _ _ q175 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q177 := Oom.fuse_pos _ _ _ _ _ _ q176 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q174
     have q178 := Oom.fuse_neg _ _ _ _ _ _ q160 rfl rfl rfl false false q177
     have q179 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q150 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.S) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
       (shield_eq 1000000000000000000)) q178
     have q180 := Oom.fuse_cancel _ _ _ _ _ _ q42 (Oom.V c.dS) (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
     have q181 := Oom.fuse_cancel _ _ _ _ _ _ q180 q150 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q182 := Oom.fuse_both _ _ _ _ _ _ q181 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q183 := Oom.fuse_pos _ _ _ _ _ _ q182 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q179)
     have q184 := Oom.fuse_neg _ _ _ _ _ _ q156 rfl rfl rfl false false q183
     have q185 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q152 q184)
     have q186 := Oom.fuse_pos _ _ _ _ _ _ q63 rfl rfl rfl true _ q148 q185
     have q189 := fun (q187 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q31 (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (@Format.started c f) (@Oom.Order.restore _ _ _ _
       (@Oom.Order.step _ _ _ q31 _ _ rfl) q187)
     have q190 := Oom.fuse_left _ _ _ _ _ _ q28 (Oom.L 1) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q191 := Oom.fuse_cancel _ _ _ _ _ _ q190 q31 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q192 := Oom.fuse_both _ _ _ _ _ _ q191 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q193 := Oom.fuse_cancel _ _ _ _ _ _ q42 (Oom.L 1) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q194 := Oom.fuse_both _ _ _ _ _ _ q193 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q195 := Oom.fuse_pos _ _ _ _ _ _ q194 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 1 rfl 0 (@Eq.refl Bool true)))
     have q196 := Oom.fuse_neg _ _ _ _ _ _ q192 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q195
     have q197 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q189 q196)
     have q198 := Oom.fuse_cancel _ _ _ _ _ _ q50 q31 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q199 := Oom.fuse_both _ _ _ _ _ _ q198 Oom.dotU (Int.negSucc 40) (Int.ofNat 0) (Int.negSucc 40) rfl
     have q200 := Oom.fuse_pos _ _ _ _ _ _ q199 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q186 q197
     have q203 := fun (q201 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q33 (Oom.dot (Int.negSucc 0) (Oom.L (shield 1000000)) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (@ample c f t) (@Oom.Order.restore _ _ _ _
       (@Oom.Order.step _ _ _ q33 _ _ rfl) q201)
     have q204 := Oom.fuse_cancel _ _ _ _ _ _ q42 (Oom.L (shield 1000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q205 := Oom.fuse_both _ _ _ _ _ _ q204 Oom.dotU (Int.ofNat 19) (Int.negSucc 18) (Int.ofNat 0) rfl
     have q206 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 18) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 1000000)) Oom.dotZ)) (Oom.Laws.L_num_lo _ _ (shield_eq 1000000) 19 rfl)
     have q207 := Oom.fuse_pos _ _ _ _ _ _ q205 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q206
     have q208 := Oom.fuse_left _ _ _ _ _ _ q28 (Oom.L (shield 1000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q209 := Oom.fuse_cancel _ _ _ _ _ _ q208 q33 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q210 := Oom.fuse_both _ _ _ _ _ _ q209 Oom.dotU (Int.ofNat 0) (Int.negSucc 18) (Int.ofNat 19) (@Eq.refl ℤ (Int.ofNat 19))
     have q211 := Oom.fuse_neg _ _ _ _ _ _ q210 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q207
     have q212 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q203 q211)
     have q213 := Oom.fuse_pos _ _ _ _ _ _ q59 rfl rfl rfl true _ q200 q212
     have q214 := Oom.fuse_left _ _ _ _ _ _ q28 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q215 := Oom.fuse_cancel _ _ _ _ _ _ q214 (Oom.L (width Bool)) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q216 := Oom.fuse_both _ _ _ _ _ _ q215 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q217 := Oom.fuse_cancel _ _ _ _ _ _ q42 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q218 := Oom.fuse_both _ _ _ _ _ _ q217 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q219 := Oom.fuse_pos _ _ _ _ _ _ q218 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 1 rfl 0 (@Eq.refl Bool true)))
     have q220 := Oom.fuse_neg _ _ _ _ _ _ q216 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q219
     have q221 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (width Bool)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ width_bool)) q220
     have q222 := Oom.fuse_pos _ _ _ _ _ _ q54 rfl rfl rfl true _ q213 (Oom.FM.Forward.toHolds _ _ q221)
     let q223 := Oom.L (width Bool + q48)
     have q224 := Oom.fuse_left _ _ _ _ _ _ q34 (Oom.L (width Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q225 := Oom.fuse_cancel _ _ _ _ _ _ q224 q223 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q226 := Oom.fuse_both _ _ _ _ _ _ q225 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
     have q227 := Oom.fuse_neg _ _ _ _ _ _ q226 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q222
     let q229 := width (q6.ty × ((Layout t.g t.k f.D.ty × (Bool → Routes t.g t.k f.D.ty t.D.ty)) × (Vec t.k → Fin q7 → Bool)) × Stamp.Key q8.ty (cap c) (cap c))
     let q230 := peak fun (i : q5.ty) => q229
     let q231 := Oom.L (Nat.card q5.ty * q230)
     let q232 := Oom.L q230
     have q235 := fun (q228 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q231 (Oom.dot (Int.ofNat 1) q232 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card q5.ty)) Oom.dotZ))))) (q233 : Oom.Miss false (Oom.dot
       (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q231 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ q230 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q231 _ _ _ (@Oom.Order.step _ _ _ q232 _ _ rfl) rfl) q228) q233
     have q236 := Oom.fuse_left _ _ _ _ _ _ q34 (Oom.L (Nat.card q5.ty)) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q237 := Oom.fuse_left _ _ _ _ _ _ q236 q232 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
     have q238 := Oom.fuse_cancel _ _ _ _ _ _ q237 q231 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q239 := Oom.fuse_both _ _ _ _ _ _ q238 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
     have q240 := Oom.fuse_both _ _ _ _ _ _ q44 q33 (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q241 := Oom.fuse_left _ _ _ _ _ _ q240 (Oom.L (Nat.card q5.ty)) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
     have q242 := Oom.fuse_cancel _ _ _ _ _ _ q241 q232 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q243 := Oom.fuse_both _ _ _ _ _ _ q242 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q244 := Oom.fuse_cancel _ _ _ _ _ _ q42 q33 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q245 := Oom.fuse_cancel _ _ _ _ _ _ q244 (Oom.L (Nat.card q5.ty)) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q246 := Oom.fuse_both _ _ _ _ _ _ q245 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q247 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card q5.ty)) (Oom.dot (Int.ofNat 1) q33 Oom.dotZ))) (Oom.Laws.L_leRow _ _ (@seats c f t))
     have q248 := Oom.fuse_pos _ _ _ _ _ _ q246 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q247
     have q250 := Oom.Laws.L_leRow _ _ (peak_le (fun (q249 : q5.ty) => Nat.le_refl q229))
     let q251 := Oom.L q229
     have q252 := Oom.fuse_right _ _ _ _ _ _ q32 q33 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q253 := Oom.fuse_left _ _ _ _ _ _ q252 q251 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
     have q254 := Oom.fuse_cancel _ _ _ _ _ _ q253 q232 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q255 := Oom.fuse_both _ _ _ _ _ _ q254 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
     let q256 := width q6.ty
     let q257 := width (((Layout t.g t.k f.D.ty × (Bool → Routes t.g t.k f.D.ty t.D.ty)) × (Vec t.k → Fin q7 → Bool)) × Stamp.Key q8.ty (cap c) (cap c))
     have q258 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q256 + q257))
     have q259 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2)
     have q260 := Oom.fuse_left _ _ _ _ _ _ q259 q29 (Int.negSucc 19) (Int.negSucc 9) rfl
     have q261 := Oom.fuse_cancel _ _ _ _ _ _ q260 q31 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q262 := Oom.fuse_both _ _ _ _ _ _ q261 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 0) rfl
     have q263 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10) (Int.ofNat 1)
     have q264 := Oom.fuse_right _ _ _ _ _ _ q263 (Oom.V c.dS) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 9999999999999999999999999999999999999) rfl
     have q265 := Oom.fuse_cancel _ _ _ _ _ _ q264 q29 (Int.negSucc 9) (Int.ofNat 1) rfl
     have q266 := Oom.fuse_both _ _ _ _ _ _ q265 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q267 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000000000000000000) (Int.ofNat 1)
     have q268 := Oom.fuse_right _ _ _ _ _ _ q267 q65 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
     have q269 := Oom.fuse_cancel _ _ _ _ _ _ q268 (Oom.V c.dS) (Int.negSucc 9999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q270 := Oom.fuse_both _ _ _ _ _ _ q269 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q271 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
       (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
     have q272 := Oom.fuse_cancel _ _ _ _ _ _ q271 q65 (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q273 := @Eq.refl ℤ (Int.negSucc 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
     have q274 := Oom.fuse_both _ _ _ _ _ _ q272 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q273
     have q275 := Oom.fuse_pos _ _ _ _ _ _ q274 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q81
     have q276 := Oom.fuse_pos _ _ _ _ _ _ q270 rfl rfl rfl true _ q275 q147
     have q277 := Oom.fuse_pos _ _ _ _ _ _ q266 rfl rfl rfl true _ q276 q185
     have q278 := Oom.fuse_pos _ _ _ _ _ _ q262 rfl rfl rfl true _ q277 q197
     let q279 := Oom.L q256
     have q280 := Oom.fuse_right _ _ _ _ _ _ q28 q33 (Int.ofNat 1) (Int.negSucc 0) rfl
     let q281 := Oom.L (Nat.clog 2 (Nat.card q6.ty))
     have q282 := Oom.fuse_left _ _ _ _ _ _ q280 q281 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q283 := Oom.fuse_cancel _ _ _ _ _ _ q282 q279 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q284 := Oom.fuse_both _ _ _ _ _ _ q283 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q285 := Oom.fuse_cancel _ _ _ _ _ _ q244 (Oom.L (Nat.card q6.ty)) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q286 := Oom.fuse_both _ _ _ _ _ _ q285 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q287 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card q6.ty)) (Oom.dot (Int.ofNat 1) q33 Oom.dotZ))) (Oom.Laws.L_leRow _ _ (@sites c f t))
     have q288 := Oom.fuse_pos _ _ _ _ _ _ q286 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q287
     have q289 := Oom.fuse_left _ _ _ _ _ _ q280 (Oom.L (Nat.card q6.ty)) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q290 := Oom.fuse_cancel _ _ _ _ _ _ q289 q281 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q291 := Oom.fuse_both _ _ _ _ _ _ q290 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q292 := Oom.fuse_neg _ _ _ _ _ _ q291 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q288
     have q293 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q281 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card q6.ty)) Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.C.self _)) q292
     have q294 := Oom.fuse_cancel _ _ _ _ _ _ q244 q281 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q295 := Oom.fuse_both _ _ _ _ _ _ q294 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q296 := Oom.fuse_pos _ _ _ _ _ _ q295 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q293)
     have q297 := Oom.fuse_neg _ _ _ _ _ _ q284 rfl rfl rfl false false q296
     have q298 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q279 (Oom.dot (Int.ofNat 1) q281 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q256 _ (@Oom.eq_le q256 _ (@Circuit.width_alpha q6))) q297
     have q299 := Oom.fuse_cancel _ _ _ _ _ _ q51 q33 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q300 := Oom.fuse_cancel _ _ _ _ _ _ q299 q279 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q301 := Oom.fuse_both _ _ _ _ _ _ q300 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
     have q302 := Oom.fuse_pos _ _ _ _ _ _ q301 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q278 (Oom.FM.Forward.toHolds _ _ q298)
     let q303 := Oom.L (q256 + q257)
     have q304 := Oom.fuse_left _ _ _ _ _ _ q252 q279 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q305 := Oom.fuse_cancel _ _ _ _ _ _ q304 q303 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q306 := Oom.fuse_both _ _ _ _ _ _ q305 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
     have q307 := Oom.fuse_neg _ _ _ _ _ _ q306 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q302
     let q308 := width ((Layout t.g t.k f.D.ty × (Bool → Routes t.g t.k f.D.ty t.D.ty)) × (Vec t.k → Fin q7 → Bool))
     let q309 := width (Stamp.Key q8.ty (cap c) (cap c))
     have q310 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q308 + q309))
     let q311 := width (Layout t.g t.k f.D.ty × (Bool → Routes t.g t.k f.D.ty t.D.ty))
     let q312 := width (Vec t.k → Fin q7 → Bool)
     have q313 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q311 + q312))
     have q314 := Oom.fuse_right _ _ _ _ _ _ q42 q65 (Int.ofNat 2) (Int.ofNat 2) rfl
     have q315 := Oom.fuse_left _ _ _ _ _ _ q314 q29 (Int.negSucc 19) (Int.negSucc 19) rfl
     have q316 := Oom.fuse_left _ _ _ _ _ _ q315 q31 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q317 := Oom.fuse_cancel _ _ _ _ _ _ q316 q33 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     let q318 := Oom.L q311
     have q319 := Oom.fuse_cancel _ _ _ _ _ _ q317 q318 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q320 := Oom.fuse_both _ _ _ _ _ _ q319 Oom.dotU (Int.ofNat 0) (Int.ofNat 6) (Int.ofNat 6) rfl
     have q321 := Oom.fuse_left _ _ _ _ _ _ q259 q65 (Int.ofNat 2) (Int.ofNat 1) rfl
     have q322 := Oom.fuse_left _ _ _ _ _ _ q321 q29 (Int.negSucc 19) (Int.negSucc 9) rfl
     have q323 := Oom.fuse_cancel _ _ _ _ _ _ q322 q31 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q324 := Oom.fuse_both _ _ _ _ _ _ q323 Oom.dotU (Int.ofNat 6) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 6))
     have q325 := Oom.fuse_left _ _ _ _ _ _ q263 q65 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q326 := Oom.fuse_right _ _ _ _ _ _ q325 (Oom.V c.dS) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 9999999999999999999999999999999999999) rfl
     have q327 := Oom.fuse_cancel _ _ _ _ _ _ q326 q29 (Int.negSucc 9) (Int.ofNat 1) rfl
     have q328 := Oom.fuse_both _ _ _ _ _ _ q327 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
     have q329 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000000000000000000) (Int.ofNat 3)
     have q330 := Oom.fuse_both _ _ _ _ _ _ q329 q65 (Int.ofNat 1) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
       (Int.negSucc 3333333333333333333333333333333333333333333333333333333333333333333333333333333333333333332) rfl
     have q331 := Oom.fuse_cancel _ _ _ _ _ _ q330 (Oom.V c.dS) (Int.negSucc 9999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q332 := Oom.fuse_both _ _ _ _ _ _ q331 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 3))
     have q333 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 3333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333)
       (Int.ofNat 3333333333333333333333333333333333333333333333333333333333333333333333333333333333333333332999999999999999999)
     have q334 := Oom.fuse_cancel _ _ _ _ _ _ q333 q65 (Int.negSucc 3333333333333333333333333333333333333333333333333333333333333333333333333333333333333333332) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q335 := @Eq.refl ℤ (Int.negSucc 3333333333333333333333333333333333333333333333333333333333333333333333333333333333333333332999999999999999998)
     have q336 := Oom.fuse_both _ _ _ _ _ _ q334 Oom.dotU (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 0) q335
     have q337 := Oom.fuse_pos _ _ _ _ _ _ q336 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q81
     have q338 := Oom.fuse_pos _ _ _ _ _ _ q332 rfl rfl rfl true _ q337 q147
     have q339 := Oom.fuse_pos _ _ _ _ _ _ q328 rfl rfl rfl true _ q338 q185
     have q340 := Oom.fuse_pos _ _ _ _ _ _ q324 rfl rfl rfl true _ q339 q197
     have q341 := Oom.fuse_right _ _ _ _ _ _ q28 q65 (Int.ofNat 2) (Int.negSucc 1) rfl
     have q342 := Oom.fuse_right _ _ _ _ _ _ q341 q33 (Int.ofNat 1) (Int.negSucc 0) rfl
     let q343 := width (Layout t.g t.k f.D.ty)
     let q344 := width (Bool → Routes t.g t.k f.D.ty t.D.ty)
     let q345 := Oom.L (q343 + q344)
     have q346 := Oom.fuse_left _ _ _ _ _ _ q342 q345 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q347 := Oom.fuse_cancel _ _ _ _ _ _ q346 q318 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q348 := Oom.fuse_both _ _ _ _ _ _ q347 Oom.dotU (Int.ofNat 0) (Int.ofNat 6) (Int.negSucc 5) rfl
     have q349 := Oom.fuse_cancel _ _ _ _ _ _ q42 q65 (Int.negSucc 1) (Int.ofNat 2) rfl
     have q350 := Oom.fuse_cancel _ _ _ _ _ _ q349 q33 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q351 := Oom.fuse_cancel _ _ _ _ _ _ q350 q345 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q352 := Oom.fuse_both _ _ _ _ _ _ q351 Oom.dotU (Int.negSucc 5) (Int.ofNat 6) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q353 := Oom.fuse_both _ _ _ _ _ _ q42 q65 (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q354 := Oom.fuse_both _ _ _ _ _ _ q353 q33 (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 1) rfl
     let q355 := Oom.L q343
     have q356 := Oom.fuse_cancel _ _ _ _ _ _ q354 q355 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q357 := Oom.fuse_both _ _ _ _ _ _ q356 Oom.dotU (Int.negSucc 4) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
     have q358 := Oom.fuse_right _ _ _ _ _ _ q28 q65 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q359 := Oom.fuse_left _ _ _ _ _ _ q358 (Oom.L c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q360 := Oom.fuse_cancel _ _ _ _ _ _ q359 q33 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q361 := Oom.fuse_both _ _ _ _ _ _ q360 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q362 := Oom.fuse_cancel _ _ _ _ _ _ q42 q65 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q363 := Oom.fuse_cancel _ _ _ _ _ _ q362 (Oom.L (2 ^ c.M) :) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q364 := Oom.fuse_both _ _ _ _ _ _ q363 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q365 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.M :))
     have q366 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.M)) (Oom.dot (Int.ofNat 1) q65 Oom.dotZ)) :) q365
     have q367 := Oom.fuse_pos _ _ _ _ _ _ q364 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q366
     have q368 := Oom.fuse_left _ _ _ _ _ _ q358 (Oom.L (2 ^ c.M) :) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q369 := Oom.fuse_cancel _ _ _ _ _ _ q368 (Oom.L c.M) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q370 := Oom.fuse_both _ _ _ _ _ _ q369 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q371 := Oom.fuse_neg _ _ _ _ _ _ q370 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q367
     have q372 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.M) (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.M)) Oom.dotZ))) :) _ (Oom.Laws.L_leRow _ _ (Scale.M_upper c)) q371
     have q373 := Oom.fuse_cancel _ _ _ _ _ _ q362 (Oom.L c.M) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q374 := Oom.fuse_both _ _ _ _ _ _ q373 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q375 := Oom.fuse_pos _ _ _ _ _ _ q374 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q372)
     have q376 := Oom.fuse_neg _ _ _ _ _ _ q361 rfl rfl rfl false false q375
     let q377 := Oom.dot (Int.ofNat 1) (Oom.L c.M) Oom.dotZ
     have q378 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q33 q377))) _ (Oom.Laws.L_leRow _ _ (@small c f t)) q376
     have q379 := Oom.fuse_cancel _ _ _ _ _ _ q259 q65 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q380 := Oom.fuse_cancel _ _ _ _ _ _ q379 q33 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q381 := Oom.fuse_both _ _ _ _ _ _ q380 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 0) rfl
     have q382 := Oom.fuse_pos _ _ _ _ _ _ q381 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q378)
     have q383 := Oom.fuse_right _ _ _ _ _ _ q358 q33 (Int.ofNat 2) (Int.negSucc 1) rfl
     let q384 := Oom.L (width ((Vec t.k → Bool) × (Vec t.k → q6.ty) × (Vec t.k → f.D.ty × Bool → q6.ty)))
     have q385 := Oom.fuse_left _ _ _ _ _ _ q383 q384 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q386 := Oom.fuse_cancel _ _ _ _ _ _ q385 q355 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q387 := Oom.fuse_both _ _ _ _ _ _ q386 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
     have q389 := @instFinitePinForall _ _ _ q18 (fun (q388 : Vec t.k) => instFinitePinBool)
     have q391 := fun (q390 : Vec t.k) => Circuit.instFinitePinTy q6
     have q393 := @Finite.instProd _ _ (@Finite.of_fintype f.D.ty f.D.fin) Bool.instFinite
     have q395 := fun (q394 : f.D.ty × Bool) => Circuit.instFinitePinTy q6
     have q396 := fun (q392 : Vec t.k) => @instFinitePinForall _ _ _ q393 q395
     have q397 := @instFinitePinProd _ _ _ _ (@instFinitePinForall _ _ _ q18 q391) (@instFinitePinForall _ _ _ q18 q396)
     have q398 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@width_prod _ _ _ _ q389 q397))
     let q399 := width (Vec t.k → Bool)
     let q400 := width ((Vec t.k → q6.ty) × (Vec t.k → f.D.ty × Bool → q6.ty))
     have q401 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q399 + q400))
     have q402 := Oom.fuse_left _ _ _ _ _ _ q42 q65 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q403 := Oom.fuse_both _ _ _ _ _ _ q402 q33 (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q404 := Oom.fuse_cancel _ _ _ _ _ _ q403 (Oom.L q399) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q405 := Oom.fuse_both _ _ _ _ _ _ q404 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
     have q406 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000021)
     have q407 := Oom.fuse_cancel _ _ _ _ _ _ q406 q65 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q408 := Oom.fuse_both _ _ _ _ _ _ q407 Oom.dotU (Int.negSucc 20) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
     have q409 := Oom.fuse_pos _ _ _ _ _ _ q408 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q81
     have q410 := Oom.fuse_cancel _ _ _ _ _ _ q402 q33 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q411 := Oom.fuse_both _ _ _ _ _ _ q410 Oom.dotU (Int.negSucc 1) (Int.negSucc 18) (Int.negSucc 20) rfl
     have q412 := Oom.fuse_pos _ _ _ _ _ _ q411 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q409 q212
     have q413 := @width_pi _ _ _ q18 (fun (q388 : Vec t.k) => instFinitePinBool)
     have q414 := @Eq.refl ℕ (@Finset.sum (Vec t.k) ℕ _ (@Finset.univ (Vec t.k) (Fintype.ofFinite (Vec t.k))) (fun i => width Bool))
     have q415 := Oom.eq_le (tally fun (i : Vec t.k) => width Bool) _ q414
     let q417 := Nat.card (Vec t.k)
     let q418 := Oom.L (q417 * peak fun (i : Vec t.k) => width Bool)
     let q419 := Oom.dot (Int.ofNat 1) (Oom.L q417) Oom.dotZ
     have q422 := fun (q416 : Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) q418 (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L (peak fun (i : Vec t.k) => width Bool)) q419)))) (q420 : Oom.Miss false
       (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q418 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q417 _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q418 _ _ _
       (@Oom.Order.step _ _ _ _ _ q419 rfl) rfl) q416) q420
     have q423 := Oom.fuse_left _ _ _ _ _ _ q280 (Oom.L q417) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q424 := Oom.fuse_left _ _ _ _ _ _ q423 (Oom.L (peak fun (i : Vec t.k) => width Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q425 := Oom.fuse_cancel _ _ _ _ _ _ q424 q418 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q426 := Oom.fuse_both _ _ _ _ _ _ q425 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q427 := Oom.fuse_left _ _ _ _ _ _ q42 q33 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q428 := Oom.fuse_left _ _ _ _ _ _ q427 (Oom.L q417) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q429 := Oom.fuse_cancel _ _ _ _ _ _ q428 (Oom.L (peak fun (i : Vec t.k) => width Bool)) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q430 := Oom.fuse_both _ _ _ _ _ _ q429 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q431 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (card_vector t.k))
     have q432 := Oom.fuse_cancel _ _ _ _ _ _ q244 (Oom.L (2 ^ t.k) :) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q433 := Oom.fuse_both _ _ _ _ _ _ q432 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q434 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ t.k)) (Oom.dot (Int.ofNat 1) q33 Oom.dotZ)) :) (Oom.Laws.L_leRow _ _ (@pack c f t))
     have q435 := Oom.fuse_pos _ _ _ _ _ _ q433 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q434
     have q436 := Oom.fuse_left _ _ _ _ _ _ q280 (Oom.L (2 ^ t.k) :) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q437 := Oom.fuse_cancel _ _ _ _ _ _ q436 (Oom.L q417) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q438 := Oom.fuse_both _ _ _ _ _ _ q437 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q439 := Oom.fuse_neg _ _ _ _ _ _ q438 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q435
     have q440 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q417) (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ t.k)) Oom.dotZ))) :) _ q431 q439
     have q441 := Oom.fuse_cancel _ _ _ _ _ _ q244 (Oom.L q417) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q442 := Oom.fuse_both _ _ _ _ _ _ q441 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q443 := Oom.fuse_pos _ _ _ _ _ _ q442 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q440)
     have q445 := peak_le (fun (q444 : Vec t.k) => Nat.le_refl (width Bool))
     have q446 := Oom.fuse_left _ _ _ _ _ _ q28 (Oom.L (width Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q447 := Oom.fuse_cancel _ _ _ _ _ _ q446 (Oom.L (peak fun (i : Vec t.k) => width Bool)) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q448 := Oom.fuse_both _ _ _ _ _ _ q447 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q449 := Oom.fuse_cancel _ _ _ _ _ _ q42 (Oom.L (width Bool)) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q450 := Oom.fuse_both _ _ _ _ _ _ q449 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q451 := Oom.fuse_pos _ _ _ _ _ _ q450 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q221)
     have q452 := Oom.fuse_neg _ _ _ _ _ _ q448 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q451
     have q453 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) (Oom.L (peak fun (i : Vec t.k) => width Bool)) (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L
       (width Bool)) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q445) q452
     have q454 := Oom.fuse_pos _ _ _ _ _ _ q430 rfl rfl rfl true _ q443 (Oom.FM.Forward.toHolds _ _ q453)
     have q455 := Oom.fuse_neg _ _ _ _ _ _ q426 rfl rfl rfl false false q454
     have q456 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 20)
     have q457 := Oom.fuse_cancel _ _ _ _ _ _ q456 q33 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q458 := Oom.fuse_both _ _ _ _ _ _ q457 Oom.dotU (Int.negSucc 0) (Int.negSucc 18) (Int.negSucc 0) rfl
     have q459 := Oom.fuse_pos _ _ _ _ _ _ q458 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q212
     have q460 := Oom.fuse_cancel _ _ _ _ _ _ q280 q418 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q461 := Oom.fuse_both _ _ _ _ _ _ q460 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
     have q462 := Oom.fuse_neg _ _ _ _ _ _ q461 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q459
     have q463 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q422 q455 q462)
     have q464 := Oom.fuse_cancel _ _ _ _ _ _ q244 q418 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q465 := Oom.fuse_both _ _ _ _ _ _ q464 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q466 := Oom.fuse_pos _ _ _ _ _ _ q465 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q463
     have q467 := Oom.fuse_left _ _ _ _ _ _ q280 q418 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q468 := Oom.fuse_cancel _ _ _ _ _ _ q467 (@Oom.L (@Finset.sum (Vec t.k) ℕ _ (@Finset.univ (Vec t.k) (Fintype.ofFinite (Vec t.k))) (fun i => width Bool))) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q469 := Oom.fuse_both _ _ _ _ _ _ q468 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q470 := Oom.fuse_neg _ _ _ _ _ _ q469 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q466
     have q471 := @Oom.sum_bound (Vec t.k) (Fintype.ofFinite (Vec t.k)) (fun i => width Bool)
     have q472 := Oom.FM.Forward.lift1 (@Oom.Miss false (@Oom.dot (Int.ofNat 0) Oom.dotU (@Oom.dot (Int.negSucc 0) (@Oom.L (@Finset.sum (Vec t.k) ℕ _ (@Finset.univ (Vec t.k) (Fintype.ofFinite (Vec t.k))) (fun i => width Bool))) (Oom.dot
       (Int.ofNat 1) q418 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q471) q470
     have q473 := Oom.fuse_cancel _ _ _ _ _ _ q244 (@Oom.L (@Finset.sum (Vec t.k) ℕ _ (@Finset.univ (Vec t.k) (Fintype.ofFinite (Vec t.k))) (fun i => width Bool))) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q474 := Oom.fuse_both _ _ _ _ _ _ q473 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q475 := Oom.fuse_pos _ _ _ _ _ _ q474 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q472)
     have q476 := Oom.fuse_left _ _ _ _ _ _ q280 (@Oom.L (@Finset.sum (Vec t.k) ℕ _ (@Finset.univ (Vec t.k) (Fintype.ofFinite (Vec t.k))) (fun i => width Bool))) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q477 := Oom.fuse_cancel _ _ _ _ _ _ q476 (Oom.L (tally fun (i : Vec t.k) => width Bool)) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q478 := Oom.fuse_both _ _ _ _ _ _ q477 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q479 := Oom.fuse_neg _ _ _ _ _ _ q478 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q475
     have q480 := Oom.FM.Forward.lift1 (@Oom.Miss false (@Oom.dot (Int.ofNat 0) Oom.dotU (@Oom.dot (Int.negSucc 0) (Oom.L (tally fun (i : Vec t.k) => width Bool)) (@Oom.dot (Int.ofNat 1) (@Oom.L (@Finset.sum (Vec t.k) ℕ _ (@Finset.univ
       (Vec t.k) (Fintype.ofFinite (Vec t.k))) (fun i => width Bool))) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q415) q479
     have q481 := Oom.fuse_cancel _ _ _ _ _ _ q244 (Oom.L (tally fun (i : Vec t.k) => width Bool)) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q482 := Oom.fuse_both _ _ _ _ _ _ q481 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q483 := Oom.fuse_pos _ _ _ _ _ _ q482 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q480)
     have q484 := Oom.fuse_left _ _ _ _ _ _ q280 (Oom.L (tally fun (i : Vec t.k) => width Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q485 := Oom.fuse_cancel _ _ _ _ _ _ q484 (Oom.L q399) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q486 := Oom.fuse_both _ _ _ _ _ _ q485 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q487 := Oom.fuse_neg _ _ _ _ _ _ q486 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q483
     have q488 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) (Oom.L q399) (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L (tally fun (i : Vec t.k) => width Bool)) Oom.dotZ)))) _
       (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q413)) q487
     have q489 := Oom.fuse_pos _ _ _ _ _ _ q405 rfl rfl rfl true _ q412 (Oom.FM.Forward.toHolds _ _ q488)
     let q490 := Oom.L (q399 + q400)
     have q491 := Oom.fuse_left _ _ _ _ _ _ q383 (Oom.L q399) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q492 := Oom.fuse_cancel _ _ _ _ _ _ q491 q490 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q493 := Oom.fuse_both _ _ _ _ _ _ q492 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
     have q494 := Oom.fuse_neg _ _ _ _ _ _ q493 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q489
     let q495 := width (Vec t.k → q6.ty)
     let q496 := width (Vec t.k → f.D.ty × Bool → q6.ty)
     have q497 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q495 + q496))
     have q498 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000001)
     have q499 := Oom.fuse_cancel _ _ _ _ _ _ q498 q65 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q500 := Oom.fuse_both _ _ _ _ _ _ q499 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
     have q501 := Oom.fuse_pos _ _ _ _ _ _ q500 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q81
     let q502 := Oom.L q495
     have q503 := Oom.fuse_right _ _ _ _ _ _ q28 q33 (Int.ofNat 2) (Int.negSucc 1) rfl
     let q504 := Oom.L (tally fun (i : Vec t.k) => q256)
     have q505 := Oom.fuse_left _ _ _ _ _ _ q503 q504 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q506 := Oom.fuse_cancel _ _ _ _ _ _ q505 q502 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q507 := Oom.fuse_both _ _ _ _ _ _ q506 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     let q509 := peak fun (i : Vec t.k) => q256
     let q510 := Oom.L (q417 * q509)
     let q511 := Oom.L q509
     have q514 := fun (q508 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q510 (Oom.dot (Int.ofNat 1) q511 q419)))) (q512 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
       (Int.negSucc 0) q510 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q417 q509 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q510 _ _ _ (@Oom.Order.step _ _ _ q511 _ q419 rfl) rfl) q508) q512
     have q515 := Oom.fuse_left _ _ _ _ _ _ q503 (Oom.L q417) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q516 := Oom.fuse_left _ _ _ _ _ _ q515 q511 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q517 := Oom.fuse_cancel _ _ _ _ _ _ q516 q510 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q518 := Oom.fuse_both _ _ _ _ _ _ q517 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q519 := Oom.fuse_both _ _ _ _ _ _ q42 q33 (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q520 := Oom.fuse_left _ _ _ _ _ _ q519 (Oom.L q417) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q521 := Oom.fuse_cancel _ _ _ _ _ _ q520 q511 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q522 := Oom.fuse_both _ _ _ _ _ _ q521 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q524 := peak_le (fun (q523 : Vec t.k) => Nat.le_refl q256)
     have q525 := Oom.fuse_left _ _ _ _ _ _ q280 q279 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q526 := Oom.fuse_cancel _ _ _ _ _ _ q525 q511 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q527 := Oom.fuse_both _ _ _ _ _ _ q526 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q528 := Oom.fuse_cancel _ _ _ _ _ _ q244 q279 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q529 := Oom.fuse_both _ _ _ _ _ _ q528 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q530 := Oom.fuse_pos _ _ _ _ _ _ q529 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q298)
     have q531 := Oom.fuse_neg _ _ _ _ _ _ q527 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q530
     let q532 := Oom.dot (Int.ofNat 1) q279 Oom.dotZ
     have q533 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q511 q532))) _ (Oom.Laws.L_leRow _ _ q524) q531
     have q534 := Oom.fuse_pos _ _ _ _ _ _ q522 rfl rfl rfl true _ q443 (Oom.FM.Forward.toHolds _ _ q533)
     have q535 := Oom.fuse_neg _ _ _ _ _ _ q518 rfl rfl rfl false false q534
     have q536 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 39)
     have q537 := Oom.fuse_cancel _ _ _ _ _ _ q536 q33 (Int.negSucc 1) (Int.ofNat 1) rfl
     have q538 := Oom.fuse_both _ _ _ _ _ _ q537 Oom.dotU (Int.negSucc 0) (Int.negSucc 18) (Int.negSucc 0) rfl
     have q539 := Oom.fuse_pos _ _ _ _ _ _ q538 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q212
     have q540 := Oom.fuse_cancel _ _ _ _ _ _ q503 q510 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q541 := Oom.fuse_both _ _ _ _ _ _ q540 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
     have q542 := Oom.fuse_neg _ _ _ _ _ _ q541 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q539
     have q543 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q514 q535 q542)
     have q544 := Oom.fuse_cancel _ _ _ _ _ _ q42 q33 (Int.negSucc 1) (Int.ofNat 2) rfl
     have q545 := Oom.fuse_cancel _ _ _ _ _ _ q544 q510 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q546 := Oom.fuse_both _ _ _ _ _ _ q545 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q547 := Oom.fuse_pos _ _ _ _ _ _ q546 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q543
     have q548 := Oom.fuse_left _ _ _ _ _ _ q503 q510 (Int.ofNat 1) (Int.ofNat 1) rfl
     let q549 := @Oom.L (@Finset.sum (Vec t.k) ℕ _ (@Finset.univ (Vec t.k) (Fintype.ofFinite (Vec t.k))) (fun i => q256))
     have q550 := Oom.fuse_cancel _ _ _ _ _ _ q548 q549 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q551 := Oom.fuse_both _ _ _ _ _ _ q550 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q552 := Oom.fuse_neg _ _ _ _ _ _ q551 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q547
     have q553 := @Oom.sum_bound (Vec t.k) (Fintype.ofFinite (Vec t.k)) (fun i => q256)
     have q554 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q549 (Oom.dot (Int.ofNat 1) q510 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q553) q552
     have q555 := Oom.fuse_cancel _ _ _ _ _ _ q544 q549 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q556 := Oom.fuse_both _ _ _ _ _ _ q555 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q557 := Oom.fuse_pos _ _ _ _ _ _ q556 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q554)
     have q558 := Oom.fuse_left _ _ _ _ _ _ q503 q549 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q559 := Oom.fuse_cancel _ _ _ _ _ _ q558 q504 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q560 := Oom.fuse_both _ _ _ _ _ _ q559 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q561 := Oom.fuse_neg _ _ _ _ _ _ q560 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q557
     have q562 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q504 (Oom.dot (Int.ofNat 1) q549 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) q561
     have q563 := Oom.fuse_cancel _ _ _ _ _ _ q544 q504 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q564 := Oom.fuse_both _ _ _ _ _ _ q563 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q565 := Oom.fuse_pos _ _ _ _ _ _ q564 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q562)
     have q566 := Oom.fuse_neg _ _ _ _ _ _ q507 rfl rfl rfl false false q565
     have q567 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q502 (Oom.dot (Int.ofNat 1) q504 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q495 _ (@Oom.eq_le q495 _ (@width_pi _ _ _ q18 q391))) q566
     have q568 := Oom.fuse_cancel _ _ _ _ _ _ q402 q33 (Int.negSucc 1) (Int.ofNat 2) rfl
     have q569 := Oom.fuse_cancel _ _ _ _ _ _ q568 q502 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q570 := Oom.fuse_both _ _ _ _ _ _ q569 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q571 := Oom.fuse_pos _ _ _ _ _ _ q570 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q501 (Oom.FM.Forward.toHolds _ _ q567)
     let q572 := Oom.L (q495 + q496)
     have q573 := Oom.fuse_left _ _ _ _ _ _ q383 q502 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q574 := Oom.fuse_cancel _ _ _ _ _ _ q573 q572 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q575 := Oom.fuse_both _ _ _ _ _ _ q574 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q576 := Oom.fuse_neg _ _ _ _ _ _ q575 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q571
     let q578 := width (f.D.ty × Bool → q6.ty)
     let q579 := peak fun (i : Vec t.k) => q578
     let q580 := Oom.L (q417 * q579)
     let q581 := Oom.L q579
     have q584 := fun (q577 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q580 (Oom.dot (Int.ofNat 1) q581 q419)))) (q582 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
       (Int.negSucc 0) q580 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q417 q579 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q580 _ _ _ (@Oom.Order.step _ _ _ q581 _ q419 rfl) rfl) q577) q582
     have q585 := Oom.fuse_left _ _ _ _ _ _ q383 (Oom.L q417) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q586 := Oom.fuse_left _ _ _ _ _ _ q585 q581 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
     have q587 := Oom.fuse_cancel _ _ _ _ _ _ q586 q580 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q588 := Oom.fuse_both _ _ _ _ _ _ q587 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q589 := Oom.fuse_both _ _ _ _ _ _ q362 q33 (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q590 := Oom.fuse_left _ _ _ _ _ _ q589 (Oom.L q417) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q591 := Oom.fuse_cancel _ _ _ _ _ _ q590 q581 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q592 := Oom.fuse_both _ _ _ _ _ _ q591 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q594 := peak_le (fun (q593 : Vec t.k) => Nat.le_refl q578)
     have q595 := Oom.fuse_right _ _ _ _ _ _ q358 q33 (Int.ofNat 1) (Int.negSucc 0) rfl
     let q596 := Oom.L q578
     have q597 := Oom.fuse_left _ _ _ _ _ _ q595 q596 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q598 := Oom.fuse_cancel _ _ _ _ _ _ q597 q581 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q599 := Oom.fuse_both _ _ _ _ _ _ q598 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     let q601 := Nat.card (f.D.ty × Bool)
     let q602 := peak fun (i : f.D.ty × Bool) => q256
     let q603 := Oom.L (q601 * q602)
     let q604 := Oom.L q602
     let q605 := Oom.dot (Int.ofNat 1) (Oom.L q601) Oom.dotZ
     have q608 := fun (q600 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q603 (Oom.dot (Int.ofNat 1) q604 q605)))) (q606 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
       (Int.negSucc 0) q603 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q601 q602 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q603 _ _ _ (@Oom.Order.step _ _ _ q604 _ q605 rfl) rfl) q600) q606
     have q609 := Oom.fuse_left _ _ _ _ _ _ q595 (Oom.L q601) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q610 := Oom.fuse_left _ _ _ _ _ _ q609 q604 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
     have q611 := Oom.fuse_cancel _ _ _ _ _ _ q610 q603 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q612 := Oom.fuse_both _ _ _ _ _ _ q611 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q613 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_prod f.D.ty Bool))
     let q615 := Oom.L (Nat.card f.D.ty * Nat.card Bool)
     have q617 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (Nat.card f.D.ty * Nat.card Bool))
     have q619 := fun (q614 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q615 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card Bool)) (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card f.D.ty)) Oom.dotZ))))) (q616 : Oom.Miss false
       (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q615 Oom.dotZ))) => And.left q617 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q615 _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q614) q616
     have q620 := Oom.fuse_left _ _ _ _ _ _ q358 (Oom.L (Nat.card f.D.ty)) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q621 := Oom.fuse_left _ _ _ _ _ _ q620 (Oom.L (Nat.card Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q622 := Oom.fuse_cancel _ _ _ _ _ _ q621 q615 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q623 := Oom.fuse_both _ _ _ _ _ _ q622 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q624 := Oom.fuse_cancel _ _ _ _ _ _ q359 (Oom.L (Nat.card f.D.ty)) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q625 := Oom.fuse_both _ _ _ _ _ _ q624 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q626 := Oom.fuse_neg _ _ _ _ _ _ q625 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q375
     have q627 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card f.D.ty)) q377))) _ (Oom.Laws.L_leRow _ _ (@Format.dirs c f)) q626
     have q628 := Oom.fuse_cancel _ _ _ _ _ _ q362 (Oom.L (Nat.card f.D.ty)) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q629 := Oom.fuse_both _ _ _ _ _ _ q628 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q630 := Oom.fuse_pos _ _ _ _ _ _ q629 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q627)
     have q631 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ Oom.card_bool)
     have q632 := Oom.fuse_left _ _ _ _ _ _ q28 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q633 := Oom.fuse_cancel _ _ _ _ _ _ q632 (Oom.L (Nat.card Bool)) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q634 := Oom.fuse_both _ _ _ _ _ _ q633 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q635 := Oom.fuse_cancel _ _ _ _ _ _ q42 (Oom.L 2) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q636 := Oom.fuse_both _ _ _ _ _ _ q635 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
     have q637 := Oom.fuse_pos _ _ _ _ _ _ q636 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 2 rfl 1 (@Eq.refl Bool true)))
     have q638 := Oom.fuse_neg _ _ _ _ _ _ q634 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q637
     have q639 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card Bool)) (Oom.dot (Int.ofNat 1) (Oom.L 2) Oom.dotZ)))) _ q631 q638
     have q640 := Oom.fuse_left _ _ _ _ _ _ q402 (Oom.L (Nat.card f.D.ty)) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q641 := Oom.fuse_cancel _ _ _ _ _ _ q640 (Oom.L (Nat.card Bool)) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q642 := Oom.fuse_both _ _ _ _ _ _ q641 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q643 := Oom.fuse_pos _ _ _ _ _ _ q642 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q630 (Oom.FM.Forward.toHolds _ _ q639)
     have q644 := Oom.fuse_neg _ _ _ _ _ _ q623 rfl rfl rfl false false q643
     have q645 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000002)
     have q646 := Oom.fuse_cancel _ _ _ _ _ _ q645 q65 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q647 := Oom.fuse_both _ _ _ _ _ _ q646 Oom.dotU (Int.negSucc 1) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
     have q648 := Oom.fuse_pos _ _ _ _ _ _ q647 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q81
     have q649 := Oom.fuse_cancel _ _ _ _ _ _ q358 q615 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q650 := Oom.fuse_both _ _ _ _ _ _ q649 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 1) rfl
     have q651 := Oom.fuse_neg _ _ _ _ _ _ q650 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q648
     have q652 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q619 q644 q651)
     have q653 := Oom.fuse_cancel _ _ _ _ _ _ q362 q615 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q654 := Oom.fuse_both _ _ _ _ _ _ q653 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
     have q655 := Oom.fuse_pos _ _ _ _ _ _ q654 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q652
     have q656 := Oom.fuse_left _ _ _ _ _ _ q358 q615 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q657 := Oom.fuse_cancel _ _ _ _ _ _ q656 (Oom.L q601) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q658 := Oom.fuse_both _ _ _ _ _ _ q657 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q659 := Oom.fuse_neg _ _ _ _ _ _ q658 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q655
     have q660 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q601) (Oom.dot (Int.ofNat 1) q615 Oom.dotZ)))) _ q613 q659
     have q661 := Oom.fuse_cancel _ _ _ _ _ _ q362 (Oom.L q601) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q662 := Oom.fuse_both _ _ _ _ _ _ q661 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
     have q663 := Oom.fuse_pos _ _ _ _ _ _ q662 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q660)
     have q665 := peak_le (fun (q664 : f.D.ty × Bool) => Nat.le_refl q256)
     have q666 := Oom.fuse_cancel _ _ _ _ _ _ q525 q604 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q667 := Oom.fuse_both _ _ _ _ _ _ q666 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q668 := Oom.fuse_neg _ _ _ _ _ _ q667 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q530
     have q669 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q604 q532))) _ (Oom.Laws.L_leRow _ _ q665) q668
     have q670 := Oom.fuse_left _ _ _ _ _ _ q410 (Oom.L q601) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q671 := Oom.fuse_cancel _ _ _ _ _ _ q670 q604 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q672 := Oom.fuse_both _ _ _ _ _ _ q671 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q673 := Oom.fuse_pos _ _ _ _ _ _ q672 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q663 (Oom.FM.Forward.toHolds _ _ q669)
     have q674 := Oom.fuse_neg _ _ _ _ _ _ q612 rfl rfl rfl false false q673
     have q675 := Oom.FM.Forward.lift2 _ _ _ q608 q674 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q595 q603 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 1))) (@Eq.refl Bool true)
       (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q412)
     have q676 := Oom.fuse_cancel _ _ _ _ _ _ q362 q33 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q677 := Oom.fuse_cancel _ _ _ _ _ _ q676 q603 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q678 := Oom.fuse_both _ _ _ _ _ _ q677 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q679 := Oom.fuse_pos _ _ _ _ _ _ q678 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q675)
     let q680 := @Oom.L (@Finset.sum (f.D.ty × Bool) ℕ _ (@Finset.univ (f.D.ty × Bool) (Fintype.ofFinite (f.D.ty × Bool))) (fun i => q256))
     have q681 := Oom.fuse_left _ _ _ _ _ _ q595 q603 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q682 := Oom.fuse_cancel _ _ _ _ _ _ q681 q680 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q683 := Oom.fuse_both _ _ _ _ _ _ q682 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q684 := Oom.fuse_neg _ _ _ _ _ _ q683 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q679
     have q685 := @Oom.sum_bound (f.D.ty × Bool) (Fintype.ofFinite (f.D.ty × Bool)) (fun i => q256)
     have q686 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q680 (Oom.dot (Int.ofNat 1) q603 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q685) q684
     have q687 := Oom.fuse_cancel _ _ _ _ _ _ q676 q680 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q688 := Oom.fuse_both _ _ _ _ _ _ q687 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q689 := Oom.fuse_pos _ _ _ _ _ _ q688 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q686)
     let q690 := Oom.L (tally fun (i : f.D.ty × Bool) => q256)
     have q691 := Oom.fuse_left _ _ _ _ _ _ q595 q680 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q692 := Oom.fuse_cancel _ _ _ _ _ _ q691 q690 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q693 := Oom.fuse_both _ _ _ _ _ _ q692 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q694 := Oom.fuse_neg _ _ _ _ _ _ q693 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q689
     have q695 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q690 (Oom.dot (Int.ofNat 1) q680 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) q694
     have q696 := Oom.fuse_cancel _ _ _ _ _ _ q676 q690 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q697 := Oom.fuse_both _ _ _ _ _ _ q696 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q698 := Oom.fuse_pos _ _ _ _ _ _ q697 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q695)
     have q699 := Oom.fuse_left _ _ _ _ _ _ q595 q690 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q700 := Oom.fuse_cancel _ _ _ _ _ _ q699 q596 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q701 := Oom.fuse_both _ _ _ _ _ _ q700 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q702 := Oom.fuse_neg _ _ _ _ _ _ q701 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q698
     have q703 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q596 (Oom.dot (Int.ofNat 1) q690 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q578 _ (@Oom.eq_le q578 _ (@width_pi _ _ _ q393 q395))) q702
     have q704 := Oom.fuse_cancel _ _ _ _ _ _ q676 q596 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q705 := Oom.fuse_both _ _ _ _ _ _ q704 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q706 := Oom.fuse_pos _ _ _ _ _ _ q705 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q703)
     have q707 := Oom.fuse_neg _ _ _ _ _ _ q599 rfl rfl rfl false false q706
     have q708 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q581 (Oom.dot (Int.ofNat 1) q596 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q594) q707
     have q709 := Oom.fuse_pos _ _ _ _ _ _ q592 rfl rfl rfl true _ q443 (Oom.FM.Forward.toHolds _ _ q708)
     have q710 := Oom.fuse_neg _ _ _ _ _ _ q588 rfl rfl rfl false false q709
     have q711 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000040)
     have q712 := Oom.fuse_cancel _ _ _ _ _ _ q711 q65 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q713 := Oom.fuse_both _ _ _ _ _ _ q712 Oom.dotU (Int.negSucc 39) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
     have q714 := Oom.fuse_pos _ _ _ _ _ _ q713 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q81
     have q715 := Oom.fuse_left _ _ _ _ _ _ q55 q65 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q716 := Oom.fuse_cancel _ _ _ _ _ _ q715 q33 (Int.negSucc 1) (Int.ofNat 1) rfl
     have q717 := Oom.fuse_both _ _ _ _ _ _ q716 Oom.dotU (Int.negSucc 1) (Int.negSucc 18) (Int.negSucc 39) rfl
     have q718 := Oom.fuse_pos _ _ _ _ _ _ q717 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q714 q212
     have q719 := Oom.fuse_cancel _ _ _ _ _ _ q383 q580 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q720 := Oom.fuse_both _ _ _ _ _ _ q719 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
     have q721 := Oom.fuse_neg _ _ _ _ _ _ q720 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q718
     have q722 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q584 q710 q721)
     have q723 := Oom.fuse_cancel _ _ _ _ _ _ q362 q33 (Int.negSucc 1) (Int.ofNat 2) rfl
     have q724 := Oom.fuse_cancel _ _ _ _ _ _ q723 q580 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q725 := Oom.fuse_both _ _ _ _ _ _ q724 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q726 := Oom.fuse_pos _ _ _ _ _ _ q725 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q722
     let q727 := @Oom.L (@Finset.sum (Vec t.k) ℕ _ (@Finset.univ (Vec t.k) (Fintype.ofFinite (Vec t.k))) (fun i => q578))
     have q728 := Oom.fuse_left _ _ _ _ _ _ q383 q580 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q729 := Oom.fuse_cancel _ _ _ _ _ _ q728 q727 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q730 := Oom.fuse_both _ _ _ _ _ _ q729 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q731 := Oom.fuse_neg _ _ _ _ _ _ q730 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q726
     have q732 := @Oom.sum_bound (Vec t.k) (Fintype.ofFinite (Vec t.k)) (fun i => q578)
     have q733 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q727 (Oom.dot (Int.ofNat 1) q580 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q732) q731
     have q734 := Oom.fuse_cancel _ _ _ _ _ _ q723 q727 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q735 := Oom.fuse_both _ _ _ _ _ _ q734 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q736 := Oom.fuse_pos _ _ _ _ _ _ q735 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q733)
     let q737 := Oom.L (tally fun (i : Vec t.k) => q578)
     have q738 := Oom.fuse_left _ _ _ _ _ _ q383 q727 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q739 := Oom.fuse_cancel _ _ _ _ _ _ q738 q737 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q740 := Oom.fuse_both _ _ _ _ _ _ q739 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q741 := Oom.fuse_neg _ _ _ _ _ _ q740 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q736
     have q742 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q737 (Oom.dot (Int.ofNat 1) q727 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) q741
     have q743 := Oom.fuse_cancel _ _ _ _ _ _ q723 q737 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q744 := Oom.fuse_both _ _ _ _ _ _ q743 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q745 := Oom.fuse_pos _ _ _ _ _ _ q744 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q742)
     let q746 := Oom.L q496
     have q747 := Oom.fuse_left _ _ _ _ _ _ q383 q737 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q748 := Oom.fuse_cancel _ _ _ _ _ _ q747 q746 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q749 := Oom.fuse_both _ _ _ _ _ _ q748 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q750 := Oom.fuse_neg _ _ _ _ _ _ q749 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q745
     have q751 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q746 (Oom.dot (Int.ofNat 1) q737 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q496 _ (@Oom.eq_le q496 _ (@width_pi _ _ _ q18 q396))) q750
     have q752 := Oom.fuse_cancel _ _ _ _ _ _ q723 q746 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q753 := Oom.fuse_both _ _ _ _ _ _ q752 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q754 := Oom.fuse_pos _ _ _ _ _ _ q753 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q751)
     have q755 := Oom.fuse_left _ _ _ _ _ _ q383 q746 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q756 := Oom.fuse_cancel _ _ _ _ _ _ q755 q572 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q757 := Oom.fuse_both _ _ _ _ _ _ q756 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q758 := Oom.fuse_neg _ _ _ _ _ _ q757 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q754
     have q759 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q572 (Oom.dot (Int.ofNat 1) q502 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q572
       (Oom.dot (Int.ofNat 1) q746 Oom.dotZ)))) _ (And.left q497) q576 q758
     have q760 := Oom.fuse_cancel _ _ _ _ _ _ q723 q572 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q761 := Oom.fuse_both _ _ _ _ _ _ q760 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q762 := Oom.fuse_pos _ _ _ _ _ _ q761 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q759)
     let q763 := Oom.L q400
     have q764 := Oom.fuse_left _ _ _ _ _ _ q383 q572 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q765 := Oom.fuse_cancel _ _ _ _ _ _ q764 q763 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q766 := Oom.fuse_both _ _ _ _ _ _ q765 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
     have q767 := Oom.fuse_neg _ _ _ _ _ _ q766 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q762
     have q768 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q763 (Oom.dot (Int.ofNat 1) q572 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q400 _ (@Oom.eq_le q400 _ (@width_prod _ _ _ _
       (@instFinitePinForall _ _ _ q18 q391) (@instFinitePinForall _ _ _ q18 q396)))) q767
     have q769 := Oom.fuse_cancel _ _ _ _ _ _ q723 q763 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q770 := Oom.fuse_both _ _ _ _ _ _ q769 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q771 := Oom.fuse_pos _ _ _ _ _ _ q770 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q768)
     have q772 := Oom.fuse_left _ _ _ _ _ _ q383 q763 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q773 := Oom.fuse_cancel _ _ _ _ _ _ q772 q490 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q774 := Oom.fuse_both _ _ _ _ _ _ q773 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
     have q775 := Oom.fuse_neg _ _ _ _ _ _ q774 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q771
     have q776 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q490 (Oom.dot (Int.ofNat 1) (Oom.L q399) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
       (Int.negSucc 0) q490 (Oom.dot (Int.ofNat 1) q763 Oom.dotZ)))) _ (And.left q401) q494 q775
     have q777 := Oom.fuse_cancel _ _ _ _ _ _ q723 q490 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q778 := Oom.fuse_both _ _ _ _ _ _ q777 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q779 := Oom.fuse_pos _ _ _ _ _ _ q778 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q776)
     have q780 := Oom.fuse_left _ _ _ _ _ _ q383 q490 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q781 := Oom.fuse_cancel _ _ _ _ _ _ q780 q384 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q782 := Oom.fuse_both _ _ _ _ _ _ q781 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
     have q783 := Oom.fuse_neg _ _ _ _ _ _ q782 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q779
     have q784 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q384 (Oom.dot (Int.ofNat 1) q490 Oom.dotZ)))) _ q398 q783
     have q785 := Oom.fuse_cancel _ _ _ _ _ _ q723 q384 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q786 := Oom.fuse_both _ _ _ _ _ _ q785 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q787 := Oom.fuse_pos _ _ _ _ _ _ q786 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q784)
     have q788 := Oom.fuse_neg _ _ _ _ _ _ q387 rfl rfl rfl false false q787
     have q789 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q355 (Oom.dot (Int.ofNat 1) q384 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q343 _ (@Oom.eq_le q343 _ (@Layout.bus_width _ _ _))) q788
     have q790 := Oom.fuse_pos _ _ _ _ _ _ q357 rfl rfl rfl true _ q382 (Oom.FM.Forward.toHolds _ _ q789)
     have q791 := Oom.fuse_left _ _ _ _ _ _ q342 q355 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q792 := Oom.fuse_cancel _ _ _ _ _ _ q791 q345 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q793 := Oom.fuse_both _ _ _ _ _ _ q792 Oom.dotU (Int.ofNat 1) (Int.ofNat 6) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
     have q794 := Oom.fuse_neg _ _ _ _ _ _ q793 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q790
     let q796 := width (Routes t.g t.k f.D.ty t.D.ty)
     let q797 := peak fun (i : Bool) => q796
     let q798 := Oom.L (Nat.card Bool * q797)
     let q799 := Oom.L q797
     have q802 := fun (q795 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q798 (Oom.dot (Int.ofNat 1) q799 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card Bool)) Oom.dotZ))))) (q800 : Oom.Miss false (Oom.dot
       (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q798 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ q797 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q798 _ _ _ (@Oom.Order.step _ _ _ q799 _ _ rfl) rfl) q795) q800
     have q803 := Oom.fuse_left _ _ _ _ _ _ q342 (Oom.L (Nat.card Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q804 := Oom.fuse_left _ _ _ _ _ _ q803 q799 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
     have q805 := Oom.fuse_cancel _ _ _ _ _ _ q804 q798 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q806 := Oom.fuse_both _ _ _ _ _ _ q805 Oom.dotU (Int.ofNat 0) (Int.ofNat 5) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
     have q808 := Oom.Laws.L_leRow _ _ (peak_le (fun (q807 : Bool) => Nat.le_refl q796))
     have q811 := @instFinitePinOption _ _ (Circuit.instFinitePinTy t.D)
     have q812 := @instFinitePinProd _ _ _ _ q811 (Circuit.instFinitePinTy t.g.T)
     have q813 := @instFinitePinForall _ _ _ q393 (fun (q810 : f.D.ty × Bool) => q812)
     have q814 := @instFinitePinForall _ _ _ q18 (fun (q809 : Vec t.k) => q813)
     have q816 := @instFinitePinForall _ _ _ (@Finite.of_fintype q8.ty q8.fin) (fun (q815 : q8.ty) => q812)
     have q817 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@width_prod _ _ _ _ q814 q816))
     let q818 := width (Vec t.k → f.D.ty × Bool → Option t.D.ty × t.g.T.ty)
     let q819 := width (q8.ty → Option t.D.ty × t.g.T.ty)
     have q820 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q818 + q819))
     let q822 := width (f.D.ty × Bool → Option t.D.ty × t.g.T.ty)
     let q823 := peak fun (i : Vec t.k) => q822
     let q824 := Oom.L (q417 * q823)
     let q825 := Oom.L q823
     have q828 := fun (q821 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q824 (Oom.dot (Int.ofNat 1) q825 q419)))) (q826 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
       (Int.negSucc 0) q824 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q417 q823 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q824 _ _ _ (@Oom.Order.step _ _ _ q825 _ q419 rfl) rfl) q821) q826
     have q829 := Oom.fuse_left _ _ _ _ _ _ q342 (Oom.L q417) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q830 := Oom.fuse_left _ _ _ _ _ _ q829 q825 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
     have q831 := Oom.fuse_cancel _ _ _ _ _ _ q830 q824 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q832 := Oom.fuse_both _ _ _ _ _ _ q831 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
     have q833 := Oom.fuse_left _ _ _ _ _ _ q349 q33 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q834 := Oom.fuse_left _ _ _ _ _ _ q833 (Oom.L q417) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q835 := Oom.fuse_cancel _ _ _ _ _ _ q834 q825 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q836 := Oom.fuse_both _ _ _ _ _ _ q835 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q838 := peak_le (fun (q837 : Vec t.k) => Nat.le_refl q822)
     let q840 := width (Option t.D.ty × t.g.T.ty)
     let q841 := peak fun (i : f.D.ty × Bool) => q840
     let q842 := Oom.L (q601 * q841)
     let q843 := Oom.L q841
     have q846 := fun (q839 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q842 (Oom.dot (Int.ofNat 1) q843 q605)))) (q844 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
       (Int.negSucc 0) q842 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q601 q841 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q842 _ _ _ (@Oom.Order.step _ _ _ q843 _ q605 rfl) rfl) q839) q844
     have q847 := Oom.fuse_left _ _ _ _ _ _ q341 (Oom.L q601) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q848 := Oom.fuse_left _ _ _ _ _ _ q847 q843 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q849 := Oom.fuse_cancel _ _ _ _ _ _ q848 q842 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q850 := Oom.fuse_both _ _ _ _ _ _ q849 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
     have q852 := peak_le (fun (q851 : f.D.ty × Bool) => Nat.le_refl q840)
     let q853 := width (Option t.D.ty)
     let q854 := width t.g.T.ty
     have q855 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q853 + q854))
     have q856 := Oom.eq_le _ _ (@width_option _ _ (Circuit.instFinitePinTy t.D))
     have q857 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (width t.D.ty + 1))
     have q858 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Circuit.width_alpha t.D))
     let q859 := Nat.card t.D.ty
     have q860 := Oom.fuse_cancel _ _ _ _ _ _ q359 (Oom.L q859) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q861 := Oom.fuse_both _ _ _ _ _ _ q860 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q862 := Oom.fuse_neg _ _ _ _ _ _ q861 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q375
     have q863 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q859) q377))) _ (Oom.Laws.L_leRow _ _ (@dirs c f t)) q862
     have q864 := Oom.fuse_cancel _ _ _ _ _ _ q362 (Oom.L q859) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q865 := Oom.fuse_both _ _ _ _ _ _ q864 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q866 := Oom.fuse_pos _ _ _ _ _ _ q865 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q863)
     have q867 := Oom.fuse_left _ _ _ _ _ _ q358 (Oom.L q859) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q868 := Oom.fuse_cancel _ _ _ _ _ _ q867 (Oom.L (Nat.clog 2 q859)) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q869 := Oom.fuse_both _ _ _ _ _ _ q868 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q870 := Oom.fuse_neg _ _ _ _ _ _ q869 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q866
     have q871 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 q859)) (Oom.dot (Int.ofNat 1) (Oom.L q859) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.C.self q859)) q870
     have q872 := Oom.fuse_cancel _ _ _ _ _ _ q362 (Oom.L (Nat.clog 2 q859)) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q873 := Oom.fuse_both _ _ _ _ _ _ q872 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q874 := Oom.fuse_pos _ _ _ _ _ _ q873 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q871)
     have q875 := Oom.fuse_left _ _ _ _ _ _ q358 (Oom.L (Nat.clog 2 q859)) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q876 := Oom.fuse_cancel _ _ _ _ _ _ q875 (Oom.L (width t.D.ty)) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q877 := Oom.fuse_both _ _ _ _ _ _ q876 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q878 := Oom.fuse_neg _ _ _ _ _ _ q877 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q874
     have q879 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (width t.D.ty)) (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 q859)) Oom.dotZ)))) _ q858 q878
     have q880 := Oom.fuse_cancel _ _ _ _ _ _ q362 (Oom.L (width t.D.ty)) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q881 := Oom.fuse_both _ _ _ _ _ _ q880 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q882 := Oom.fuse_pos _ _ _ _ _ _ q881 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q879)
     have q883 := Oom.fuse_left _ _ _ _ _ _ q358 (Oom.L (width t.D.ty)) (Int.ofNat 1) (Int.ofNat 1) rfl
     let q884 := Oom.L (width t.D.ty + 1)
     have q885 := Oom.fuse_cancel _ _ _ _ _ _ q883 q884 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q886 := Oom.fuse_both _ _ _ _ _ _ q885 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q887 := Oom.fuse_neg _ _ _ _ _ _ q886 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q882
     have q888 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000)
     have q889 := Oom.fuse_cancel _ _ _ _ _ _ q888 q65 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q890 := Oom.fuse_both _ _ _ _ _ _ q889 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
     have q891 := Oom.fuse_pos _ _ _ _ _ _ q890 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q81
     have q892 := Oom.fuse_cancel _ _ _ _ _ _ q402 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q893 := Oom.fuse_both _ _ _ _ _ _ q892 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q894 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true)
     have q895 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) q894
     have q896 := Oom.fuse_pos _ _ _ _ _ _ q893 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q891 q895
     have q897 := Oom.fuse_left _ _ _ _ _ _ q358 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q898 := Oom.fuse_cancel _ _ _ _ _ _ q897 q884 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q899 := Oom.fuse_both _ _ _ _ _ _ q898 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q900 := Oom.fuse_neg _ _ _ _ _ _ q899 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q896
     have q901 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q884 (Oom.dot (Int.ofNat 1) (Oom.L (width t.D.ty)) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
       (Int.negSucc 0) q884 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ (And.left q857) q887 q900
     have q902 := Oom.fuse_cancel _ _ _ _ _ _ q362 q884 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q903 := Oom.fuse_both _ _ _ _ _ _ q902 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
     have q904 := Oom.fuse_pos _ _ _ _ _ _ q903 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q901)
     have q905 := Oom.fuse_left _ _ _ _ _ _ q358 q884 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q906 := Oom.fuse_cancel _ _ _ _ _ _ q905 (Oom.L q853) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q907 := Oom.fuse_both _ _ _ _ _ _ q906 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q908 := Oom.fuse_neg _ _ _ _ _ _ q907 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q904
     have q909 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q853) (Oom.dot (Int.ofNat 1) q884 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q856) q908
     have q910 := Oom.fuse_cancel _ _ _ _ _ _ q362 (Oom.L q853) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q911 := Oom.fuse_both _ _ _ _ _ _ q910 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
     have q912 := Oom.fuse_pos _ _ _ _ _ _ q911 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q909)
     have q913 := Oom.fuse_left _ _ _ _ _ _ q358 (Oom.L q853) (Int.ofNat 1) (Int.ofNat 1) rfl
     let q914 := Oom.L (q853 + q854)
     have q915 := Oom.fuse_cancel _ _ _ _ _ _ q913 q914 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q916 := Oom.fuse_both _ _ _ _ _ _ q915 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q917 := Oom.fuse_neg _ _ _ _ _ _ q916 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q912
     have q918 := Oom.fuse_cancel _ _ _ _ _ _ q244 (Oom.L (Nat.card t.g.T.ty)) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q919 := Oom.fuse_both _ _ _ _ _ _ q918 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q920 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card t.g.T.ty)) (Oom.dot (Int.ofNat 1) q33 Oom.dotZ))) (Oom.Laws.L_leRow _ _ (@labels c f t))
     have q921 := Oom.fuse_pos _ _ _ _ _ _ q919 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q920
     have q922 := Oom.fuse_left _ _ _ _ _ _ q280 (Oom.L (Nat.card t.g.T.ty)) (Int.ofNat 1) (Int.ofNat 1) rfl
     let q923 := Oom.L (Nat.clog 2 (Nat.card t.g.T.ty))
     have q924 := Oom.fuse_cancel _ _ _ _ _ _ q922 q923 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q925 := Oom.fuse_both _ _ _ _ _ _ q924 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q926 := Oom.fuse_neg _ _ _ _ _ _ q925 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q921
     have q927 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q923 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card t.g.T.ty)) Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.C.self _)) q926
     have q928 := Oom.fuse_cancel _ _ _ _ _ _ q244 q923 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q929 := Oom.fuse_both _ _ _ _ _ _ q928 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q930 := Oom.fuse_pos _ _ _ _ _ _ q929 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q927)
     have q931 := Oom.fuse_left _ _ _ _ _ _ q280 q923 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q932 := Oom.fuse_cancel _ _ _ _ _ _ q931 (Oom.L q854) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q933 := Oom.fuse_both _ _ _ _ _ _ q932 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q934 := Oom.fuse_neg _ _ _ _ _ _ q933 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q930
     have q935 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q854) (Oom.dot (Int.ofNat 1) q923 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q854 _ (@Oom.eq_le q854 _
       (@Circuit.width_alpha _))) q934
     have q936 := Oom.fuse_right _ _ _ _ _ _ q402 q33 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q937 := Oom.fuse_cancel _ _ _ _ _ _ q936 (Oom.L q854) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q938 := Oom.fuse_both _ _ _ _ _ _ q937 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q939 := Oom.fuse_cancel _ _ _ _ _ _ q362 q33 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q940 := Oom.fuse_both _ _ _ _ _ _ q939 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
     have q941 := Oom.fuse_pos _ _ _ _ _ _ q940 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q378)
     have q942 := Oom.fuse_pos _ _ _ _ _ _ q938 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q941 (Oom.FM.Forward.toHolds _ _ q935)
     have q943 := Oom.fuse_left _ _ _ _ _ _ q358 (Oom.L q854) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q944 := Oom.fuse_cancel _ _ _ _ _ _ q943 q914 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q945 := Oom.fuse_both _ _ _ _ _ _ q944 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q946 := Oom.fuse_neg _ _ _ _ _ _ q945 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q942
     have q947 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q914 (Oom.dot (Int.ofNat 1) (Oom.L q853) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
       (Int.negSucc 0) q914 (Oom.dot (Int.ofNat 1) (Oom.L q854) Oom.dotZ)))) _ (And.left q855) q917 q946
     have q948 := Oom.fuse_cancel _ _ _ _ _ _ q362 q914 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q949 := Oom.fuse_both _ _ _ _ _ _ q948 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
     have q950 := Oom.fuse_pos _ _ _ _ _ _ q949 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q947)
     have q951 := Oom.fuse_left _ _ _ _ _ _ q358 q914 (Int.ofNat 1) (Int.ofNat 1) rfl
     let q952 := Oom.L q840
     have q953 := Oom.fuse_cancel _ _ _ _ _ _ q951 q952 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q954 := Oom.fuse_both _ _ _ _ _ _ q953 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
     have q955 := Oom.fuse_neg _ _ _ _ _ _ q954 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q950
     have q956 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q952 (Oom.dot (Int.ofNat 1) q914 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q840 _ (@Oom.eq_le q840 _ (@width_prod _ _ _ _ q811
       (Circuit.instFinitePinTy t.g.T)))) q955
     have q957 := Oom.fuse_cancel _ _ _ _ _ _ q362 q952 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q958 := Oom.fuse_both _ _ _ _ _ _ q957 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
     have q959 := Oom.fuse_pos _ _ _ _ _ _ q958 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q956)
     have q960 := Oom.fuse_left _ _ _ _ _ _ q358 q952 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q961 := Oom.fuse_cancel _ _ _ _ _ _ q960 q843 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q962 := Oom.fuse_both _ _ _ _ _ _ q961 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
     have q963 := Oom.fuse_neg _ _ _ _ _ _ q962 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q959
     let q964 := Oom.dot (Int.ofNat 1) q952 Oom.dotZ
     have q965 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q843 q964))) _ (Oom.Laws.L_leRow _ _ q852) q963
     have q966 := Oom.fuse_left _ _ _ _ _ _ q353 (Oom.L q601) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q967 := Oom.fuse_cancel _ _ _ _ _ _ q966 q843 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q968 := Oom.fuse_both _ _ _ _ _ _ q967 Oom.dotU (Int.negSucc 2) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q969 := Oom.fuse_pos _ _ _ _ _ _ q968 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q663 (Oom.FM.Forward.toHolds _ _ q965)
     have q970 := Oom.fuse_neg _ _ _ _ _ _ q850 rfl rfl rfl false false q969
     have q971 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2)
     have q972 := Oom.fuse_right _ _ _ _ _ _ q971 q65 (Int.ofNat 2) (Int.negSucc 0) rfl
     have q973 := Oom.fuse_cancel _ _ _ _ _ _ q972 q842 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q974 := Oom.fuse_both _ _ _ _ _ _ q973 Oom.dotU (Int.negSucc 0) (Int.ofNat 3) (Int.negSucc 1) rfl
     have q975 := Oom.fuse_neg _ _ _ _ _ _ q974 rfl rfl rfl false false q648
     have q976 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q846 q970 q975)
     have q977 := Oom.fuse_cancel _ _ _ _ _ _ q349 q842 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q978 := Oom.fuse_both _ _ _ _ _ _ q977 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
     have q979 := Oom.fuse_pos _ _ _ _ _ _ q978 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q976
     have q980 := Oom.fuse_left _ _ _ _ _ _ q341 q842 (Int.ofNat 1) (Int.ofNat 1) rfl
     let q981 := @Oom.L (@Finset.sum (f.D.ty × Bool) ℕ _ (@Finset.univ (f.D.ty × Bool) (Fintype.ofFinite (f.D.ty × Bool))) (fun i => q840))
     have q982 := Oom.fuse_cancel _ _ _ _ _ _ q980 q981 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q983 := Oom.fuse_both _ _ _ _ _ _ q982 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
     have q984 := Oom.fuse_neg _ _ _ _ _ _ q983 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q979
     have q985 := @Oom.sum_bound (f.D.ty × Bool) (Fintype.ofFinite (f.D.ty × Bool)) (fun i => q840)
     have q986 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q981 (Oom.dot (Int.ofNat 1) q842 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q985) q984
     have q987 := Oom.fuse_cancel _ _ _ _ _ _ q349 q981 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q988 := Oom.fuse_both _ _ _ _ _ _ q987 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
     have q989 := Oom.fuse_pos _ _ _ _ _ _ q988 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q986)
     have q990 := Oom.fuse_left _ _ _ _ _ _ q341 q981 (Int.ofNat 1) (Int.ofNat 1) rfl
     let q991 := Oom.L (tally fun (i : f.D.ty × Bool) => q840)
     have q992 := Oom.fuse_cancel _ _ _ _ _ _ q990 q991 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q993 := Oom.fuse_both _ _ _ _ _ _ q992 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
     have q994 := Oom.fuse_neg _ _ _ _ _ _ q993 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q989
     have q995 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q991 (Oom.dot (Int.ofNat 1) q981 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) q994
     have q996 := Oom.fuse_cancel _ _ _ _ _ _ q349 q991 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q997 := Oom.fuse_both _ _ _ _ _ _ q996 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
     have q998 := Oom.fuse_pos _ _ _ _ _ _ q997 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q995)
     have q999 := Oom.fuse_left _ _ _ _ _ _ q341 q991 (Int.ofNat 1) (Int.ofNat 1) rfl
     let q1000 := Oom.L q822
     have q1001 := Oom.fuse_cancel _ _ _ _ _ _ q999 q1000 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q1002 := Oom.fuse_both _ _ _ _ _ _ q1001 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
     have q1003 := Oom.fuse_neg _ _ _ _ _ _ q1002 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q998
     have q1004 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1000 (Oom.dot (Int.ofNat 1) q991 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q822 _ (@Oom.eq_le q822 _ (@width_pi _ _ _ q393 (fun
       (q810 : f.D.ty × Bool) => q812)))) q1003
     have q1005 := Oom.fuse_cancel _ _ _ _ _ _ q349 q1000 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1006 := Oom.fuse_both _ _ _ _ _ _ q1005 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
     have q1007 := Oom.fuse_pos _ _ _ _ _ _ q1006 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1004)
     have q1008 := Oom.fuse_left _ _ _ _ _ _ q341 q1000 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1009 := Oom.fuse_cancel _ _ _ _ _ _ q1008 q825 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q1010 := Oom.fuse_both _ _ _ _ _ _ q1009 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
     have q1011 := Oom.fuse_neg _ _ _ _ _ _ q1010 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1007
     have q1012 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q825 (Oom.dot (Int.ofNat 1) q1000 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q838) q1011
     have q1013 := Oom.fuse_pos _ _ _ _ _ _ q836 rfl rfl rfl true _ q443 (Oom.FM.Forward.toHolds _ _ q1012)
     have q1014 := Oom.fuse_neg _ _ _ _ _ _ q832 rfl rfl rfl false false q1013
     have q1015 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 2000000000000000023)
     have q1016 := Oom.fuse_cancel _ _ _ _ _ _ q1015 q65 (Int.negSucc 1) (Int.ofNat 1) rfl
     have q1017 := Oom.fuse_both _ _ _ _ _ _ q1016 Oom.dotU (Int.negSucc 22) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
     have q1018 := Oom.fuse_pos _ _ _ _ _ _ q1017 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q81
     have q1019 := Oom.fuse_left _ _ _ _ _ _ q42 q65 (Int.negSucc 1) (Int.negSucc 1) rfl
     have q1020 := Oom.fuse_cancel _ _ _ _ _ _ q1019 q33 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q1021 := Oom.fuse_both _ _ _ _ _ _ q1020 Oom.dotU (Int.negSucc 3) (Int.negSucc 18) (Int.negSucc 22) rfl
     have q1022 := Oom.fuse_pos _ _ _ _ _ _ q1021 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1018 q212
     have q1023 := Oom.fuse_cancel _ _ _ _ _ _ q342 q824 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q1024 := Oom.fuse_both _ _ _ _ _ _ q1023 Oom.dotU (Int.negSucc 0) (Int.ofNat 3) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
     have q1025 := Oom.fuse_neg _ _ _ _ _ _ q1024 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1022
     have q1026 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q828 q1014 q1025)
     have q1027 := Oom.fuse_cancel _ _ _ _ _ _ q350 q824 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1028 := Oom.fuse_both _ _ _ _ _ _ q1027 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1029 := Oom.fuse_pos _ _ _ _ _ _ q1028 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1026
     let q1030 := @Oom.L (@Finset.sum (Vec t.k) ℕ _ (@Finset.univ (Vec t.k) (Fintype.ofFinite (Vec t.k))) (fun i => q822))
     have q1031 := Oom.fuse_left _ _ _ _ _ _ q342 q824 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1032 := Oom.fuse_cancel _ _ _ _ _ _ q1031 q1030 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1033 := Oom.fuse_both _ _ _ _ _ _ q1032 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
     have q1034 := Oom.fuse_neg _ _ _ _ _ _ q1033 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1029
     have q1035 := @Oom.sum_bound (Vec t.k) (Fintype.ofFinite (Vec t.k)) (fun i => q822)
     have q1036 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1030 (Oom.dot (Int.ofNat 1) q824 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q1035) q1034
     have q1037 := Oom.fuse_cancel _ _ _ _ _ _ q350 q1030 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1038 := Oom.fuse_both _ _ _ _ _ _ q1037 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1039 := Oom.fuse_pos _ _ _ _ _ _ q1038 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1036)
     let q1040 := Oom.L (tally fun (i : Vec t.k) => q822)
     have q1041 := Oom.fuse_left _ _ _ _ _ _ q342 q1030 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1042 := Oom.fuse_cancel _ _ _ _ _ _ q1041 q1040 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1043 := Oom.fuse_both _ _ _ _ _ _ q1042 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
     have q1044 := Oom.fuse_neg _ _ _ _ _ _ q1043 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1039
     have q1045 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1040 (Oom.dot (Int.ofNat 1) q1030 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) q1044
     have q1046 := Oom.fuse_cancel _ _ _ _ _ _ q350 q1040 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1047 := Oom.fuse_both _ _ _ _ _ _ q1046 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1048 := Oom.fuse_pos _ _ _ _ _ _ q1047 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1045)
     let q1049 := Oom.L q818
     have q1050 := Oom.fuse_left _ _ _ _ _ _ q342 q1040 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1051 := Oom.fuse_cancel _ _ _ _ _ _ q1050 q1049 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1052 := Oom.fuse_both _ _ _ _ _ _ q1051 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
     have q1053 := Oom.fuse_neg _ _ _ _ _ _ q1052 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1048
     have q1054 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1049 (Oom.dot (Int.ofNat 1) q1040 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q818 _ (@Oom.eq_le q818 _ (@width_pi _ _ _ q18 (fun
       (q809 : Vec t.k) => q813)))) q1053
     have q1055 := Oom.fuse_cancel _ _ _ _ _ _ q350 q1049 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1056 := Oom.fuse_both _ _ _ _ _ _ q1055 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1057 := Oom.fuse_pos _ _ _ _ _ _ q1056 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1054)
     let q1058 := Oom.L (q818 + q819)
     have q1059 := Oom.fuse_left _ _ _ _ _ _ q342 q1049 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1060 := Oom.fuse_cancel _ _ _ _ _ _ q1059 q1058 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1061 := Oom.fuse_both _ _ _ _ _ _ q1060 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
     have q1062 := Oom.fuse_neg _ _ _ _ _ _ q1061 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1057
     let q1064 := Nat.card q8.ty
     let q1065 := peak fun (i : q8.ty) => q840
     let q1066 := Oom.L (q1064 * q1065)
     let q1067 := Oom.L q1065
     let q1068 := Oom.L q1064
     let q1069 := Oom.dot (Int.ofNat 1) q1068 Oom.dotZ
     have q1072 := fun (q1063 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1066 (Oom.dot (Int.ofNat 1) q1067 q1069)))) (q1070 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
       (Int.negSucc 0) q1066 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q1064 q1065 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1066 _ _ _ (@Oom.Order.step _ _ q1068 q1067 _ q1069 rfl) rfl) q1063) q1070
     have q1073 := Oom.fuse_left _ _ _ _ _ _ q595 q1068 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1074 := Oom.fuse_left _ _ _ _ _ _ q1073 q1067 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
     have q1075 := Oom.fuse_cancel _ _ _ _ _ _ q1074 q1066 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1076 := Oom.fuse_both _ _ _ _ _ _ q1075 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
     have q1077 := Oom.fuse_left _ _ _ _ _ _ q362 q33 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q1078 := Oom.fuse_left _ _ _ _ _ _ q1077 q1068 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1079 := Oom.fuse_cancel _ _ _ _ _ _ q1078 q1067 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1080 := Oom.fuse_both _ _ _ _ _ _ q1079 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1081 := Oom.fuse_cancel _ _ _ _ _ _ q244 q1068 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1082 := Oom.fuse_both _ _ _ _ _ _ q1081 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q1083 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1068 (Oom.dot (Int.ofNat 1) q33 Oom.dotZ))) (Oom.Laws.L_leRow _ _ (@edges c f t))
     have q1084 := Oom.fuse_pos _ _ _ _ _ _ q1082 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1083
     have q1086 := peak_le (fun (q1085 : q8.ty) => Nat.le_refl q840)
     have q1087 := Oom.fuse_cancel _ _ _ _ _ _ q960 q1067 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q1088 := Oom.fuse_both _ _ _ _ _ _ q1087 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
     have q1089 := Oom.fuse_neg _ _ _ _ _ _ q1088 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q959
     have q1090 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1067 q964))) _ (Oom.Laws.L_leRow _ _ q1086) q1089
     have q1091 := Oom.fuse_pos _ _ _ _ _ _ q1080 rfl rfl rfl true _ q1084 (Oom.FM.Forward.toHolds _ _ q1090)
     have q1092 := Oom.fuse_neg _ _ _ _ _ _ q1076 rfl rfl rfl false false q1091
     have q1093 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000022)
     have q1094 := Oom.fuse_cancel _ _ _ _ _ _ q1093 q65 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q1095 := Oom.fuse_both _ _ _ _ _ _ q1094 Oom.dotU (Int.negSucc 21) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
     have q1096 := Oom.fuse_pos _ _ _ _ _ _ q1095 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q81
     have q1097 := Oom.fuse_both _ _ _ _ _ _ q410 Oom.dotU (Int.negSucc 2) (Int.negSucc 18) (Int.negSucc 21) rfl
     have q1098 := Oom.fuse_pos _ _ _ _ _ _ q1097 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1096 q212
     have q1099 := Oom.fuse_cancel _ _ _ _ _ _ q595 q1066 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q1100 := Oom.fuse_both _ _ _ _ _ _ q1099 Oom.dotU (Int.negSucc 0) (Int.ofNat 2) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
     have q1101 := Oom.fuse_neg _ _ _ _ _ _ q1100 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1098
     have q1102 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1072 q1092 q1101)
     have q1103 := Oom.fuse_cancel _ _ _ _ _ _ q676 q1066 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1104 := Oom.fuse_both _ _ _ _ _ _ q1103 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1105 := Oom.fuse_pos _ _ _ _ _ _ q1104 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1102
     have q1106 := @Finite.of_fintype q8.ty q8.fin
     let q1107 := @Oom.L (@Finset.sum q8.ty ℕ _ (@Finset.univ q8.ty (Fintype.ofFinite q8.ty)) (fun i => q840))
     have q1108 := Oom.fuse_left _ _ _ _ _ _ q595 q1066 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1109 := Oom.fuse_cancel _ _ _ _ _ _ q1108 q1107 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1110 := Oom.fuse_both _ _ _ _ _ _ q1109 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
     have q1111 := Oom.fuse_neg _ _ _ _ _ _ q1110 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1105
     have q1112 := @Oom.sum_bound q8.ty (Fintype.ofFinite q8.ty) (fun i => q840)
     have q1113 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1107 (Oom.dot (Int.ofNat 1) q1066 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q1112) q1111
     have q1114 := Oom.fuse_cancel _ _ _ _ _ _ q676 q1107 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1115 := Oom.fuse_both _ _ _ _ _ _ q1114 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1116 := Oom.fuse_pos _ _ _ _ _ _ q1115 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1113)
     let q1117 := Oom.L (tally fun (i : q8.ty) => q840)
     have q1118 := Oom.fuse_left _ _ _ _ _ _ q595 q1107 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1119 := Oom.fuse_cancel _ _ _ _ _ _ q1118 q1117 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1120 := Oom.fuse_both _ _ _ _ _ _ q1119 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
     have q1121 := Oom.fuse_neg _ _ _ _ _ _ q1120 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1116
     have q1122 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1117 (Oom.dot (Int.ofNat 1) q1107 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) q1121
     have q1123 := Oom.fuse_cancel _ _ _ _ _ _ q676 q1117 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1124 := Oom.fuse_both _ _ _ _ _ _ q1123 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1125 := Oom.fuse_pos _ _ _ _ _ _ q1124 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1122)
     let q1126 := Oom.L q819
     have q1127 := Oom.fuse_left _ _ _ _ _ _ q595 q1117 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1128 := Oom.fuse_cancel _ _ _ _ _ _ q1127 q1126 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1129 := Oom.fuse_both _ _ _ _ _ _ q1128 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
     have q1130 := Oom.fuse_neg _ _ _ _ _ _ q1129 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1125
     have q1131 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1126 (Oom.dot (Int.ofNat 1) q1117 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q819 _ (@Oom.eq_le q819 _ (@width_pi _ _ _
       (@Finite.of_fintype q8.ty q8.fin) (fun (q815 : q8.ty) => q812)))) q1130
     have q1132 := Oom.fuse_cancel _ _ _ _ _ _ q353 q33 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q1133 := Oom.fuse_cancel _ _ _ _ _ _ q1132 q1126 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1134 := Oom.fuse_both _ _ _ _ _ _ q1133 Oom.dotU (Int.negSucc 2) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q1135 := Oom.fuse_pos _ _ _ _ _ _ q1134 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q501 (Oom.FM.Forward.toHolds _ _ q1131)
     have q1136 := Oom.fuse_left _ _ _ _ _ _ q342 q1126 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1137 := Oom.fuse_cancel _ _ _ _ _ _ q1136 q1058 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1138 := Oom.fuse_both _ _ _ _ _ _ q1137 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
     have q1139 := Oom.fuse_neg _ _ _ _ _ _ q1138 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1135
     have q1140 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1058 (Oom.dot (Int.ofNat 1) q1049 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1058
       (Oom.dot (Int.ofNat 1) q1126 Oom.dotZ)))) _ (And.left q820) q1062 q1139
     have q1141 := Oom.fuse_cancel _ _ _ _ _ _ q350 q1058 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1142 := Oom.fuse_both _ _ _ _ _ _ q1141 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1143 := Oom.fuse_pos _ _ _ _ _ _ q1142 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1140)
     let q1144 := Oom.L (width ((Vec t.k → f.D.ty × Bool → Option t.D.ty × t.g.T.ty) × (q8.ty → Option t.D.ty × t.g.T.ty)))
     have q1145 := Oom.fuse_left _ _ _ _ _ _ q342 q1058 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1146 := Oom.fuse_cancel _ _ _ _ _ _ q1145 q1144 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1147 := Oom.fuse_both _ _ _ _ _ _ q1146 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
     have q1148 := Oom.fuse_neg _ _ _ _ _ _ q1147 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1143
     have q1149 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1144 (Oom.dot (Int.ofNat 1) q1058 Oom.dotZ)))) _ q817 q1148
     have q1150 := Oom.fuse_cancel _ _ _ _ _ _ q350 q1144 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1151 := Oom.fuse_both _ _ _ _ _ _ q1150 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1152 := Oom.fuse_pos _ _ _ _ _ _ q1151 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1149)
     let q1153 := Oom.L q796
     have q1154 := Oom.fuse_left _ _ _ _ _ _ q342 q1144 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1155 := Oom.fuse_cancel _ _ _ _ _ _ q1154 q1153 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1156 := Oom.fuse_both _ _ _ _ _ _ q1155 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
     have q1157 := Oom.fuse_neg _ _ _ _ _ _ q1156 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1152
     have q1158 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1153 (Oom.dot (Int.ofNat 1) q1144 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q796 _ (@Oom.eq_le q796 _
       (@Routes.bus_width _ _ _ _ _))) q1157
     have q1159 := Oom.fuse_cancel _ _ _ _ _ _ q350 q1153 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1160 := Oom.fuse_both _ _ _ _ _ _ q1159 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1161 := Oom.fuse_pos _ _ _ _ _ _ q1160 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1158)
     have q1162 := Oom.fuse_left _ _ _ _ _ _ q342 q1153 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1163 := Oom.fuse_cancel _ _ _ _ _ _ q1162 q799 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1164 := Oom.fuse_both _ _ _ _ _ _ q1163 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
     have q1165 := Oom.fuse_neg _ _ _ _ _ _ q1164 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1161
     have q1166 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q799 (Oom.dot (Int.ofNat 1) q1153 Oom.dotZ)))) _ q808 q1165
     have q1167 := Oom.fuse_left _ _ _ _ _ _ q350 (Oom.L (Nat.card Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1168 := Oom.fuse_cancel _ _ _ _ _ _ q1167 q799 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1169 := Oom.fuse_both _ _ _ _ _ _ q1168 Oom.dotU (Int.negSucc 4) (Int.ofNat 4) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q1170 := Oom.fuse_cancel _ _ _ _ _ _ q42 (Oom.L (Nat.card Bool)) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1171 := Oom.fuse_both _ _ _ _ _ _ q1170 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
     have q1172 := Oom.fuse_pos _ _ _ _ _ _ q1171 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q639)
     have q1173 := Oom.fuse_pos _ _ _ _ _ _ q1169 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1172 (Oom.FM.Forward.toHolds _ _ q1166)
     have q1174 := Oom.fuse_neg _ _ _ _ _ _ q806 rfl rfl rfl false false q1173
     have q1175 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 2000000000000000025)
     have q1176 := Oom.fuse_cancel _ _ _ _ _ _ q1175 q65 (Int.negSucc 1) (Int.ofNat 1) rfl
     have q1177 := Oom.fuse_both _ _ _ _ _ _ q1176 Oom.dotU (Int.negSucc 24) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
     have q1178 := Oom.fuse_pos _ _ _ _ _ _ q1177 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q81
     have q1179 := Oom.fuse_both _ _ _ _ _ _ q1020 Oom.dotU (Int.negSucc 5) (Int.negSucc 18) (Int.negSucc 24) rfl
     have q1180 := Oom.fuse_pos _ _ _ _ _ _ q1179 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1178 q212
     have q1181 := Oom.fuse_cancel _ _ _ _ _ _ q342 q798 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q1182 := Oom.fuse_both _ _ _ _ _ _ q1181 Oom.dotU (Int.negSucc 0) (Int.ofNat 5) (Int.negSucc 5) (@Eq.refl ℤ (Int.negSucc 5))
     have q1183 := Oom.fuse_neg _ _ _ _ _ _ q1182 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1180
     have q1184 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q802 q1174 q1183)
     have q1185 := Oom.fuse_cancel _ _ _ _ _ _ q350 q798 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1186 := Oom.fuse_both _ _ _ _ _ _ q1185 Oom.dotU (Int.negSucc 4) (Int.ofNat 5) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1187 := Oom.fuse_pos _ _ _ _ _ _ q1186 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1184
     let q1188 := @Oom.L (@Finset.sum Bool ℕ _ (@Finset.univ Bool (Fintype.ofFinite Bool)) (fun i => q796))
     have q1189 := Oom.fuse_left _ _ _ _ _ _ q342 q798 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1190 := Oom.fuse_cancel _ _ _ _ _ _ q1189 q1188 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1191 := Oom.fuse_both _ _ _ _ _ _ q1190 Oom.dotU (Int.ofNat 0) (Int.ofNat 5) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
     have q1192 := Oom.fuse_neg _ _ _ _ _ _ q1191 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1187
     have q1193 := @Oom.sum_bound Bool (Fintype.ofFinite Bool) (fun i => q796)
     have q1194 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1188 (Oom.dot (Int.ofNat 1) q798 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q1193) q1192
     have q1195 := Oom.fuse_cancel _ _ _ _ _ _ q350 q1188 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1196 := Oom.fuse_both _ _ _ _ _ _ q1195 Oom.dotU (Int.negSucc 4) (Int.ofNat 5) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1197 := Oom.fuse_pos _ _ _ _ _ _ q1196 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1194)
     let q1198 := Oom.L (tally fun (i : Bool) => q796)
     have q1199 := Oom.fuse_left _ _ _ _ _ _ q342 q1188 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1200 := Oom.fuse_cancel _ _ _ _ _ _ q1199 q1198 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1201 := Oom.fuse_both _ _ _ _ _ _ q1200 Oom.dotU (Int.ofNat 0) (Int.ofNat 5) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
     have q1202 := Oom.fuse_neg _ _ _ _ _ _ q1201 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1197
     have q1203 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1198 (Oom.dot (Int.ofNat 1) q1188 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) q1202
     have q1204 := Oom.fuse_cancel _ _ _ _ _ _ q350 q1198 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1205 := Oom.fuse_both _ _ _ _ _ _ q1204 Oom.dotU (Int.negSucc 4) (Int.ofNat 5) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1206 := Oom.fuse_pos _ _ _ _ _ _ q1205 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1203)
     let q1207 := Oom.L q344
     have q1208 := Oom.fuse_left _ _ _ _ _ _ q342 q1198 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1209 := Oom.fuse_cancel _ _ _ _ _ _ q1208 q1207 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1210 := Oom.fuse_both _ _ _ _ _ _ q1209 Oom.dotU (Int.ofNat 0) (Int.ofNat 5) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
     have q1211 := Oom.fuse_neg _ _ _ _ _ _ q1210 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1206
     have q1212 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1207 (Oom.dot (Int.ofNat 1) q1198 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q344 _ (@Oom.eq_le q344 _
       (@width_pi Bool _ _ Bool.instFinite (fun (q12 : Bool) => q13)))) q1211
     have q1213 := Oom.fuse_cancel _ _ _ _ _ _ q350 q1207 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1214 := Oom.fuse_both _ _ _ _ _ _ q1213 Oom.dotU (Int.negSucc 4) (Int.ofNat 5) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1215 := Oom.fuse_pos _ _ _ _ _ _ q1214 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1212)
     have q1216 := Oom.fuse_left _ _ _ _ _ _ q342 q1207 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1217 := Oom.fuse_cancel _ _ _ _ _ _ q1216 q345 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1218 := Oom.fuse_both _ _ _ _ _ _ q1217 Oom.dotU (Int.ofNat 1) (Int.ofNat 6) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
     have q1219 := Oom.fuse_neg _ _ _ _ _ _ q1218 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1215
     have q1220 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q345 (Oom.dot (Int.ofNat 1) q355 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q345
       (Oom.dot (Int.ofNat 1) q1207 Oom.dotZ)))) _ (And.left (@Oom.Laws.L_add_up q343 q344 _ rfl)) q794 q1219
     have q1221 := Oom.fuse_pos _ _ _ _ _ _ q352 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1220)
     have q1222 := Oom.fuse_neg _ _ _ _ _ _ q348 rfl rfl rfl false false q1221
     have q1223 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q318 (Oom.dot (Int.ofNat 1) q345 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q311 _ (@Oom.eq_le q311 _
       (@width_prod _ _ _ _ q11 q14))) q1222
     have q1224 := Oom.fuse_pos _ _ _ _ _ _ q320 rfl rfl rfl true _ q340 (Oom.FM.Forward.toHolds _ _ q1223)
     let q1225 := Oom.L (q311 + q312)
     have q1226 := Oom.fuse_left _ _ _ _ _ _ q252 q318 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1227 := Oom.fuse_cancel _ _ _ _ _ _ q1226 q1225 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1228 := Oom.fuse_both _ _ _ _ _ _ q1227 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1229 := Oom.fuse_neg _ _ _ _ _ _ q1228 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1224
     let q1231 := width (Fin q7 → Bool)
     let q1232 := Oom.L (q417 * peak fun (i : Vec t.k) => q1231)
     let q1233 := Oom.L (peak fun (i : Vec t.k) => q1231)
     have q1236 := fun (q1230 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1232 (Oom.dot (Int.ofNat 1) q1233 q419)))) (q1234 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
       (Int.negSucc 0) q1232 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q417 _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1232 _ _ _ (@Oom.Order.step _ _ _ q1233 _ q419 rfl) rfl) q1230) q1234
     have q1237 := Oom.fuse_left _ _ _ _ _ _ q252 (Oom.L q417) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1238 := Oom.fuse_left _ _ _ _ _ _ q1237 q1233 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
     have q1239 := Oom.fuse_cancel _ _ _ _ _ _ q1238 q1232 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1240 := Oom.fuse_both _ _ _ _ _ _ q1239 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1241 := Oom.fuse_left _ _ _ _ _ _ q44 q33 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q1242 := Oom.fuse_left _ _ _ _ _ _ q1241 (Oom.L q417) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
     have q1243 := Oom.fuse_cancel _ _ _ _ _ _ q1242 q1233 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1244 := Oom.fuse_both _ _ _ _ _ _ q1243 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1246 := peak_le (fun (q1245 : Vec t.k) => Nat.le_refl q1231)
     have q1247 := @width_pi _ _ _ (@Finite.of_fintype (Fin q7) (Fin.fintype q7)) (fun (q20 : Fin q7) => instFinitePinBool)
     have q1248 := @Finite.of_fintype (Fin q7) (Fin.fintype q7)
     have q1249 := @Eq.refl ℕ (@Finset.sum (Fin q7) ℕ _ (@Finset.univ (Fin q7) (Fintype.ofFinite (Fin q7))) (fun i => width Bool))
     have q1250 := Oom.eq_le (tally fun (i : Fin q7) => width Bool) _ q1249
     let q1252 := Oom.L (Nat.card (Fin q7) * peak fun (i : Fin q7) => width Bool)
     let q1253 := Oom.L (peak fun (i : Fin q7) => width Bool)
     have q1256 := fun (q1251 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1252 (Oom.dot (Int.ofNat 1) q1253 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card (Fin q7))) Oom.dotZ))))) (q1254 : Oom.Miss false (Oom.dot
       (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1252 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1252 _ _ _ (@Oom.Order.step _ _ _ q1253 _ _ rfl) rfl) q1251) q1254
     have q1257 := Oom.fuse_left _ _ _ _ _ _ q32 (Oom.L (Nat.card (Fin q7))) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1258 := Oom.fuse_left _ _ _ _ _ _ q1257 q1253 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
     have q1259 := Oom.fuse_cancel _ _ _ _ _ _ q1258 q1252 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1260 := Oom.fuse_both _ _ _ _ _ _ q1259 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1261 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin q7))
     have q1262 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (f.progress * c.p ^ 20 :))
     let q1263 := Oom.L (f.progress * c.p ^ 20)
     let q1264 := Oom.L (c.p ^ 20)
     have q1265 := Oom.fuse_left _ _ _ _ _ _ q30 q1264 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1266 := Oom.fuse_cancel _ _ _ _ _ _ q1265 q31 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1267 := Oom.fuse_cancel _ _ _ _ _ _ q1266 q1263 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1268 := Oom.fuse_both _ _ _ _ _ _ q1267 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1269 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.p ^ 20 :)) _ (@Eq.refl ℕ 20) (@Eq.refl Bool true)
     have q1270 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 20)
     have q1271 := Oom.fuse_right _ _ _ _ _ _ q1270 q29 (Int.ofNat 20) (Int.negSucc 0) rfl
     have q1272 := Oom.fuse_left _ _ _ _ _ _ q1271 (Oom.L c.p) (Int.ofNat 20) (Int.ofNat 1) rfl
     have q1273 := Oom.fuse_cancel _ _ _ _ _ _ q1272 q1264 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q1274 := Oom.fuse_both _ _ _ _ _ _ q1273 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q1275 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.p_eq c))
     have q1276 := Oom.fuse_right _ _ _ _ _ _ q28 q29 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1277 := Oom.fuse_left _ _ _ _ _ _ q1276 (Oom.L (2 ^ c.dp) :) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1278 := Oom.fuse_cancel _ _ _ _ _ _ q1277 (Oom.L c.p) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q1279 := Oom.fuse_both _ _ _ _ _ _ q1278 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1280 := Oom.fuse_cancel _ _ _ _ _ _ q42 q29 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q1281 := Oom.fuse_cancel _ _ _ _ _ _ q1280 (Oom.L (2 ^ c.dp) :) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1282 := Oom.fuse_both _ _ _ _ _ _ q1281 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q1283 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dp :))
     have q1284 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dp)) (Oom.dot (Int.ofNat 1) q29 Oom.dotZ)) :) q1283
     have q1285 := Oom.fuse_pos _ _ _ _ _ _ q1282 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1284
     have q1286 := Oom.fuse_neg _ _ _ _ _ _ q1279 rfl rfl rfl false false q1285
     have q1287 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.p) (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dp)) Oom.dotZ))) :) _ q1275 q1286
     have q1288 := Oom.fuse_cancel _ _ _ _ _ _ q1280 (Oom.L c.p) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1289 := Oom.fuse_both _ _ _ _ _ _ q1288 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q1290 := Oom.fuse_pos _ _ _ _ _ _ q1289 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1287)
     have q1291 := Oom.fuse_neg _ _ _ _ _ _ q1274 rfl rfl rfl false false q1290
     have q1292 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
       (Int.ofNat 20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
     have q1293 := Oom.fuse_cancel _ _ _ _ _ _ q1292 q65 (Int.negSucc 19999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q1294 := @Eq.refl ℤ (Int.negSucc 20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
     have q1295 := Oom.fuse_both _ _ _ _ _ _ q1293 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1294
     have q1296 := Oom.fuse_pos _ _ _ _ _ _ q1295 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q81
     have q1297 := Oom.fuse_both _ _ _ _ _ _ q67 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
     have q1298 := Oom.fuse_pos _ _ _ _ _ _ q1297 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1296 q147
     have q1299 := Oom.fuse_both _ _ _ _ _ _ q62 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
     have q1300 := Oom.fuse_pos _ _ _ _ _ _ q1299 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1298 q185
     have q1301 := Oom.fuse_cancel _ _ _ _ _ _ q30 q1264 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q1302 := Oom.fuse_both _ _ _ _ _ _ q1301 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
     have q1303 := Oom.fuse_neg _ _ _ _ _ _ q1302 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1300
     let q1304 := Oom.dot (Int.negSucc 0) q1264 Oom.dotZ
     let q1305 := Oom.dot (Int.negSucc 0) Oom.dotU q1304
     have q1306 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1264 (Oom.dot (Int.ofNat 20) (Oom.L c.p) Oom.dotZ)))) (Oom.Miss false q1305) _ q1269 q1291 q1303
     have q1307 := Oom.fuse_cancel _ _ _ _ _ _ q43 q1264 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1308 := Oom.fuse_both _ _ _ _ _ _ q1307 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q1309 := Oom.fuse_pos _ _ _ _ _ _ q1308 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1306)
     have q1310 := Oom.fuse_neg _ _ _ _ _ _ q1268 rfl rfl rfl false false q1309
     have q1311 := Oom.fuse_cancel _ _ _ _ _ _ q32 q1263 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q1312 := Oom.fuse_both _ _ _ _ _ _ q1311 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q1313 := Oom.fuse_both _ _ _ _ _ _ q198 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
     have q1314 := Oom.fuse_pos _ _ _ _ _ _ q1313 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1300 q197
     have q1315 := Oom.fuse_neg _ _ _ _ _ _ q1312 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1314
     have q1316 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1263 (Oom.dot (Int.ofNat 1) q31 (Oom.dot (Int.ofNat 1) q1264 Oom.dotZ))))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
       (Oom.dot (Int.negSucc 0) q1263 Oom.dotZ))) _ (And.left q1262) q1310 q1315
     have q1317 := Oom.fuse_cancel _ _ _ _ _ _ q44 q1263 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1318 := Oom.fuse_both _ _ _ _ _ _ q1317 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1319 := Oom.fuse_pos _ _ _ _ _ _ q1318 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1316)
     have q1320 := Oom.fuse_left _ _ _ _ _ _ q32 q1263 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1321 := Oom.fuse_cancel _ _ _ _ _ _ q1320 (Oom.L q7) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1322 := Oom.fuse_both _ _ _ _ _ _ q1321 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1323 := Oom.fuse_neg _ _ _ _ _ _ q1322 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1319
     have q1324 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q7) (Oom.dot (Int.ofNat 1) q1263 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q7 _ (@Oom.eq_le q7 _ rfl)) q1323
     have q1325 := Oom.fuse_cancel _ _ _ _ _ _ q44 (Oom.L q7) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1326 := Oom.fuse_both _ _ _ _ _ _ q1325 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1327 := Oom.fuse_pos _ _ _ _ _ _ q1326 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1324)
     have q1328 := Oom.fuse_left _ _ _ _ _ _ q32 (Oom.L q7) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1329 := Oom.fuse_cancel _ _ _ _ _ _ q1328 (Oom.L (Nat.card (Fin q7))) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1330 := Oom.fuse_both _ _ _ _ _ _ q1329 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1331 := Oom.fuse_neg _ _ _ _ _ _ q1330 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1327
     have q1332 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card (Fin q7))) (Oom.dot (Int.ofNat 1) (Oom.L q7) Oom.dotZ)))) _ q1261 q1331
     have q1333 := Oom.fuse_cancel _ _ _ _ _ _ q44 (Oom.L (Nat.card (Fin q7))) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1334 := Oom.fuse_both _ _ _ _ _ _ q1333 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1335 := Oom.fuse_pos _ _ _ _ _ _ q1334 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1332)
     have q1337 := peak_le (fun (q1336 : Fin q7) => Nat.le_refl (width Bool))
     have q1338 := Oom.fuse_cancel _ _ _ _ _ _ q446 q1253 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q1339 := Oom.fuse_both _ _ _ _ _ _ q1338 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q1340 := Oom.fuse_neg _ _ _ _ _ _ q1339 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q451
     have q1341 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1253 (Oom.dot (Int.ofNat 1) (Oom.L (width Bool)) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q1337) q1340
     have q1342 := Oom.fuse_left _ _ _ _ _ _ q51 (Oom.L (Nat.card (Fin q7))) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1343 := Oom.fuse_cancel _ _ _ _ _ _ q1342 q1253 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1344 := Oom.fuse_both _ _ _ _ _ _ q1343 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1345 := Oom.fuse_pos _ _ _ _ _ _ q1344 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1335 (Oom.FM.Forward.toHolds _ _ q1341)
     have q1346 := Oom.fuse_neg _ _ _ _ _ _ q1260 rfl rfl rfl false false q1345
     have q1347 := Oom.FM.Forward.lift2 _ _ _ q1256 q1346 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q32 q1252 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0)))
       (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1314)
     have q1348 := Oom.fuse_cancel _ _ _ _ _ _ q44 q1252 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1349 := Oom.fuse_both _ _ _ _ _ _ q1348 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1350 := Oom.fuse_pos _ _ _ _ _ _ q1349 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1347)
     have q1351 := Oom.fuse_left _ _ _ _ _ _ q32 q1252 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1352 := Oom.fuse_cancel _ _ _ _ _ _ q1351 (@Oom.L (@Finset.sum (Fin q7) ℕ _ (@Finset.univ (Fin q7) (Fintype.ofFinite (Fin q7))) (fun i => width Bool))) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1353 := Oom.fuse_both _ _ _ _ _ _ q1352 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1354 := Oom.fuse_neg _ _ _ _ _ _ q1353 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1350
     have q1355 := @Oom.sum_bound (Fin q7) (Fintype.ofFinite (Fin q7)) (fun i => width Bool)
     have q1356 := Oom.FM.Forward.lift1 (@Oom.Miss false (@Oom.dot (Int.ofNat 0) Oom.dotU (@Oom.dot (Int.negSucc 0) (@Oom.L (@Finset.sum (Fin q7) ℕ _ (@Finset.univ (Fin q7) (Fintype.ofFinite (Fin q7))) (fun i => width Bool))) (Oom.dot
       (Int.ofNat 1) q1252 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q1355) q1354
     have q1357 := Oom.fuse_cancel _ _ _ _ _ _ q44 (@Oom.L (@Finset.sum (Fin q7) ℕ _ (@Finset.univ (Fin q7) (Fintype.ofFinite (Fin q7))) (fun i => width Bool))) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1358 := Oom.fuse_both _ _ _ _ _ _ q1357 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1359 := Oom.fuse_pos _ _ _ _ _ _ q1358 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1356)
     have q1360 := Oom.fuse_left _ _ _ _ _ _ q32 (@Oom.L (@Finset.sum (Fin q7) ℕ _ (@Finset.univ (Fin q7) (Fintype.ofFinite (Fin q7))) (fun i => width Bool))) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1361 := Oom.fuse_cancel _ _ _ _ _ _ q1360 (Oom.L (tally fun (i : Fin q7) => width Bool)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1362 := Oom.fuse_both _ _ _ _ _ _ q1361 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1363 := Oom.fuse_neg _ _ _ _ _ _ q1362 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1359
     have q1364 := Oom.FM.Forward.lift1 (@Oom.Miss false (@Oom.dot (Int.ofNat 0) Oom.dotU (@Oom.dot (Int.negSucc 0) (Oom.L (tally fun (i : Fin q7) => width Bool)) (@Oom.dot (Int.ofNat 1) (@Oom.L (@Finset.sum (Fin q7) ℕ _ (@Finset.univ
       (Fin q7) (Fintype.ofFinite (Fin q7))) (fun i => width Bool))) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q1250) q1363
     have q1365 := Oom.fuse_cancel _ _ _ _ _ _ q44 (Oom.L (tally fun (i : Fin q7) => width Bool)) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1366 := Oom.fuse_both _ _ _ _ _ _ q1365 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1367 := Oom.fuse_pos _ _ _ _ _ _ q1366 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1364)
     have q1368 := Oom.fuse_left _ _ _ _ _ _ q32 (Oom.L (tally fun (i : Fin q7) => width Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1369 := Oom.fuse_cancel _ _ _ _ _ _ q1368 (Oom.L q1231) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1370 := Oom.fuse_both _ _ _ _ _ _ q1369 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1371 := Oom.fuse_neg _ _ _ _ _ _ q1370 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1367
     have q1372 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) (Oom.L q1231) (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L (tally fun (i : Fin q7) =>
       width Bool)) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q1247)) q1371
     have q1373 := Oom.fuse_cancel _ _ _ _ _ _ q44 (Oom.L q1231) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1374 := Oom.fuse_both _ _ _ _ _ _ q1373 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1375 := Oom.fuse_pos _ _ _ _ _ _ q1374 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1372)
     have q1376 := Oom.fuse_left _ _ _ _ _ _ q32 (Oom.L q1231) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1377 := Oom.fuse_cancel _ _ _ _ _ _ q1376 q1233 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1378 := Oom.fuse_both _ _ _ _ _ _ q1377 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1379 := Oom.fuse_neg _ _ _ _ _ _ q1378 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1375
     have q1380 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1233 (Oom.dot (Int.ofNat 1) (Oom.L q1231) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q1246) q1379
     have q1381 := Oom.fuse_pos _ _ _ _ _ _ q1244 rfl rfl rfl true _ q443 (Oom.FM.Forward.toHolds _ _ q1380)
     have q1382 := Oom.fuse_neg _ _ _ _ _ _ q1240 rfl rfl rfl false false q1381
     have q1383 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000) (Int.ofNat 1)
     have q1384 := Oom.fuse_right _ _ _ _ _ _ q1383 q65 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
     have q1385 := Oom.fuse_cancel _ _ _ _ _ _ q1384 (Oom.V c.dS) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q1386 := Oom.fuse_both _ _ _ _ _ _ q1385 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q1387 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
       (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
     have q1388 := Oom.fuse_cancel _ _ _ _ _ _ q1387 q65 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q1389 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
     have q1390 := Oom.fuse_both _ _ _ _ _ _ q1388 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1389
     have q1391 := Oom.fuse_pos _ _ _ _ _ _ q1390 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q81
     have q1392 := Oom.fuse_pos _ _ _ _ _ _ q1386 rfl rfl rfl true _ q1391 q147
     have q1393 := Oom.fuse_right _ _ _ _ _ _ q42 (Oom.V c.dS) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
     have q1394 := Oom.fuse_cancel _ _ _ _ _ _ q1393 q29 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q1395 := Oom.fuse_both _ _ _ _ _ _ q1394 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q1396 := Oom.fuse_pos _ _ _ _ _ _ q1395 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1392 q185
     have q1397 := Oom.fuse_left _ _ _ _ _ _ q456 q29 (Int.negSucc 19) (Int.negSucc 0) rfl
     have q1398 := Oom.fuse_cancel _ _ _ _ _ _ q1397 q31 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q1399 := Oom.fuse_both _ _ _ _ _ _ q1398 Oom.dotU (Int.negSucc 19) (Int.ofNat 0) (Int.negSucc 0) rfl
     have q1400 := Oom.fuse_pos _ _ _ _ _ _ q1399 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1396 q197
     have q1401 := Oom.fuse_both _ _ _ _ _ _ q299 Oom.dotU (Int.negSucc 0) (Int.negSucc 18) (Int.negSucc 19) rfl
     have q1402 := Oom.fuse_pos _ _ _ _ _ _ q1401 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1400 q212
     have q1403 := Oom.fuse_cancel _ _ _ _ _ _ q252 q1232 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q1404 := Oom.fuse_both _ _ _ _ _ _ q1403 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q1405 := Oom.fuse_neg _ _ _ _ _ _ q1404 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1402
     have q1406 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1236 q1382 q1405)
     have q1407 := Oom.fuse_cancel _ _ _ _ _ _ q44 q33 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q1408 := Oom.fuse_cancel _ _ _ _ _ _ q1407 q1232 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1409 := Oom.fuse_both _ _ _ _ _ _ q1408 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1410 := Oom.fuse_pos _ _ _ _ _ _ q1409 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1406
     let q1411 := @Oom.L (@Finset.sum (Vec t.k) ℕ _ (@Finset.univ (Vec t.k) (Fintype.ofFinite (Vec t.k))) (fun i => q1231))
     have q1412 := Oom.fuse_left _ _ _ _ _ _ q252 q1232 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1413 := Oom.fuse_cancel _ _ _ _ _ _ q1412 q1411 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1414 := Oom.fuse_both _ _ _ _ _ _ q1413 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1415 := Oom.fuse_neg _ _ _ _ _ _ q1414 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1410
     have q1416 := @Oom.sum_bound (Vec t.k) (Fintype.ofFinite (Vec t.k)) (fun i => q1231)
     have q1417 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1411 (Oom.dot (Int.ofNat 1) q1232 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q1416) q1415
     have q1418 := Oom.fuse_cancel _ _ _ _ _ _ q1407 q1411 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1419 := Oom.fuse_both _ _ _ _ _ _ q1418 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1420 := Oom.fuse_pos _ _ _ _ _ _ q1419 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1417)
     let q1421 := Oom.L (tally fun (i : Vec t.k) => q1231)
     have q1422 := Oom.fuse_left _ _ _ _ _ _ q252 q1411 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1423 := Oom.fuse_cancel _ _ _ _ _ _ q1422 q1421 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1424 := Oom.fuse_both _ _ _ _ _ _ q1423 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1425 := Oom.fuse_neg _ _ _ _ _ _ q1424 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1420
     have q1426 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1421 (Oom.dot (Int.ofNat 1) q1411 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) q1425
     have q1427 := Oom.fuse_cancel _ _ _ _ _ _ q1407 q1421 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1428 := Oom.fuse_both _ _ _ _ _ _ q1427 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1429 := Oom.fuse_pos _ _ _ _ _ _ q1428 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1426)
     let q1430 := Oom.L q312
     have q1431 := Oom.fuse_left _ _ _ _ _ _ q252 q1421 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1432 := Oom.fuse_cancel _ _ _ _ _ _ q1431 q1430 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1433 := Oom.fuse_both _ _ _ _ _ _ q1432 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1434 := Oom.fuse_neg _ _ _ _ _ _ q1433 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1429
     have q1435 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1430 (Oom.dot (Int.ofNat 1) q1421 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q312 _ (@Oom.eq_le q312 _ (@width_pi _ _ _ q18 (fun
       (q19 : Vec t.k) => q21)))) q1434
     have q1436 := Oom.fuse_cancel _ _ _ _ _ _ q1407 q1430 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1437 := Oom.fuse_both _ _ _ _ _ _ q1436 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1438 := Oom.fuse_pos _ _ _ _ _ _ q1437 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1435)
     have q1439 := Oom.fuse_left _ _ _ _ _ _ q252 q1430 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1440 := Oom.fuse_cancel _ _ _ _ _ _ q1439 q1225 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1441 := Oom.fuse_both _ _ _ _ _ _ q1440 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1442 := Oom.fuse_neg _ _ _ _ _ _ q1441 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1438
     have q1443 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1225 (Oom.dot (Int.ofNat 1) q318 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1225
       (Oom.dot (Int.ofNat 1) q1430 Oom.dotZ)))) _ (And.left q313) q1229 q1442
     have q1444 := Oom.fuse_cancel _ _ _ _ _ _ q1407 q1225 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1445 := Oom.fuse_both _ _ _ _ _ _ q1444 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1446 := Oom.fuse_pos _ _ _ _ _ _ q1445 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1443)
     let q1447 := Oom.L q308
     have q1448 := Oom.fuse_left _ _ _ _ _ _ q252 q1225 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1449 := Oom.fuse_cancel _ _ _ _ _ _ q1448 q1447 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1450 := Oom.fuse_both _ _ _ _ _ _ q1449 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q1451 := Oom.fuse_neg _ _ _ _ _ _ q1450 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1446
     have q1452 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1447 (Oom.dot (Int.ofNat 1) q1225 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q308 _ (@Oom.eq_le q308 _ (@width_prod _ _ _ _
       (@instFinitePinProd _ _ _ _ q11 q14) q22))) q1451
     have q1453 := Oom.fuse_cancel _ _ _ _ _ _ q1407 q1447 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1454 := Oom.fuse_both _ _ _ _ _ _ q1453 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1455 := Oom.fuse_pos _ _ _ _ _ _ q1454 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1452)
     let q1456 := Oom.L (q308 + q309)
     have q1457 := Oom.fuse_left _ _ _ _ _ _ q252 q1447 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1458 := Oom.fuse_cancel _ _ _ _ _ _ q1457 q1456 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1459 := Oom.fuse_both _ _ _ _ _ _ q1458 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q1460 := Oom.fuse_neg _ _ _ _ _ _ q1459 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1455
     have q1461 := Oom.fuse_right _ _ _ _ _ _ q42 q65 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1462 := Oom.fuse_right _ _ _ _ _ _ q1461 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1463 := Oom.fuse_left _ _ _ _ _ _ q1462 q29 (Int.negSucc 19) (Int.negSucc 19) rfl
     have q1464 := Oom.fuse_left _ _ _ _ _ _ q1463 q31 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q1465 := Oom.fuse_cancel _ _ _ _ _ _ q1464 q33 (Int.negSucc 0) (Int.ofNat 1) rfl
     let q1466 := Oom.L q309
     have q1467 := Oom.fuse_cancel _ _ _ _ _ _ q1465 q1466 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1468 := Oom.fuse_both _ _ _ _ _ _ q1467 Oom.dotU (Int.negSucc 0) (Int.ofNat 14) (Int.ofNat 13) rfl
     have q1469 := Oom.fuse_left _ _ _ _ _ _ q42 q65 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1470 := Oom.fuse_left _ _ _ _ _ _ q1469 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1471 := Oom.fuse_left _ _ _ _ _ _ q1470 q29 (Int.negSucc 19) (Int.negSucc 19) rfl
     have q1472 := Oom.fuse_cancel _ _ _ _ _ _ q1471 q31 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q1473 := Oom.fuse_both _ _ _ _ _ _ q1472 Oom.dotU (Int.ofNat 13) (Int.ofNat 0) (Int.ofNat 13) rfl
     have q1474 := Oom.fuse_left _ _ _ _ _ _ q60 q65 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1475 := Oom.fuse_both _ _ _ _ _ _ q1474 (Oom.V c.dS) (Int.ofNat 1) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 19999999999999999999999999999999999998) rfl
     have q1476 := Oom.fuse_cancel _ _ _ _ _ _ q1475 q29 (Int.negSucc 19) (Int.ofNat 1) rfl
     have q1477 := Oom.fuse_both _ _ _ _ _ _ q1476 Oom.dotU (Int.ofNat 13) (Int.ofNat 0) (Int.ofNat 13) (@Eq.refl ℤ (Int.ofNat 13))
     have q1478 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 19999999999999999999999999999999999999) (Int.ofNat 1)
     have q1479 := Oom.fuse_both _ _ _ _ _ _ q1478 q65 (Int.ofNat 1) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
       (Int.negSucc 19999999999999999999999999999999999998999999999999999999999999999999999999999999999999999998) rfl
     have q1480 := Oom.fuse_cancel _ _ _ _ _ _ q1479 (Oom.V c.dS) (Int.negSucc 19999999999999999999999999999999999998) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q1481 := Oom.fuse_both _ _ _ _ _ _ q1480 Oom.dotU (Int.ofNat 13) (Int.ofNat 0) (Int.ofNat 13) (@Eq.refl ℤ (Int.ofNat 13))
     have q1482 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 19999999999999999999999999999999999998999999999999999999999999999999999999999999999999999999)
       (Int.ofNat 19999999999999999999999999999999999998999999999999999999999999999999999999999999999999999998999999999999999987)
     have q1483 := Oom.fuse_cancel _ _ _ _ _ _ q1482 q65 (Int.negSucc 19999999999999999999999999999999999998999999999999999999999999999999999999999999999999999998) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q1484 := @Eq.refl ℤ (Int.negSucc 19999999999999999999999999999999999998999999999999999999999999999999999999999999999999999998999999999999999986)
     have q1485 := Oom.fuse_both _ _ _ _ _ _ q1483 Oom.dotU (Int.ofNat 13) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1484
     have q1486 := Oom.fuse_pos _ _ _ _ _ _ q1485 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q81
     have q1487 := Oom.fuse_pos _ _ _ _ _ _ q1481 rfl rfl rfl true _ q1486 q147
     have q1488 := Oom.fuse_pos _ _ _ _ _ _ q1477 rfl rfl rfl true _ q1487 q185
     have q1489 := Oom.fuse_pos _ _ _ _ _ _ q1473 rfl rfl rfl true _ q1488 q197
     let q1490 := cap c + 1
     let q1491 := Oom.L (width (((q8.ty → Fin q1490) × Signed (cap c)) × Fin q1490 × Fin q1490))
     have q1492 := Oom.fuse_right _ _ _ _ _ _ q358 (Oom.V c.dS) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1493 := Oom.fuse_right _ _ _ _ _ _ q1492 q33 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1494 := Oom.fuse_left _ _ _ _ _ _ q1493 q1491 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
     have q1495 := Oom.fuse_cancel _ _ _ _ _ _ q1494 q1466 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1496 := Oom.fuse_both _ _ _ _ _ _ q1495 Oom.dotU (Int.ofNat 0) (Int.ofNat 14) (Int.negSucc 13) rfl
     have q1497 := Oom.fuse_cancel _ _ _ _ _ _ q362 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q1498 := Oom.fuse_cancel _ _ _ _ _ _ q1497 q33 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q1499 := Oom.fuse_cancel _ _ _ _ _ _ q1498 q1491 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1500 := Oom.fuse_both _ _ _ _ _ _ q1499 Oom.dotU (Int.negSucc 13) (Int.ofNat 14) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1502 := @instFinitePinForall _ _ _ q1106 (fun (q1501 : q8.ty) => @instFinitePinFin q1490)
     have q1503 := @instFinitePinProd _ _ _ _ q1502 (@Signed.instFinitePin (cap c))
     have q1504 := @instFinitePinProd _ _ _ _ (@instFinitePinFin q1490) (@instFinitePinFin q1490)
     have q1505 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@width_prod _ _ _ _ q1503 q1504))
     let q1506 := width ((q8.ty → Fin q1490) × Signed (cap c))
     let q1507 := width (Fin q1490 × Fin q1490)
     have q1508 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q1506 + q1507))
     let q1509 := width (q8.ty → Fin q1490)
     have q1510 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q1509 + width (Signed (cap c))))
     let q1512 := width (Fin q1490)
     let q1513 := peak fun (i : q8.ty) => q1512
     let q1514 := Oom.L (q1064 * q1513)
     let q1515 := Oom.L q1513
     have q1518 := fun (q1511 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1514 (Oom.dot (Int.ofNat 1) q1515 q1069)))) (q1516 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
       (Int.negSucc 0) q1514 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q1064 q1513 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1514 _ _ _ (@Oom.Order.step _ _ q1068 q1515 _ q1069 rfl) rfl) q1511) q1516
     have q1519 := Oom.fuse_left _ _ _ _ _ _ q1493 q1068 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1520 := Oom.fuse_left _ _ _ _ _ _ q1519 q1515 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
     have q1521 := Oom.fuse_cancel _ _ _ _ _ _ q1520 q1514 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1522 := Oom.fuse_both _ _ _ _ _ _ q1521 Oom.dotU (Int.ofNat 0) (Int.ofNat 12) (Int.negSucc 11) (@Eq.refl ℤ (Int.negSucc 11))
     have q1523 := Oom.fuse_left _ _ _ _ _ _ q1497 q33 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q1524 := Oom.fuse_left _ _ _ _ _ _ q1523 q1068 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
     have q1525 := Oom.fuse_cancel _ _ _ _ _ _ q1524 q1515 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1526 := Oom.fuse_both _ _ _ _ _ _ q1525 Oom.dotU (Int.negSucc 11) (Int.ofNat 12) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1528 := peak_le (fun (q1527 : q8.ty) => Nat.le_refl q1512)
     have q1529 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@width_fin q1490))
     let q1530 := max (Nat.clog 2 (cap c)) (Nat.clog 2 1)
     have q1531 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q1530 + 1)))
     let q1533 := Oom.L (Nat.clog 2 c.p * shield 2040)
     let q1534 := Oom.L (Nat.clog 2 c.p)
     have q1537 := fun (q1532 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1533 (Oom.dot (Int.ofNat 1) (Oom.L (shield 2040)) (Oom.dot (Int.ofNat 1) q1534 Oom.dotZ))))) (q1535 : Oom.Miss false (Oom.dot
       (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1533 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1533 _ _ _ (@Oom.Order.step _ _ q1534 _ _ _ rfl) rfl) q1532) q1535
     have q1538 := Oom.fuse_left _ _ _ _ _ _ q1492 q1534 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1539 := Oom.fuse_left _ _ _ _ _ _ q1538 (Oom.L (shield 2040)) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
     have q1540 := Oom.fuse_cancel _ _ _ _ _ _ q1539 q1533 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1541 := Oom.fuse_both _ _ _ _ _ _ q1540 Oom.dotU (Int.ofNat 0) (Int.ofNat 11) (Int.negSucc 10) (@Eq.refl ℤ (Int.negSucc 10))
     have q1542 := Oom.fuse_left _ _ _ _ _ _ q402 (Oom.V c.dS) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q1543 := Oom.fuse_left _ _ _ _ _ _ q1542 q1534 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1544 := Oom.fuse_cancel _ _ _ _ _ _ q1543 (Oom.L (shield 2040)) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1545 := Oom.fuse_both _ _ _ _ _ _ q1544 Oom.dotU (Int.negSucc 10) (Int.ofNat 11) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1546 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (Oom.eq_le _ _ (Scale.p_eq c)))
     have q1547 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.C.two c.dp))
     have q1548 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.dp_eq c))
     let q1550 := Oom.L (c.M * c.S)
     have q1552 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (c.M * c.S))
     have q1554 := fun (q1549 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1550 (Oom.dot (Int.ofNat 1) (Oom.L c.S) q377)))) (q1551 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
       (Int.negSucc 0) q1550 Oom.dotZ))) => And.left q1552 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1550 _ _ _ (@Oom.Order.step _ _ _ _ _ q377 rfl) rfl) q1549) q1551
     have q1555 := Oom.fuse_left _ _ _ _ _ _ q1492 (Oom.L c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1556 := Oom.fuse_left _ _ _ _ _ _ q1555 (Oom.L c.S) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
     have q1557 := Oom.fuse_cancel _ _ _ _ _ _ q1556 q1550 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1558 := Oom.fuse_both _ _ _ _ _ _ q1557 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1559 := Oom.fuse_cancel _ _ _ _ _ _ q402 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q1560 := Oom.fuse_left _ _ _ _ _ _ q1559 (Oom.L c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1561 := Oom.fuse_cancel _ _ _ _ _ _ q1560 (Oom.L c.S) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1562 := Oom.fuse_both _ _ _ _ _ _ q1561 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1563 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.S_eq c))
     have q1564 := Oom.fuse_right _ _ _ _ _ _ q28 (Oom.V c.dS) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1565 := Oom.fuse_left _ _ _ _ _ _ q1564 (Oom.L (2 ^ c.dS) :) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1566 := Oom.fuse_cancel _ _ _ _ _ _ q1565 (Oom.L c.S) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q1567 := Oom.fuse_both _ _ _ _ _ _ q1566 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1568 := Oom.fuse_cancel _ _ _ _ _ _ q42 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q1569 := Oom.fuse_cancel _ _ _ _ _ _ q1568 (Oom.L (2 ^ c.dS) :) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1570 := Oom.fuse_both _ _ _ _ _ _ q1569 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q1571 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dS :))
     have q1572 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dS)) (Oom.dot (Int.ofNat 1) (Oom.V c.dS) Oom.dotZ)) :) q1571
     have q1573 := Oom.fuse_pos _ _ _ _ _ _ q1570 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1572
     have q1574 := Oom.fuse_neg _ _ _ _ _ _ q1567 rfl rfl rfl false false q1573
     have q1575 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.S) (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dS)) Oom.dotZ))) :) _ q1563 q1574
     have q1576 := Oom.fuse_pos _ _ _ _ _ _ q1562 rfl rfl rfl true _ q375 (Oom.FM.Forward.toHolds _ _ q1575)
     have q1577 := Oom.fuse_neg _ _ _ _ _ _ q1558 rfl rfl rfl false false q1576
     have q1578 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000001) (Int.ofNat 1000000000000000000000000000000000000000000000000000001000000000000000001)
     have q1579 := Oom.fuse_cancel _ _ _ _ _ _ q1578 q65 (Int.negSucc 1000000000000000000000000000000000000000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q1580 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000001000000000000000000)
     have q1581 := Oom.fuse_both _ _ _ _ _ _ q1579 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1580
     have q1582 := Oom.fuse_pos _ _ _ _ _ _ q1581 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q81
     have q1583 := Oom.fuse_both _ _ _ _ _ _ q42 q65 (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000000000) rfl
     have q1584 := Oom.fuse_cancel _ _ _ _ _ _ q1583 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q1585 := Oom.fuse_both _ _ _ _ _ _ q1584 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q1586 := Oom.fuse_pos _ _ _ _ _ _ q1585 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1582 q147
     have q1587 := Oom.fuse_cancel _ _ _ _ _ _ q1492 q1550 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q1588 := Oom.fuse_both _ _ _ _ _ _ q1587 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q1589 := Oom.fuse_neg _ _ _ _ _ _ q1588 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1586
     have q1590 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1554 q1577 q1589)
     have q1591 := Oom.fuse_cancel _ _ _ _ _ _ q1497 q1550 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1592 := Oom.fuse_both _ _ _ _ _ _ q1591 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1593 := Oom.fuse_pos _ _ _ _ _ _ q1592 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1590
     have q1594 := Oom.fuse_left _ _ _ _ _ _ q1492 q1550 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1595 := Oom.fuse_cancel _ _ _ _ _ _ q1594 (Oom.L c.dp) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1596 := Oom.fuse_both _ _ _ _ _ _ q1595 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1597 := Oom.fuse_neg _ _ _ _ _ _ q1596 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1593
     have q1598 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.dp) (Oom.dot (Int.ofNat 1) q1550 Oom.dotZ)))) _ q1548 q1597
     have q1599 := Oom.fuse_cancel _ _ _ _ _ _ q1497 (Oom.L c.dp) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1600 := Oom.fuse_both _ _ _ _ _ _ q1599 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1601 := Oom.fuse_pos _ _ _ _ _ _ q1600 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1598)
     let q1602 := Oom.L (Nat.clog 2 (2 ^ c.dp))
     have q1603 := Oom.fuse_left _ _ _ _ _ _ q1492 (Oom.L c.dp) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1604 := Oom.fuse_cancel _ _ _ _ _ _ q1603 q1602 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1605 := Oom.fuse_both _ _ _ _ _ _ q1604 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1606 := Oom.fuse_neg _ _ _ _ _ _ q1605 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1601
     have q1607 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1602 (Oom.dot (Int.ofNat 1) (Oom.L c.dp) Oom.dotZ)))) _ q1547 q1606
     have q1608 := Oom.fuse_cancel _ _ _ _ _ _ q1497 q1602 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1609 := Oom.fuse_both _ _ _ _ _ _ q1608 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1610 := Oom.fuse_pos _ _ _ _ _ _ q1609 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1607)
     have q1611 := Oom.fuse_left _ _ _ _ _ _ q1492 q1602 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1612 := Oom.fuse_cancel _ _ _ _ _ _ q1611 q1534 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1613 := Oom.fuse_both _ _ _ _ _ _ q1612 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1614 := Oom.fuse_neg _ _ _ _ _ _ q1613 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1610
     have q1615 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1534 (Oom.dot (Int.ofNat 1) q1602 Oom.dotZ)))) _ q1546 q1614
     have q1616 := Oom.fuse_cancel _ _ _ _ _ _ q1497 q1534 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1617 := Oom.fuse_both _ _ _ _ _ _ q1616 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1618 := Oom.fuse_pos _ _ _ _ _ _ q1617 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1615)
     have q1619 := Oom.fuse_pos _ _ _ _ _ _ q1545 rfl rfl rfl true _ q1618 (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 2040 (@shield_eq _) 11 (@Eq.refl Bool true)))
     have q1620 := Oom.fuse_neg _ _ _ _ _ _ q1541 rfl rfl rfl false false q1619
     have q1621 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000001) (Int.ofNat 1000000000000000000000000000000000000000000000000000001000000000000000012)
     have q1622 := Oom.fuse_cancel _ _ _ _ _ _ q1621 q65 (Int.negSucc 1000000000000000000000000000000000000000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q1623 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000001000000000000000011)
     have q1624 := Oom.fuse_both _ _ _ _ _ _ q1622 Oom.dotU (Int.negSucc 11) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1623
     have q1625 := Oom.fuse_pos _ _ _ _ _ _ q1624 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q81
     have q1626 := Oom.fuse_both _ _ _ _ _ _ q1584 Oom.dotU (Int.negSucc 11) (Int.ofNat 0) (Int.negSucc 11) rfl
     have q1627 := Oom.fuse_pos _ _ _ _ _ _ q1626 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1625 q147
     have q1628 := Oom.fuse_cancel _ _ _ _ _ _ q1492 q1533 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q1629 := Oom.fuse_both _ _ _ _ _ _ q1628 Oom.dotU (Int.negSucc 0) (Int.ofNat 11) (Int.negSucc 11) (@Eq.refl ℤ (Int.negSucc 11))
     have q1630 := Oom.fuse_neg _ _ _ _ _ _ q1629 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1627
     have q1631 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1537 q1620 q1630)
     have q1632 := Oom.fuse_cancel _ _ _ _ _ _ q1497 q1533 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1633 := Oom.fuse_both _ _ _ _ _ _ q1632 Oom.dotU (Int.negSucc 10) (Int.ofNat 11) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1634 := Oom.fuse_pos _ _ _ _ _ _ q1633 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1631
     let q1635 := Oom.L (Nat.clog 2 (c.p ^ shield 2040))
     have q1636 := Oom.fuse_left _ _ _ _ _ _ q1492 q1533 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1637 := Oom.fuse_cancel _ _ _ _ _ _ q1636 q1635 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1638 := Oom.fuse_both _ _ _ _ _ _ q1637 Oom.dotU (Int.ofNat 0) (Int.ofNat 11) (Int.negSucc 10) (@Eq.refl ℤ (Int.negSucc 10))
     have q1639 := Oom.fuse_neg _ _ _ _ _ _ q1638 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1634
     have q1640 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1635 (Oom.dot (Int.ofNat 1) q1533 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.C.pow _ _)) q1639
     have q1641 := Oom.fuse_cancel _ _ _ _ _ _ q1497 q1635 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1642 := Oom.fuse_both _ _ _ _ _ _ q1641 Oom.dotU (Int.negSucc 10) (Int.ofNat 11) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1643 := Oom.fuse_pos _ _ _ _ _ _ q1642 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1640)
     let q1644 := Oom.L (Nat.clog 2 (cap c))
     have q1645 := Oom.fuse_left _ _ _ _ _ _ q1492 q1635 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1646 := Oom.fuse_cancel _ _ _ _ _ _ q1645 q1644 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1647 := Oom.fuse_both _ _ _ _ _ _ q1646 Oom.dotU (Int.ofNat 0) (Int.ofNat 11) (Int.negSucc 10) (@Eq.refl ℤ (Int.negSucc 10))
     have q1648 := Oom.fuse_neg _ _ _ _ _ _ q1647 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1643
     have q1649 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1644 (Oom.dot (Int.ofNat 1) q1635 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.Push.cLog _ _ (@Oom.eq_le _ _ rfl))) q1648
     have q1650 := Oom.fuse_cancel _ _ _ _ _ _ q1497 q1644 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1651 := Oom.fuse_both _ _ _ _ _ _ q1650 Oom.dotU (Int.negSucc 10) (Int.ofNat 11) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1652 := Oom.fuse_pos _ _ _ _ _ _ q1651 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1649)
     let q1653 := Oom.L q1530
     have q1654 := Oom.fuse_left _ _ _ _ _ _ q1492 q1644 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1655 := Oom.fuse_cancel _ _ _ _ _ _ q1654 q1653 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1656 := Oom.fuse_both _ _ _ _ _ _ q1655 Oom.dotU (Int.ofNat 0) (Int.ofNat 11) (Int.negSucc 10) (@Eq.refl ℤ (Int.negSucc 10))
     have q1657 := Oom.fuse_neg _ _ _ _ _ _ q1656 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1652
     have q1658 := Oom.C.num _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true) (@Eq.refl Bool true)
     have q1659 := Oom.fuse_left _ _ _ _ _ _ q28 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1660 := Oom.fuse_cancel _ _ _ _ _ _ q1659 (Oom.L (Nat.clog 2 1)) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q1661 := Oom.fuse_both _ _ _ _ _ _ q1660 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q1662 := Oom.fuse_cancel _ _ _ _ _ _ q42 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1663 := Oom.fuse_both _ _ _ _ _ _ q1662 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
     have q1664 := Oom.fuse_pos _ _ _ _ _ _ q1663 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
     have q1665 := Oom.fuse_neg _ _ _ _ _ _ q1661 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1664
     have q1666 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 1)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q1658)) q1665
     have q1667 := Oom.fuse_cancel _ _ _ _ _ _ q1542 (Oom.L (Nat.clog 2 1)) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1668 := Oom.fuse_both _ _ _ _ _ _ q1667 Oom.dotU (Int.negSucc 10) (Int.negSucc 0) (Int.negSucc 11) (@Eq.refl ℤ (Int.negSucc 11))
     have q1669 := Oom.fuse_pos _ _ _ _ _ _ q1668 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1627 (Oom.FM.Forward.toHolds _ _ q1666)
     have q1670 := Oom.fuse_left _ _ _ _ _ _ q1492 (Oom.L (Nat.clog 2 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1671 := Oom.fuse_cancel _ _ _ _ _ _ q1670 q1653 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1672 := Oom.fuse_both _ _ _ _ _ _ q1671 Oom.dotU (Int.ofNat 0) (Int.ofNat 11) (Int.negSucc 10) (@Eq.refl ℤ (Int.negSucc 10))
     have q1673 := Oom.fuse_neg _ _ _ _ _ _ q1672 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1669
     let q1674 := Oom.dot (Int.ofNat 1) q1644 Oom.dotZ
     have q1675 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1653 q1674))) (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1653 (Oom.dot (Int.ofNat 1) (Oom.L
       (Nat.clog 2 1)) Oom.dotZ)))) _ (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q1530)) q1657 q1673
     have q1676 := Oom.fuse_cancel _ _ _ _ _ _ q1497 q1653 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1677 := Oom.fuse_both _ _ _ _ _ _ q1676 Oom.dotU (Int.negSucc 10) (Int.ofNat 11) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1678 := Oom.fuse_pos _ _ _ _ _ _ q1677 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1675)
     let q1679 := Oom.L (q1530 + 1)
     have q1680 := Oom.fuse_left _ _ _ _ _ _ q1492 q1653 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1681 := Oom.fuse_cancel _ _ _ _ _ _ q1680 q1679 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1682 := Oom.fuse_both _ _ _ _ _ _ q1681 Oom.dotU (Int.ofNat 1) (Int.ofNat 12) (Int.negSucc 10) (@Eq.refl ℤ (Int.negSucc 10))
     have q1683 := Oom.fuse_neg _ _ _ _ _ _ q1682 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1678
     have q1684 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000001) (Int.ofNat 1000000000000000000000000000000000000000000000000000001000000000000000011)
     have q1685 := Oom.fuse_cancel _ _ _ _ _ _ q1684 q65 (Int.negSucc 1000000000000000000000000000000000000000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q1686 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000001000000000000000010)
     have q1687 := Oom.fuse_both _ _ _ _ _ _ q1685 Oom.dotU (Int.negSucc 10) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1686
     have q1688 := Oom.fuse_pos _ _ _ _ _ _ q1687 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q81
     have q1689 := Oom.fuse_both _ _ _ _ _ _ q1584 Oom.dotU (Int.negSucc 10) (Int.ofNat 0) (Int.negSucc 10) rfl
     have q1690 := Oom.fuse_pos _ _ _ _ _ _ q1689 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1688 q147
     have q1691 := Oom.fuse_cancel _ _ _ _ _ _ q1542 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1692 := Oom.fuse_both _ _ _ _ _ _ q1691 Oom.dotU (Int.negSucc 10) (Int.ofNat 0) (Int.negSucc 10) (@Eq.refl ℤ (Int.negSucc 10))
     have q1693 := Oom.fuse_pos _ _ _ _ _ _ q1692 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1690 q895
     have q1694 := Oom.fuse_left _ _ _ _ _ _ q1492 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1695 := Oom.fuse_cancel _ _ _ _ _ _ q1694 q1679 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1696 := Oom.fuse_both _ _ _ _ _ _ q1695 Oom.dotU (Int.ofNat 1) (Int.ofNat 12) (Int.negSucc 10) (@Eq.refl ℤ (Int.negSucc 10))
     have q1697 := Oom.fuse_neg _ _ _ _ _ _ q1696 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1693
     have q1698 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1679 (Oom.dot (Int.ofNat 1) q1653 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1679
       (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ q1531 q1683 q1697
     have q1699 := Oom.fuse_cancel _ _ _ _ _ _ q1497 q1679 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1700 := Oom.fuse_both _ _ _ _ _ _ q1699 Oom.dotU (Int.negSucc 11) (Int.ofNat 12) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1701 := Oom.fuse_pos _ _ _ _ _ _ q1700 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1698)
     let q1702 := Oom.L (Nat.clog 2 q1490)
     have q1703 := Oom.fuse_left _ _ _ _ _ _ q1492 q1679 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1704 := Oom.fuse_cancel _ _ _ _ _ _ q1703 q1702 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1705 := Oom.fuse_both _ _ _ _ _ _ q1704 Oom.dotU (Int.ofNat 0) (Int.ofNat 12) (Int.negSucc 11) (@Eq.refl ℤ (Int.negSucc 11))
     have q1706 := Oom.fuse_neg _ _ _ _ _ _ q1705 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1701
     have q1707 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1702 (Oom.dot (Int.ofNat 1) q1679 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.C.add _ _)) q1706
     have q1708 := Oom.fuse_cancel _ _ _ _ _ _ q1497 q1702 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1709 := Oom.fuse_both _ _ _ _ _ _ q1708 Oom.dotU (Int.negSucc 11) (Int.ofNat 12) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1710 := Oom.fuse_pos _ _ _ _ _ _ q1709 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1707)
     let q1711 := Oom.L q1512
     have q1712 := Oom.fuse_left _ _ _ _ _ _ q1492 q1702 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1713 := Oom.fuse_cancel _ _ _ _ _ _ q1712 q1711 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1714 := Oom.fuse_both _ _ _ _ _ _ q1713 Oom.dotU (Int.ofNat 0) (Int.ofNat 12) (Int.negSucc 11) (@Eq.refl ℤ (Int.negSucc 11))
     have q1715 := Oom.fuse_neg _ _ _ _ _ _ q1714 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1710
     have q1716 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1711 (Oom.dot (Int.ofNat 1) q1702 Oom.dotZ)))) _ q1529 q1715
     have q1717 := Oom.fuse_cancel _ _ _ _ _ _ q1497 q1711 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1718 := Oom.fuse_both _ _ _ _ _ _ q1717 Oom.dotU (Int.negSucc 11) (Int.ofNat 12) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1719 := Oom.fuse_pos _ _ _ _ _ _ q1718 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1716)
     have q1720 := Oom.fuse_left _ _ _ _ _ _ q1492 q1711 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1721 := Oom.fuse_cancel _ _ _ _ _ _ q1720 q1515 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1722 := Oom.fuse_both _ _ _ _ _ _ q1721 Oom.dotU (Int.ofNat 0) (Int.ofNat 12) (Int.negSucc 11) (@Eq.refl ℤ (Int.negSucc 11))
     have q1723 := Oom.fuse_neg _ _ _ _ _ _ q1722 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1719
     let q1724 := Oom.dot (Int.ofNat 1) q1711 Oom.dotZ
     have q1725 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1515 q1724))) _ (Oom.Laws.L_leRow _ _ q1528) q1723
     have q1726 := Oom.fuse_pos _ _ _ _ _ _ q1526 rfl rfl rfl true _ q1084 (Oom.FM.Forward.toHolds _ _ q1725)
     have q1727 := Oom.fuse_neg _ _ _ _ _ _ q1522 rfl rfl rfl false false q1726
     have q1728 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000001) (Int.ofNat 1000000000000000000000000000000000000000000000000000001000000000000000032)
     have q1729 := Oom.fuse_cancel _ _ _ _ _ _ q1728 q65 (Int.negSucc 1000000000000000000000000000000000000000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q1730 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000001000000000000000031)
     have q1731 := Oom.fuse_both _ _ _ _ _ _ q1729 Oom.dotU (Int.negSucc 31) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1730
     have q1732 := Oom.fuse_pos _ _ _ _ _ _ q1731 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q81
     have q1733 := Oom.fuse_both _ _ _ _ _ _ q1584 Oom.dotU (Int.negSucc 31) (Int.ofNat 0) (Int.negSucc 31) rfl
     have q1734 := Oom.fuse_pos _ _ _ _ _ _ q1733 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1732 q147
     have q1735 := Oom.fuse_cancel _ _ _ _ _ _ q1542 q33 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q1736 := Oom.fuse_both _ _ _ _ _ _ q1735 Oom.dotU (Int.negSucc 12) (Int.negSucc 18) (Int.negSucc 31) (@Eq.refl ℤ (Int.negSucc 31))
     have q1737 := Oom.fuse_pos _ _ _ _ _ _ q1736 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1734 q212
     have q1738 := Oom.fuse_cancel _ _ _ _ _ _ q1493 q1514 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q1739 := Oom.fuse_both _ _ _ _ _ _ q1738 Oom.dotU (Int.negSucc 0) (Int.ofNat 12) (Int.negSucc 12) (@Eq.refl ℤ (Int.negSucc 12))
     have q1740 := Oom.fuse_neg _ _ _ _ _ _ q1739 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1737
     have q1741 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1518 q1727 q1740)
     have q1742 := Oom.fuse_cancel _ _ _ _ _ _ q1498 q1514 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1743 := Oom.fuse_both _ _ _ _ _ _ q1742 Oom.dotU (Int.negSucc 11) (Int.ofNat 12) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1744 := Oom.fuse_pos _ _ _ _ _ _ q1743 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1741
     let q1745 := @Oom.L (@Finset.sum q8.ty ℕ _ (@Finset.univ q8.ty (Fintype.ofFinite q8.ty)) (fun i => q1512))
     have q1746 := Oom.fuse_left _ _ _ _ _ _ q1493 q1514 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1747 := Oom.fuse_cancel _ _ _ _ _ _ q1746 q1745 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1748 := Oom.fuse_both _ _ _ _ _ _ q1747 Oom.dotU (Int.ofNat 0) (Int.ofNat 12) (Int.negSucc 11) (@Eq.refl ℤ (Int.negSucc 11))
     have q1749 := Oom.fuse_neg _ _ _ _ _ _ q1748 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1744
     have q1750 := @Oom.sum_bound q8.ty (Fintype.ofFinite q8.ty) (fun i => q1512)
     have q1751 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1745 (Oom.dot (Int.ofNat 1) q1514 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q1750) q1749
     have q1752 := Oom.fuse_cancel _ _ _ _ _ _ q1498 q1745 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1753 := Oom.fuse_both _ _ _ _ _ _ q1752 Oom.dotU (Int.negSucc 11) (Int.ofNat 12) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1754 := Oom.fuse_pos _ _ _ _ _ _ q1753 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1751)
     let q1755 := Oom.L (tally fun (i : q8.ty) => q1512)
     have q1756 := Oom.fuse_left _ _ _ _ _ _ q1493 q1745 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1757 := Oom.fuse_cancel _ _ _ _ _ _ q1756 q1755 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1758 := Oom.fuse_both _ _ _ _ _ _ q1757 Oom.dotU (Int.ofNat 0) (Int.ofNat 12) (Int.negSucc 11) (@Eq.refl ℤ (Int.negSucc 11))
     have q1759 := Oom.fuse_neg _ _ _ _ _ _ q1758 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1754
     have q1760 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1755 (Oom.dot (Int.ofNat 1) q1745 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) q1759
     have q1761 := Oom.fuse_cancel _ _ _ _ _ _ q1498 q1755 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1762 := Oom.fuse_both _ _ _ _ _ _ q1761 Oom.dotU (Int.negSucc 11) (Int.ofNat 12) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1763 := Oom.fuse_pos _ _ _ _ _ _ q1762 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1760)
     let q1764 := Oom.L q1509
     have q1765 := Oom.fuse_left _ _ _ _ _ _ q1493 q1755 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1766 := Oom.fuse_cancel _ _ _ _ _ _ q1765 q1764 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1767 := Oom.fuse_both _ _ _ _ _ _ q1766 Oom.dotU (Int.ofNat 0) (Int.ofNat 12) (Int.negSucc 11) (@Eq.refl ℤ (Int.negSucc 11))
     have q1768 := Oom.fuse_neg _ _ _ _ _ _ q1767 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1763
     have q1769 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1764 (Oom.dot (Int.ofNat 1) q1755 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q1509 _ (@Oom.eq_le q1509 _ (@width_pi _ _ _ q1106 (fun
       (q1501 : q8.ty) => @instFinitePinFin q1490)))) q1768
     have q1770 := Oom.fuse_cancel _ _ _ _ _ _ q1498 q1764 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1771 := Oom.fuse_both _ _ _ _ _ _ q1770 Oom.dotU (Int.negSucc 11) (Int.ofNat 12) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1772 := Oom.fuse_pos _ _ _ _ _ _ q1771 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1769)
     let q1773 := Oom.L (q1509 + width (Signed (cap c)))
     have q1774 := Oom.fuse_left _ _ _ _ _ _ q1493 q1764 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1775 := Oom.fuse_cancel _ _ _ _ _ _ q1774 q1773 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1776 := Oom.fuse_both _ _ _ _ _ _ q1775 Oom.dotU (Int.ofNat 1) (Int.ofNat 13) (Int.negSucc 11) (@Eq.refl ℤ (Int.negSucc 11))
     have q1777 := Oom.fuse_neg _ _ _ _ _ _ q1776 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1772
     have q1778 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 18)
     have q1779 := Oom.fuse_cancel _ _ _ _ _ _ q1778 q33 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q1780 := Oom.fuse_both _ _ _ _ _ _ q1779 Oom.dotU (Int.ofNat 1) (Int.negSucc 18) (Int.negSucc 0) rfl
     have q1781 := Oom.fuse_pos _ _ _ _ _ _ q1780 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q212
     let q1782 := max (Nat.clog 2 (2 * cap c)) (Nat.clog 2 1)
     have q1783 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q1782 + 1)))
     have q1784 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (Nat.clog 2 2 + Nat.clog 2 (cap c)))
     have q1785 := Oom.C.num _ _ (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true) (@Eq.refl Bool true)
     have q1786 := Oom.fuse_cancel _ _ _ _ _ _ q214 (Oom.L (Nat.clog 2 2)) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q1787 := Oom.fuse_both _ _ _ _ _ _ q1786 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q1788 := Oom.fuse_neg _ _ _ _ _ _ q1787 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q219
     have q1789 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 2)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q1785)) q1788
     have q1790 := Oom.fuse_cancel _ _ _ _ _ _ q1542 (Oom.L (Nat.clog 2 2)) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1791 := Oom.fuse_both _ _ _ _ _ _ q1790 Oom.dotU (Int.negSucc 10) (Int.ofNat 0) (Int.negSucc 10) (@Eq.refl ℤ (Int.negSucc 10))
     have q1792 := Oom.fuse_pos _ _ _ _ _ _ q1791 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1690 (Oom.FM.Forward.toHolds _ _ q1789)
     let q1793 := Oom.L (Nat.clog 2 2 + Nat.clog 2 (cap c))
     have q1794 := Oom.fuse_left _ _ _ _ _ _ q1492 (Oom.L (Nat.clog 2 2)) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1795 := Oom.fuse_cancel _ _ _ _ _ _ q1794 q1793 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1796 := Oom.fuse_both _ _ _ _ _ _ q1795 Oom.dotU (Int.ofNat 1) (Int.ofNat 12) (Int.negSucc 10) (@Eq.refl ℤ (Int.negSucc 10))
     have q1797 := Oom.fuse_neg _ _ _ _ _ _ q1796 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1792
     have q1798 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1793 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 2)) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
       (Int.negSucc 0) q1793 q1674))) _ (And.left q1784) q1797 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ q1674 _ _ q1654 q1793 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 10)))
       (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1652)
     have q1799 := Oom.fuse_cancel _ _ _ _ _ _ q1497 q1793 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1800 := Oom.fuse_both _ _ _ _ _ _ q1799 Oom.dotU (Int.negSucc 11) (Int.ofNat 12) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1801 := Oom.fuse_pos _ _ _ _ _ _ q1800 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1798)
     let q1802 := Oom.L (Nat.clog 2 (2 * cap c))
     have q1803 := Oom.fuse_left _ _ _ _ _ _ q1492 q1793 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1804 := Oom.fuse_cancel _ _ _ _ _ _ q1803 q1802 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1805 := Oom.fuse_both _ _ _ _ _ _ q1804 Oom.dotU (Int.ofNat 0) (Int.ofNat 12) (Int.negSucc 11) (@Eq.refl ℤ (Int.negSucc 11))
     have q1806 := Oom.fuse_neg _ _ _ _ _ _ q1805 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1801
     have q1807 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1802 (Oom.dot (Int.ofNat 1) q1793 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.C.mul _ _)) q1806
     have q1808 := Oom.fuse_cancel _ _ _ _ _ _ q1497 q1802 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1809 := Oom.fuse_both _ _ _ _ _ _ q1808 Oom.dotU (Int.negSucc 11) (Int.ofNat 12) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1810 := Oom.fuse_pos _ _ _ _ _ _ q1809 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1807)
     let q1811 := Oom.L q1782
     have q1812 := Oom.fuse_left _ _ _ _ _ _ q1492 q1802 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1813 := Oom.fuse_cancel _ _ _ _ _ _ q1812 q1811 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1814 := Oom.fuse_both _ _ _ _ _ _ q1813 Oom.dotU (Int.ofNat 0) (Int.ofNat 12) (Int.negSucc 11) (@Eq.refl ℤ (Int.negSucc 11))
     have q1815 := Oom.fuse_neg _ _ _ _ _ _ q1814 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1810
     have q1816 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000001) (Int.ofNat 1000000000000000000000000000000000000000000000000000001000000000000000013)
     have q1817 := Oom.fuse_cancel _ _ _ _ _ _ q1816 q65 (Int.negSucc 1000000000000000000000000000000000000000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q1818 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000001000000000000000012)
     have q1819 := Oom.fuse_both _ _ _ _ _ _ q1817 Oom.dotU (Int.negSucc 12) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1818
     have q1820 := Oom.fuse_pos _ _ _ _ _ _ q1819 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q81
     have q1821 := Oom.fuse_both _ _ _ _ _ _ q1584 Oom.dotU (Int.negSucc 12) (Int.ofNat 0) (Int.negSucc 12) rfl
     have q1822 := Oom.fuse_pos _ _ _ _ _ _ q1821 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1820 q147
     have q1823 := Oom.fuse_both _ _ _ _ _ _ q1667 Oom.dotU (Int.negSucc 11) (Int.negSucc 0) (Int.negSucc 12) rfl
     have q1824 := Oom.fuse_pos _ _ _ _ _ _ q1823 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1822 (Oom.FM.Forward.toHolds _ _ q1666)
     have q1825 := Oom.fuse_cancel _ _ _ _ _ _ q1670 q1811 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q1826 := Oom.fuse_both _ _ _ _ _ _ q1825 Oom.dotU (Int.ofNat 0) (Int.ofNat 12) (Int.negSucc 11) (@Eq.refl ℤ (Int.negSucc 11))
     have q1827 := Oom.fuse_neg _ _ _ _ _ _ q1826 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1824
     have q1828 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1811 (Oom.dot (Int.ofNat 1) q1802 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1811
       (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) Oom.dotZ)))) _ (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q1782)) q1815 q1827
     have q1829 := Oom.fuse_cancel _ _ _ _ _ _ q1497 q1811 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1830 := Oom.fuse_both _ _ _ _ _ _ q1829 Oom.dotU (Int.negSucc 11) (Int.ofNat 12) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1831 := Oom.fuse_pos _ _ _ _ _ _ q1830 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1828)
     let q1832 := Oom.L (q1782 + 1)
     have q1833 := Oom.fuse_left _ _ _ _ _ _ q1492 q1811 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1834 := Oom.fuse_cancel _ _ _ _ _ _ q1833 q1832 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1835 := Oom.fuse_both _ _ _ _ _ _ q1834 Oom.dotU (Int.ofNat 1) (Int.ofNat 13) (Int.negSucc 11) (@Eq.refl ℤ (Int.negSucc 11))
     have q1836 := Oom.fuse_neg _ _ _ _ _ _ q1835 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1831
     have q1837 := Oom.fuse_cancel _ _ _ _ _ _ q1694 q1832 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q1838 := Oom.fuse_both _ _ _ _ _ _ q1837 Oom.dotU (Int.ofNat 1) (Int.ofNat 13) (Int.negSucc 11) (@Eq.refl ℤ (Int.negSucc 11))
     have q1839 := Oom.fuse_both _ _ _ _ _ _ q1691 Oom.dotU (Int.negSucc 11) (Int.ofNat 0) (Int.negSucc 11) rfl
     have q1840 := Oom.fuse_pos _ _ _ _ _ _ q1839 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1627 q895
     have q1841 := Oom.fuse_neg _ _ _ _ _ _ q1838 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1840
     have q1842 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1832 (Oom.dot (Int.ofNat 1) q1811 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1832
       (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ q1783 q1836 q1841
     have q1843 := Oom.fuse_cancel _ _ _ _ _ _ q1497 q1832 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1844 := Oom.fuse_both _ _ _ _ _ _ q1843 Oom.dotU (Int.negSucc 12) (Int.ofNat 13) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1845 := Oom.fuse_pos _ _ _ _ _ _ q1844 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1842)
     let q1846 := Oom.L (Nat.clog 2 (2 * cap c + 1))
     have q1847 := Oom.fuse_left _ _ _ _ _ _ q1492 q1832 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1848 := Oom.fuse_cancel _ _ _ _ _ _ q1847 q1846 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1849 := Oom.fuse_both _ _ _ _ _ _ q1848 Oom.dotU (Int.ofNat 0) (Int.ofNat 13) (Int.negSucc 12) (@Eq.refl ℤ (Int.negSucc 12))
     have q1850 := Oom.fuse_neg _ _ _ _ _ _ q1849 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1845
     have q1851 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1846 (Oom.dot (Int.ofNat 1) q1832 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.C.add _ _)) q1850
     have q1852 := Oom.fuse_cancel _ _ _ _ _ _ q1497 q1846 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1853 := Oom.fuse_both _ _ _ _ _ _ q1852 Oom.dotU (Int.negSucc 12) (Int.ofNat 13) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1854 := Oom.fuse_pos _ _ _ _ _ _ q1853 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1851)
     let q1855 := Oom.L (width (Signed (cap c)))
     have q1856 := Oom.fuse_left _ _ _ _ _ _ q1492 q1846 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1857 := Oom.fuse_cancel _ _ _ _ _ _ q1856 q1855 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1858 := Oom.fuse_both _ _ _ _ _ _ q1857 Oom.dotU (Int.ofNat 0) (Int.ofNat 13) (Int.negSucc 12) (@Eq.refl ℤ (Int.negSucc 12))
     have q1859 := Oom.fuse_neg _ _ _ _ _ _ q1858 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1854
     have q1860 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1855 (Oom.dot (Int.ofNat 1) q1846 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@Signed.width_eq _))) q1859
     have q1861 := Oom.fuse_cancel _ _ _ _ _ _ q1523 q1855 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1862 := Oom.fuse_both _ _ _ _ _ _ q1861 Oom.dotU (Int.negSucc 11) (Int.ofNat 13) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
     have q1863 := Oom.fuse_pos _ _ _ _ _ _ q1862 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1781 (Oom.FM.Forward.toHolds _ _ q1860)
     have q1864 := Oom.fuse_left _ _ _ _ _ _ q1493 q1855 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1865 := Oom.fuse_cancel _ _ _ _ _ _ q1864 q1773 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1866 := Oom.fuse_both _ _ _ _ _ _ q1865 Oom.dotU (Int.ofNat 1) (Int.ofNat 13) (Int.negSucc 11) (@Eq.refl ℤ (Int.negSucc 11))
     have q1867 := Oom.fuse_neg _ _ _ _ _ _ q1866 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1863
     have q1868 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1773 (Oom.dot (Int.ofNat 1) q1764 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1773
       (Oom.dot (Int.ofNat 1) q1855 Oom.dotZ)))) _ (And.left q1510) q1777 q1867
     have q1869 := Oom.fuse_cancel _ _ _ _ _ _ q1498 q1773 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1870 := Oom.fuse_both _ _ _ _ _ _ q1869 Oom.dotU (Int.negSucc 12) (Int.ofNat 13) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1871 := Oom.fuse_pos _ _ _ _ _ _ q1870 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1868)
     let q1872 := Oom.L q1506
     have q1873 := Oom.fuse_left _ _ _ _ _ _ q1493 q1773 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1874 := Oom.fuse_cancel _ _ _ _ _ _ q1873 q1872 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1875 := Oom.fuse_both _ _ _ _ _ _ q1874 Oom.dotU (Int.ofNat 0) (Int.ofNat 13) (Int.negSucc 12) (@Eq.refl ℤ (Int.negSucc 12))
     have q1876 := Oom.fuse_neg _ _ _ _ _ _ q1875 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1871
     have q1877 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1872 (Oom.dot (Int.ofNat 1) q1773 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q1506 _ (@Oom.eq_le q1506 _ (@width_prod _ _ _ _ q1502
       (@Signed.instFinitePin (cap c))))) q1876
     have q1878 := Oom.fuse_cancel _ _ _ _ _ _ q1498 q1872 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1879 := Oom.fuse_both _ _ _ _ _ _ q1878 Oom.dotU (Int.negSucc 12) (Int.ofNat 13) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1880 := Oom.fuse_pos _ _ _ _ _ _ q1879 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1877)
     let q1881 := Oom.L (q1506 + q1507)
     have q1882 := Oom.fuse_left _ _ _ _ _ _ q1493 q1872 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1883 := Oom.fuse_cancel _ _ _ _ _ _ q1882 q1881 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1884 := Oom.fuse_both _ _ _ _ _ _ q1883 Oom.dotU (Int.ofNat 1) (Int.ofNat 14) (Int.negSucc 12) (@Eq.refl ℤ (Int.negSucc 12))
     have q1885 := Oom.fuse_neg _ _ _ _ _ _ q1884 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1880
     have q1886 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 19)
     have q1887 := Oom.fuse_cancel _ _ _ _ _ _ q1886 q33 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q1888 := Oom.fuse_both _ _ _ _ _ _ q1887 Oom.dotU (Int.ofNat 0) (Int.negSucc 18) (Int.negSucc 0) rfl
     have q1889 := Oom.fuse_pos _ _ _ _ _ _ q1888 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q212
     let q1890 := Oom.L (q1512 + q1512)
     let q1891 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1890 q1724)
     have q1892 := Oom.fuse_cancel _ _ _ _ _ _ q1720 q1890 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q1893 := Oom.fuse_both _ _ _ _ _ _ q1892 Oom.dotU (Int.ofNat 1) (Int.ofNat 13) (Int.negSucc 11) (@Eq.refl ℤ (Int.negSucc 11))
     have q1894 := Oom.fuse_neg _ _ _ _ _ _ q1893 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1719
     have q1895 := Oom.FM.Forward.lift2 (Oom.Miss false q1891) (Oom.Miss false q1891) _ (And.left (@Oom.Laws.L_add_up q1512 q1512 _ rfl)) q1894 q1894
     have q1896 := Oom.fuse_cancel _ _ _ _ _ _ q1497 q1890 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1897 := Oom.fuse_both _ _ _ _ _ _ q1896 Oom.dotU (Int.negSucc 12) (Int.ofNat 13) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1898 := Oom.fuse_pos _ _ _ _ _ _ q1897 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1895)
     let q1899 := Oom.L q1507
     have q1900 := Oom.fuse_left _ _ _ _ _ _ q1492 q1890 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1901 := Oom.fuse_cancel _ _ _ _ _ _ q1900 q1899 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1902 := Oom.fuse_both _ _ _ _ _ _ q1901 Oom.dotU (Int.ofNat 0) (Int.ofNat 13) (Int.negSucc 12) (@Eq.refl ℤ (Int.negSucc 12))
     have q1903 := Oom.fuse_neg _ _ _ _ _ _ q1902 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1898
     have q1904 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1899 (Oom.dot (Int.ofNat 1) q1890 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q1507 _ (@Oom.eq_le q1507 _ (@width_prod _ _ _ _
       (@instFinitePinFin q1490) (@instFinitePinFin q1490)))) q1903
     have q1905 := Oom.fuse_cancel _ _ _ _ _ _ q1523 q1899 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1906 := Oom.fuse_both _ _ _ _ _ _ q1905 Oom.dotU (Int.negSucc 12) (Int.ofNat 13) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1907 := Oom.fuse_pos _ _ _ _ _ _ q1906 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1889 (Oom.FM.Forward.toHolds _ _ q1904)
     have q1908 := Oom.fuse_left _ _ _ _ _ _ q1493 q1899 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1909 := Oom.fuse_cancel _ _ _ _ _ _ q1908 q1881 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1910 := Oom.fuse_both _ _ _ _ _ _ q1909 Oom.dotU (Int.ofNat 1) (Int.ofNat 14) (Int.negSucc 12) (@Eq.refl ℤ (Int.negSucc 12))
     have q1911 := Oom.fuse_neg _ _ _ _ _ _ q1910 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1907
     have q1912 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1881 (Oom.dot (Int.ofNat 1) q1872 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1881
       (Oom.dot (Int.ofNat 1) q1899 Oom.dotZ)))) _ (And.left q1508) q1885 q1911
     have q1913 := Oom.fuse_cancel _ _ _ _ _ _ q1498 q1881 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1914 := Oom.fuse_both _ _ _ _ _ _ q1913 Oom.dotU (Int.negSucc 13) (Int.ofNat 14) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1915 := Oom.fuse_pos _ _ _ _ _ _ q1914 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1912)
     have q1916 := Oom.fuse_left _ _ _ _ _ _ q1493 q1881 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1917 := Oom.fuse_cancel _ _ _ _ _ _ q1916 q1491 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1918 := Oom.fuse_both _ _ _ _ _ _ q1917 Oom.dotU (Int.ofNat 0) (Int.ofNat 14) (Int.negSucc 13) (@Eq.refl ℤ (Int.negSucc 13))
     have q1919 := Oom.fuse_neg _ _ _ _ _ _ q1918 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1915
     have q1920 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1491 (Oom.dot (Int.ofNat 1) q1881 Oom.dotZ)))) _ q1505 q1919
     have q1921 := Oom.fuse_pos _ _ _ _ _ _ q1500 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1920)
     have q1922 := Oom.fuse_neg _ _ _ _ _ _ q1496 rfl rfl rfl false false q1921
     have q1923 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1466 (Oom.dot (Int.ofNat 1) q1491 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q309 _ (@Oom.eq_le q309 _
       (@Stamp.Key.bus_width _ _ _))) q1922
     have q1924 := Oom.fuse_pos _ _ _ _ _ _ q1468 rfl rfl rfl true _ q1489 (Oom.FM.Forward.toHolds _ _ q1923)
     have q1925 := Oom.fuse_left _ _ _ _ _ _ q252 q1466 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1926 := Oom.fuse_cancel _ _ _ _ _ _ q1925 q1456 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1927 := Oom.fuse_both _ _ _ _ _ _ q1926 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q1928 := Oom.fuse_neg _ _ _ _ _ _ q1927 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1924
     have q1929 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1456 (Oom.dot (Int.ofNat 1) q1447 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1456
       (Oom.dot (Int.ofNat 1) q1466 Oom.dotZ)))) _ (And.left q310) q1460 q1928
     have q1930 := Oom.fuse_cancel _ _ _ _ _ _ q1407 q1456 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1931 := Oom.fuse_both _ _ _ _ _ _ q1930 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1932 := Oom.fuse_pos _ _ _ _ _ _ q1931 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1929)
     let q1933 := Oom.L q257
     have q1934 := Oom.fuse_left _ _ _ _ _ _ q252 q1456 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1935 := Oom.fuse_cancel _ _ _ _ _ _ q1934 q1933 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1936 := Oom.fuse_both _ _ _ _ _ _ q1935 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
     have q1937 := Oom.fuse_neg _ _ _ _ _ _ q1936 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1932
     have q1938 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1933 (Oom.dot (Int.ofNat 1) q1456 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q257 _ (@Oom.eq_le q257 _
       (@width_prod _ _ _ _ q23 q24))) q1937
     have q1939 := Oom.fuse_cancel _ _ _ _ _ _ q1407 q1933 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1940 := Oom.fuse_both _ _ _ _ _ _ q1939 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1941 := Oom.fuse_pos _ _ _ _ _ _ q1940 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1938)
     have q1942 := Oom.fuse_left _ _ _ _ _ _ q252 q1933 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1943 := Oom.fuse_cancel _ _ _ _ _ _ q1942 q303 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1944 := Oom.fuse_both _ _ _ _ _ _ q1943 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
     have q1945 := Oom.fuse_neg _ _ _ _ _ _ q1944 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1941
     have q1946 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q303 q532))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q303 (Oom.dot
       (Int.ofNat 1) q1933 Oom.dotZ)))) _ (And.left q258) q307 q1945
     have q1947 := Oom.fuse_cancel _ _ _ _ _ _ q1407 q303 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1948 := Oom.fuse_both _ _ _ _ _ _ q1947 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1949 := Oom.fuse_pos _ _ _ _ _ _ q1948 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1946)
     have q1950 := Oom.fuse_left _ _ _ _ _ _ q252 q303 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1951 := Oom.fuse_cancel _ _ _ _ _ _ q1950 q251 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1952 := Oom.fuse_both _ _ _ _ _ _ q1951 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
     have q1953 := Oom.fuse_neg _ _ _ _ _ _ q1952 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1949
     have q1954 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q251 (Oom.dot (Int.ofNat 1) q303 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q229 _ (@Oom.eq_le q229 _ (@width_prod _ _ _ _
       (Circuit.instFinitePinTy q6) (@instFinitePinProd _ _ _ _ q23 q24)))) q1953
     have q1955 := Oom.fuse_cancel _ _ _ _ _ _ q1407 q251 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1956 := Oom.fuse_both _ _ _ _ _ _ q1955 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1957 := Oom.fuse_pos _ _ _ _ _ _ q1956 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1954)
     have q1958 := Oom.fuse_neg _ _ _ _ _ _ q255 rfl rfl rfl false false q1957
     have q1959 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q232 (Oom.dot (Int.ofNat 1) q251 Oom.dotZ)))) _ q250 q1958
     have q1960 := Oom.fuse_pos _ _ _ _ _ _ q243 rfl rfl rfl true _ q248 (Oom.FM.Forward.toHolds _ _ q1959)
     have q1961 := Oom.fuse_neg _ _ _ _ _ _ q239 rfl rfl rfl false false q1960
     have q1962 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
       (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021)
     have q1963 := Oom.fuse_cancel _ _ _ _ _ _ q1962 q65 (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q1964 := @Eq.refl ℤ (Int.negSucc 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020)
     have q1965 := Oom.fuse_both _ _ _ _ _ _ q1963 Oom.dotU (Int.negSucc 20) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1964
     have q1966 := Oom.fuse_pos _ _ _ _ _ _ q1965 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q81
     have q1967 := Oom.fuse_both _ _ _ _ _ _ q269 Oom.dotU (Int.negSucc 20) (Int.ofNat 0) (Int.negSucc 20) rfl
     have q1968 := Oom.fuse_pos _ _ _ _ _ _ q1967 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1966 q147
     have q1969 := Oom.fuse_both _ _ _ _ _ _ q265 Oom.dotU (Int.negSucc 20) (Int.ofNat 0) (Int.negSucc 20) rfl
     have q1970 := Oom.fuse_pos _ _ _ _ _ _ q1969 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1968 q185
     have q1971 := Oom.fuse_both _ _ _ _ _ _ q261 Oom.dotU (Int.negSucc 41) (Int.ofNat 0) (Int.negSucc 20) rfl
     have q1972 := Oom.fuse_pos _ _ _ _ _ _ q1971 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1970 q197
     have q1973 := Oom.fuse_both _ _ _ _ _ _ q58 Oom.dotU (Int.negSucc 3) (Int.negSucc 18) (Int.negSucc 41) rfl
     have q1974 := Oom.fuse_pos _ _ _ _ _ _ q1973 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1972 q212
     have q1975 := Oom.fuse_cancel _ _ _ _ _ _ q34 q231 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q1976 := Oom.fuse_both _ _ _ _ _ _ q1975 Oom.dotU (Int.negSucc 0) (Int.ofNat 3) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
     have q1977 := Oom.fuse_neg _ _ _ _ _ _ q1976 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1974
     have q1978 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q235 q1961 q1977)
     have q1979 := Oom.fuse_cancel _ _ _ _ _ _ q45 q231 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1980 := Oom.fuse_both _ _ _ _ _ _ q1979 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1981 := Oom.fuse_pos _ _ _ _ _ _ q1980 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1978
     have q1982 := @Finite.of_fintype q5.ty q5.fin
     let q1983 := @Oom.L (@Finset.sum q5.ty ℕ _ (@Finset.univ q5.ty (Fintype.ofFinite q5.ty)) (fun i => q229))
     have q1984 := Oom.fuse_left _ _ _ _ _ _ q34 q231 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1985 := Oom.fuse_cancel _ _ _ _ _ _ q1984 q1983 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1986 := Oom.fuse_both _ _ _ _ _ _ q1985 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
     have q1987 := Oom.fuse_neg _ _ _ _ _ _ q1986 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1981
     have q1988 := @Oom.sum_bound q5.ty (Fintype.ofFinite q5.ty) (fun i => q229)
     have q1989 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1983 (Oom.dot (Int.ofNat 1) q231 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q1988) q1987
     have q1990 := Oom.fuse_cancel _ _ _ _ _ _ q45 q1983 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1991 := Oom.fuse_both _ _ _ _ _ _ q1990 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1992 := Oom.fuse_pos _ _ _ _ _ _ q1991 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1989)
     let q1993 := Oom.L (tally fun (i : q5.ty) => q229)
     have q1994 := Oom.fuse_left _ _ _ _ _ _ q34 q1983 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1995 := Oom.fuse_cancel _ _ _ _ _ _ q1994 q1993 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1996 := Oom.fuse_both _ _ _ _ _ _ q1995 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
     have q1997 := Oom.fuse_neg _ _ _ _ _ _ q1996 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1992
     have q1998 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1993 (Oom.dot (Int.ofNat 1) q1983 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) q1997
     have q1999 := Oom.fuse_cancel _ _ _ _ _ _ q45 q1993 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q2000 := Oom.fuse_both _ _ _ _ _ _ q1999 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q2001 := Oom.fuse_pos _ _ _ _ _ _ q2000 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1998)
     let q2002 := Oom.L q48
     have q2003 := Oom.fuse_left _ _ _ _ _ _ q34 q1993 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q2004 := Oom.fuse_cancel _ _ _ _ _ _ q2003 q2002 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q2005 := Oom.fuse_both _ _ _ _ _ _ q2004 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
     have q2006 := Oom.fuse_neg _ _ _ _ _ _ q2005 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2001
     have q2007 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2002 (Oom.dot (Int.ofNat 1) q1993 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q48 _ (@Oom.eq_le q48 _ (@width_pi _ _ _
       (@Finite.of_fintype q5.ty q5.fin) (fun (q10 : q5.ty) => q25)))) q2006
     have q2008 := Oom.fuse_cancel _ _ _ _ _ _ q45 q2002 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q2009 := Oom.fuse_both _ _ _ _ _ _ q2008 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q2010 := Oom.fuse_pos _ _ _ _ _ _ q2009 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2007)
     have q2011 := Oom.fuse_left _ _ _ _ _ _ q34 q2002 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q2012 := Oom.fuse_cancel _ _ _ _ _ _ q2011 q223 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q2013 := Oom.fuse_both _ _ _ _ _ _ q2012 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
     have q2014 := Oom.fuse_neg _ _ _ _ _ _ q2013 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2010
     have q2015 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q223 (Oom.dot (Int.ofNat 1) (Oom.L (width Bool)) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
       (Int.negSucc 0) q223 (Oom.dot (Int.ofNat 1) q2002 Oom.dotZ)))) _ (And.left q49) q227 q2014
     have q2016 := Oom.fuse_cancel _ _ _ _ _ _ q45 q223 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q2017 := Oom.fuse_both _ _ _ _ _ _ q2016 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q2018 := Oom.fuse_pos _ _ _ _ _ _ q2017 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2015)
     let q2019 := Oom.L q35
     have q2020 := Oom.fuse_left _ _ _ _ _ _ q34 q223 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q2021 := Oom.fuse_cancel _ _ _ _ _ _ q2020 q2019 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q2022 := Oom.fuse_both _ _ _ _ _ _ q2021 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
     have q2023 := Oom.fuse_neg _ _ _ _ _ _ q2022 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2018
     have q2024 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2019 (Oom.dot (Int.ofNat 1) q223 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q35 _ (@Oom.eq_le q35 _
       (@width_prod Bool _ _ _ instFinitePinBool q26))) q2023
     have q2025 := Oom.fuse_cancel _ _ _ _ _ _ q45 q2019 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q2026 := Oom.fuse_both _ _ _ _ _ _ q2025 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q2027 := Oom.fuse_pos _ _ _ _ _ _ q2026 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2024)
     have q2028 := Oom.fuse_left _ _ _ _ _ _ q34 q2019 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q2029 := Oom.fuse_cancel _ _ _ _ _ _ q2028 q37 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q2030 := Oom.fuse_both _ _ _ _ _ _ q2029 Oom.dotU (Int.ofNat 1) (Int.ofNat 5) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
     have q2031 := Oom.fuse_neg _ _ _ _ _ _ q2030 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2027
     have q2032 := Oom.fuse_left _ _ _ _ _ _ q55 q65 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q2033 := Oom.fuse_left _ _ _ _ _ _ q2032 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q2034 := Oom.fuse_left _ _ _ _ _ _ q2033 q29 (Int.negSucc 19) (Int.negSucc 19) rfl
     have q2035 := Oom.fuse_left _ _ _ _ _ _ q2034 q31 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q2036 := Oom.fuse_cancel _ _ _ _ _ _ q2035 q33 (Int.negSucc 1) (Int.ofNat 1) rfl
     have q2037 := Oom.fuse_both _ _ _ _ _ _ q2036 Oom.dotU (Int.ofNat 7) (Int.negSucc 18) (Int.negSucc 30) rfl
     have q2038 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 19999999999999999999999999999999999998999999999999999999999999999999999999999999999999999999)
       (Int.ofNat 19999999999999999999999999999999999998999999999999999999999999999999999999999999999999999999000000000000000031)
     have q2039 := Oom.fuse_cancel _ _ _ _ _ _ q2038 q65 (Int.negSucc 19999999999999999999999999999999999998999999999999999999999999999999999999999999999999999998) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q2040 := @Eq.refl ℤ (Int.negSucc 19999999999999999999999999999999999998999999999999999999999999999999999999999999999999999999000000000000000030)
     have q2041 := Oom.fuse_both _ _ _ _ _ _ q2039 Oom.dotU (Int.negSucc 30) (Int.negSucc 999999999999999999) (Int.negSucc 0) q2040
     have q2042 := Oom.fuse_pos _ _ _ _ _ _ q2041 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q81
     have q2043 := Oom.fuse_both _ _ _ _ _ _ q1480 Oom.dotU (Int.negSucc 30) (Int.ofNat 0) (Int.negSucc 30) rfl
     have q2044 := Oom.fuse_pos _ _ _ _ _ _ q2043 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2042 q147
     have q2045 := Oom.fuse_both _ _ _ _ _ _ q1476 Oom.dotU (Int.negSucc 30) (Int.ofNat 0) (Int.negSucc 30) rfl
     have q2046 := Oom.fuse_pos _ _ _ _ _ _ q2045 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2044 q185
     have q2047 := Oom.fuse_both _ _ _ _ _ _ q1472 Oom.dotU (Int.negSucc 30) (Int.ofNat 0) (Int.negSucc 30) rfl
     have q2048 := Oom.fuse_pos _ _ _ _ _ _ q2047 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2046 q197
     have q2049 := Oom.fuse_pos _ _ _ _ _ _ q2037 rfl rfl rfl true _ q2048 q212
     have q2050 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@width_fin (cap c)))
     have q2051 := Oom.fuse_cancel _ _ _ _ _ _ q1654 (Oom.L q36) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q2052 := Oom.fuse_both _ _ _ _ _ _ q2051 Oom.dotU (Int.ofNat 0) (Int.ofNat 11) (Int.negSucc 10) (@Eq.refl ℤ (Int.negSucc 10))
     have q2053 := Oom.fuse_neg _ _ _ _ _ _ q2052 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1652
     have q2054 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q36) q1674))) _ q2050 q2053
     have q2055 := Oom.fuse_left _ _ _ _ _ _ q1464 q33 (Int.negSucc 1) (Int.negSucc 1) rfl
     have q2056 := Oom.fuse_cancel _ _ _ _ _ _ q2055 (Oom.L q36) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q2057 := Oom.fuse_both _ _ _ _ _ _ q2056 Oom.dotU (Int.negSucc 3) (Int.ofNat 11) (Int.ofNat 7) (@Eq.refl ℤ (Int.ofNat 7))
     have q2058 := Oom.fuse_pos _ _ _ _ _ _ q2057 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2049 (Oom.FM.Forward.toHolds _ _ q2054)
     have q2059 := Oom.fuse_left _ _ _ _ _ _ q34 (Oom.L q36) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q2060 := Oom.fuse_cancel _ _ _ _ _ _ q2059 q37 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q2061 := Oom.fuse_both _ _ _ _ _ _ q2060 Oom.dotU (Int.ofNat 1) (Int.ofNat 5) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
     have q2062 := Oom.fuse_neg _ _ _ _ _ _ q2061 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2058
     have q2063 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q37 (Oom.dot (Int.ofNat 1) q2019 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q37
       (Oom.dot (Int.ofNat 1) (Oom.L q36) Oom.dotZ)))) _ (And.left (@Oom.Laws.L_add_up q35 q36 _ rfl)) q2031 q2062
     have q2064 := Oom.fuse_pos _ _ _ _ _ _ q47 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2063)
     have q2065 := Oom.fuse_neg _ _ _ _ _ _ q41 rfl rfl rfl false false q2064
     have q2066 := Oom.fuse_cancel _ _ _ _ _ _ q42 q29 (Int.ofNat 20) (Int.negSucc 19) rfl
     have q2067 := Oom.fuse_cancel _ _ _ _ _ _ q2066 q31 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q2068 := Oom.fuse_both _ _ _ _ _ _ q2067 q33 (Int.ofNat 2) (Int.negSucc 99) (Int.negSucc 97) rfl
     have q2069 := Oom.fuse_cancel _ _ _ _ _ _ q2068 q39 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q2070 := Oom.fuse_both _ _ _ _ _ _ q2069 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) rfl
     have q2071 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 98) (Int.ofNat 1857)
     have q2072 := Oom.fuse_cancel _ _ _ _ _ _ q2071 q33 (Int.negSucc 97) (Int.ofNat 1) rfl
     have q2073 := Oom.fuse_both _ _ _ _ _ _ q2072 Oom.dotU (Int.ofNat 5) (Int.negSucc 18) (Int.negSucc 0) rfl
     have q2074 := Oom.fuse_pos _ _ _ _ _ _ q2073 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q212
     let q2076 := Oom.L q4
     have q2079 := Oom.fuse_right _ _ _ _ _ _ q28 q29 (Int.negSucc 19) (Int.ofNat 20) rfl
     have q2080 := Oom.fuse_right _ _ _ _ _ _ q2079 q31 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q2081 := Oom.fuse_right _ _ _ _ _ _ q2080 q33 (Int.negSucc 99) (Int.ofNat 100) rfl
     have q2082 := Oom.fuse_left _ _ _ _ _ _ q2081 q2076 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q2083 := Oom.fuse_cancel _ _ _ _ _ _ q2082 q39 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q2084 := Oom.fuse_both _ _ _ _ _ _ q2083 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     let q2085 := Oom.L q3
     have q2086 := Oom.fuse_left _ _ _ _ _ _ q2079 q1264 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q2087 := Oom.fuse_right _ _ _ _ _ _ q2086 q31 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q2088 := Oom.fuse_right _ _ _ _ _ _ q2087 q33 (Int.negSucc 99) (Int.ofNat 100) (@Eq.refl ℤ (Int.ofNat 100))
     have q2089 := Oom.fuse_left _ _ _ _ _ _ q2088 q2085 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q2090 := Oom.fuse_cancel _ _ _ _ _ _ q2089 q2076 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q2091 := Oom.fuse_both _ _ _ _ _ _ q2090 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q2092 := Oom.fuse_left _ _ _ _ _ _ q42 q29 (Int.ofNat 20) (Int.ofNat 20) rfl
     have q2093 := Oom.fuse_left _ _ _ _ _ _ q2092 q1264 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q2094 := Oom.fuse_cancel _ _ _ _ _ _ q2093 q31 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q2095 := Oom.fuse_cancel _ _ _ _ _ _ q2094 q33 (Int.ofNat 100) (Int.negSucc 99) (@Eq.refl ℤ (Int.ofNat 0))
     have q2096 := Oom.fuse_cancel _ _ _ _ _ _ q2095 q2085 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q2097 := Oom.fuse_both _ _ _ _ _ _ q2096 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q2098 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.p ^ 20 :)) _ (@Eq.refl ℕ 20) (@Eq.refl Bool true)
     have q2099 := Oom.fuse_right _ _ _ _ _ _ q1270 q29 (Int.negSucc 19) (Int.ofNat 1) rfl
     have q2100 := Oom.fuse_left _ _ _ _ _ _ q2099 (Oom.L c.p) (Int.negSucc 19) (Int.negSucc 0) rfl
     have q2101 := Oom.fuse_cancel _ _ _ _ _ _ q2100 q1264 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q2102 := Oom.fuse_both _ _ _ _ _ _ q2101 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q2105 := fun (q2103 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.p) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dp)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _
       (Scale.p_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q2103)
     have q2106 := Oom.fuse_right _ _ _ _ _ _ q28 q29 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q2107 := Oom.fuse_left _ _ _ _ _ _ q2106 (Oom.L (2 ^ c.dp) :) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q2108 := Oom.fuse_cancel _ _ _ _ _ _ q2107 (Oom.L c.p) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q2109 := Oom.fuse_both _ _ _ _ _ _ q2108 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q2110 := Oom.fuse_cancel _ _ _ _ _ _ q42 q29 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q2111 := Oom.fuse_cancel _ _ _ _ _ _ q2110 (Oom.L (2 ^ c.dp) :) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q2112 := Oom.fuse_both _ _ _ _ _ _ q2111 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q2113 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dp :))
     have q2114 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dp)) (Oom.dot (Int.negSucc 0) q29 Oom.dotZ)) :) q2113
     have q2115 := Oom.fuse_pos _ _ _ _ _ _ q2112 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2114
     have q2116 := Oom.fuse_neg _ _ _ _ _ _ q2109 rfl rfl rfl false false q2115
     have q2117 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q2105 q2116)
     have q2118 := Oom.fuse_cancel _ _ _ _ _ _ q2110 (Oom.L c.p) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q2119 := Oom.fuse_both _ _ _ _ _ _ q2118 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q2120 := Oom.fuse_pos _ _ _ _ _ _ q2119 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2117
     have q2121 := Oom.fuse_neg _ _ _ _ _ _ q2102 rfl rfl rfl false false q2120
     have q2122 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1264 (Oom.dot (Int.negSucc 19) (Oom.L c.p) Oom.dotZ)))) _ q2098 q2121
     have q2123 := Oom.fuse_cancel _ _ _ _ _ _ q2066 q1264 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q2124 := Oom.fuse_both _ _ _ _ _ _ q2123 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q2125 := Oom.fuse_pos _ _ _ _ _ _ q2124 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2122)
     have q2126 := Oom.fuse_cancel _ _ _ _ _ _ q28 q31 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q2127 := Oom.fuse_right _ _ _ _ _ _ q2126 q33 (Int.negSucc 99) (Int.ofNat 100) rfl
     have q2128 := Oom.fuse_left _ _ _ _ _ _ q2127 (Oom.L q2) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q2129 := Oom.fuse_cancel _ _ _ _ _ _ q2128 q2085 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q2130 := Oom.fuse_both _ _ _ _ _ _ q2129 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q2131 := Oom.fuse_cancel _ _ _ _ _ _ q42 q33 (Int.ofNat 100) (Int.negSucc 99) rfl
     have q2132 := Oom.fuse_cancel _ _ _ _ _ _ q2131 (Oom.L q2) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q2133 := Oom.fuse_both _ _ _ _ _ _ q2132 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q2134 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ q2) _ (shield_eq 100) (@Eq.refl Bool true)
     have q2135 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q2) (Oom.dot (Int.negSucc 99) q33 Oom.dotZ))) q2134
     have q2136 := Oom.fuse_pos _ _ _ _ _ _ q2133 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2135
     have q2137 := Oom.fuse_neg _ _ _ _ _ _ q2130 rfl rfl rfl false false q2136
     have q2138 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 100) (Int.ofNat 1901)
     have q2139 := Oom.fuse_cancel _ _ _ _ _ _ q2138 q33 (Int.negSucc 99) (Int.ofNat 1) rfl
     have q2140 := Oom.fuse_both _ _ _ _ _ _ q2139 Oom.dotU (Int.negSucc 0) (Int.negSucc 18) (Int.negSucc 0) rfl
     have q2141 := Oom.fuse_pos _ _ _ _ _ _ q2140 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q212
     have q2142 := Oom.fuse_right _ _ _ _ _ _ q42 q33 (Int.negSucc 99) (Int.negSucc 99) rfl
     have q2143 := Oom.fuse_cancel _ _ _ _ _ _ q2142 (Oom.L q2) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q2144 := Oom.fuse_both _ _ _ _ _ _ q2143 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
     have q2145 := Oom.fuse_pos _ _ _ _ _ _ q2144 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2141 q2135
     let q2146 := Oom.dot (Int.negSucc 0) q31 Oom.dotZ
     let q2147 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q2085 (Oom.dot (Int.negSucc 99) q33 q2146))
     have q2148 := Oom.FM.Forward.constImp (Oom.Miss false q2147) _ q2145
     have q2149 := Oom.fuse_cancel _ _ _ _ _ _ q42 q31 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q2150 := Oom.fuse_both _ _ _ _ _ _ q2149 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
     have q2151 := Oom.fuse_pos _ _ _ _ _ _ q2150 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q197
     have q2152 := Oom.FM.Forward.constImp (Oom.Miss false q2147) _ q2151
     have q2153 := Oom.FM.Forward.lift3 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q2085 (Oom.dot (Int.negSucc 0) (Oom.L q2) q2146)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0)
       (Oom.L q2) Oom.dotZ))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q2146)) _ (Oom.Laws.L_mulRow_lo _ _ _ (@Eq.refl ℕ q3)) q2137 q2148 q2152
     have q2154 := Oom.fuse_pos _ _ _ _ _ _ q2097 rfl rfl rfl true _ q2125 (Oom.FM.Forward.toHolds _ _ q2153)
     have q2155 := Oom.fuse_neg _ _ _ _ _ _ q2091 rfl rfl rfl false false q2154
     have q2156 := Oom.fuse_right _ _ _ _ _ _ q42 q31 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q2157 := Oom.fuse_right _ _ _ _ _ _ q2156 q33 (Int.negSucc 99) (Int.negSucc 99) rfl
     have q2158 := Oom.fuse_cancel _ _ _ _ _ _ q2157 q2085 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q2159 := Oom.fuse_both _ _ _ _ _ _ q2158 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q2160 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 100) (Int.ofNat 1)
     have q2161 := Oom.fuse_left _ _ _ _ _ _ q2160 q31 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q2162 := Oom.fuse_cancel _ _ _ _ _ _ q2161 q33 (Int.negSucc 99) (Int.ofNat 1) rfl
     have q2163 := Oom.fuse_both _ _ _ _ _ _ q2162 Oom.dotU (Int.negSucc 0) (Int.negSucc 18) (Int.negSucc 1900) rfl
     have q2164 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1901)
     have q2165 := Oom.fuse_cancel _ _ _ _ _ _ q2164 q31 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q2166 := Oom.fuse_both _ _ _ _ _ _ q2165 Oom.dotU (Int.negSucc 1900) (Int.ofNat 0) (Int.negSucc 0) rfl
     have q2167 := Oom.fuse_pos _ _ _ _ _ _ q2166 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q197
     have q2168 := Oom.fuse_pos _ _ _ _ _ _ q2163 rfl rfl rfl false _ q2167 q212
     have q2169 := Oom.fuse_pos _ _ _ _ _ _ q2159 rfl rfl rfl false _ q2168 (Oom.FM.Forward.toHolds _ _ q2153)
     let q2170 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q2076 (Oom.dot (Int.negSucc 99) q33 (Oom.dot (Int.negSucc 0) q31 (Oom.dot (Int.negSucc 19) q29 Oom.dotZ))))
     have q2171 := Oom.FM.Forward.constImp (Oom.Miss false q2170) _ q2169
     have q2172 := Oom.fuse_right _ _ _ _ _ _ q42 q29 (Int.negSucc 19) (Int.negSucc 19) rfl
     have q2173 := Oom.fuse_cancel _ _ _ _ _ _ q2172 q1264 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q2174 := Oom.fuse_both _ _ _ _ _ _ q2173 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
     have q2175 := Oom.fuse_pos _ _ _ _ _ _ q1295 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q81
     have q2176 := Oom.fuse_pos _ _ _ _ _ _ q1297 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2175 q147
     have q2177 := Oom.fuse_pos _ _ _ _ _ _ q1299 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2176 q185
     have q2178 := Oom.fuse_pos _ _ _ _ _ _ q2174 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2177 (Oom.FM.Forward.toHolds _ _ q2122)
     have q2179 := Oom.FM.Forward.constImp (Oom.Miss false q2170) _ q2178
     have q2180 := Oom.FM.Forward.lift3 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q2076 (Oom.dot (Int.negSucc 0) q2085 q1304)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
       (Int.negSucc 0) q2085 Oom.dotZ))) (Oom.Miss false q1305) _ (Oom.Laws.L_mulRow_lo _ _ _ (@Eq.refl ℕ q4)) q2155 q2171 q2179
     have q2181 := Oom.fuse_cancel _ _ _ _ _ _ q2067 q33 (Int.ofNat 100) (Int.negSucc 99) rfl
     have q2182 := Oom.fuse_cancel _ _ _ _ _ _ q2181 q2076 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q2183 := Oom.fuse_both _ _ _ _ _ _ q2182 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q2184 := Oom.fuse_pos _ _ _ _ _ _ q2183 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2180)
     have q2185 := Oom.fuse_neg _ _ _ _ _ _ q2084 rfl rfl rfl true true q2184
     have q2189 := fun (q1 : Nat.lt q4 q9) => have q2078 := (fun (q2075 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q39 (Oom.dot (Int.negSucc 0) q2076 Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q1)
       (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q2076 q39 _ _ rfl) q2075) :); have q2186 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q2078 q2185) :);
       have q2187 := (Oom.fuse_pos _ _ _ _ _ _ q2070 rfl rfl rfl false _ q2074 q2186 :); (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q39 (Oom.dot (Int.ofNat 1) q37 Oom.dotZ)))) _
                                                                                            (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q27)) q2065 q2187 :)
     exact Nat.le_of_not_gt q2189)
  obtain ⟨cell, w, hc, law⟩ :=
    Stock.create t.next (n + 1) (by omega) (gate P s) (short_of_width _ _ short)
  exact ⟨⟨n, room, b, hb, cell, hc, save, w, law⟩, rfl⟩

variable (t : Turn f)

/-- Box private metadata. -/
abbrev BoxFile := t.Box → Word c

/-- Cell private metadata. -/
abbrev CellFile := t.Cell → Word c

/-- Private guesses for layer. -/
abbrev Secret := t.BoxFile × t.CellFile

namespace Memory

variable {t : Turn f} {P : t.Protocol} {s : Stock f} (m : Memory P s)

/-- Lane allocation for both files. -/
def o : Offset c t.Y := m.cell.o

/-- Tape for box file. -/
def saved := m.box.tape m.o

lemma first : m.saved.Before (floorAt c (m.n + 1)) := by
  rw [floorAt, add_mul, one_mul, ← floorAt, ← m.box_at]
  exact m.box.before m.o

lemma second : m.cell.tape.After (floorAt c (m.n + 1)) := by
  rw [← m.cell_at]
  exact m.cell.p.after m.cell.o

/-- On scratch. -/
def tape : Tape c t.Secret :=
  m.saved.join m.cell.tape m.first m.second

lemma before : m.tape.Before (floorAt c (m.n + 3)) := by
  apply Tape.before_join
  · unfold floorAt; gcongr; omega
  · intro i
    apply (m.cell.p.before m.cell.o i).trans_le
    rw [m.cell_at]
    simp only [floorAt, add_mul]
    omega

lemma after : m.tape.After (floorAt c m.n) := by
  rintro (i | i)
  · rw [← m.box_at]; exact m.box.after m.o i
  · exact le_trans (by unfold floorAt; gcongr; omega) (m.second i)

/-- Read ticket field. -/
def ticket := field m.save ⟨fun _ => 0, default, 0, 0⟩

/-- Read digit field. -/
def digit := field m.write ⟨0, by (set_option backward.isDefEq.respectTransparency false in
                                   have q5 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                   have q6 := Oom.fuse_left _ _ _ _ _ _ q5 (Oom.L (cap c)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                   have q7 := Oom.fuse_cancel _ _ _ _ _ _ q6 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                   have q8 := Oom.fuse_both _ _ _ _ _ _ q7 Oom.dotU (Int.ofNat 0) (Int.negSucc 2039999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                     (Int.ofNat 2040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) rfl
                                   let q10 := Oom.L (c.p ^ shield 2040)
                                   have q11 := Oom.eq_le _ (cap c) (@Eq.refl ℕ (c.p ^ shield 2040))
                                   have q13 := fun (q9 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (cap c)) (Oom.dot (Int.negSucc 0) q10 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ q11 (@Oom.Order.restore _ _ _ _
                                     (@Oom.Order.step _ _ q10 _ _ _ rfl) q9)
                                   have q14 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.p ^ shield 2040)) _ (shield_eq 2040) (@Eq.refl Bool true)
                                   have q15 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2040)
                                   have q16 := Oom.fuse_left _ _ _ _ _ _ q15 (Oom.L c.p) (Int.negSucc 2039) (Int.negSucc 0) rfl
                                   have q17 := Oom.fuse_cancel _ _ _ _ _ _ q16 q10 (Int.ofNat 1) (Int.ofNat 1) rfl
                                   have q18 := Oom.fuse_both _ _ _ _ _ _ q17 Oom.dotU (Int.ofNat 0) (Int.negSucc 2039999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                     (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) rfl
                                   let q20 := Oom.L (2 ^ c.dp)
                                   have q22 := fun (q19 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.p) (Oom.dot (Int.negSucc 0) q20 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _
                                     (Scale.p_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q20 _ _ _ rfl) q19)
                                   let q24 := Oom.V (shield 1000000000000000000 * c.S)
                                   have q26 := fun (q23 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dp) (Oom.dot (Int.negSucc 0) q24 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dp_lower c)
                                     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q24 _ _ _ rfl) q23)
                                   have q27 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                                   have q28 := Oom.fuse_left _ _ _ _ _ _ q27 (Oom.V c.S) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                   have q29 := Oom.fuse_cancel _ _ _ _ _ _ q28 q24 (Int.ofNat 1) (Int.ofNat 1) rfl
                                   have q30 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                   have q31 := Oom.fuse_both _ _ _ _ _ _ q29 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                     (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q30
                                   let q33 := Oom.V (shield 1000000000000000000 * c.dS)
                                   have q35 := fun (q32 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.S) (Oom.dot (Int.negSucc 0) q33 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.S_lower c)
                                     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q33 _ _ _ rfl) q32)
                                   let q37 := Oom.V (shield 1000000000000000000 * c.R)
                                   have q39 := fun (q36 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) q37 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dS_lower c)
                                     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q37 _ _ _ rfl) q36)
                                   let q41 := Oom.V (shield 1000000000000000000 * c.R0)
                                   have q43 := fun (q40 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) q41 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R_lower c)
                                     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q41 _ _ _ rfl) q40)
                                   have q44 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                   have q45 := Oom.fuse_cancel _ _ _ _ _ _ q44 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                   have q46 := Oom.fuse_both _ _ _ _ _ _ q45 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                   let q48 := Oom.V (shield 1000000000000000000 * c.M)
                                   have q50 := fun (q47 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) q48 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R0_lower c)
                                     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q48 _ _ _ rfl) q47)
                                   have q51 := Oom.fuse_cancel _ _ _ _ _ _ q44 (Oom.V c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
                                   have q52 := Oom.fuse_both _ _ _ _ _ _ q51 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                   have q55 := fun (q53 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.M) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _
                                     (Scale.M_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q53)
                                   have q56 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                                   have q57 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q56)
                                   have q58 := Oom.fuse_cancel _ _ _ _ _ _ q44 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                   have q59 := Oom.fuse_both _ _ _ _ _ _ q58 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                   have q60 := Oom.fuse_pos _ _ _ _ _ _ q59 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q57
                                   have q61 := Oom.fuse_left _ _ _ _ _ _ q5 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                   have q62 := Oom.fuse_cancel _ _ _ _ _ _ q61 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                                   have q63 := Oom.fuse_both _ _ _ _ _ _ q62 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
                                   have q64 := Oom.fuse_neg _ _ _ _ _ _ q63 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q60
                                   have q65 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q55 q64)
                                   have q66 := Oom.fuse_pos _ _ _ _ _ _ q52 rfl rfl rfl true _ Oom.miss_zero q65
                                   have q67 := Oom.fuse_left _ _ _ _ _ _ q27 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                   have q68 := Oom.fuse_cancel _ _ _ _ _ _ q67 q48 (Int.ofNat 1) (Int.ofNat 1) rfl
                                   have q69 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000)
                                   have q70 := Oom.fuse_both _ _ _ _ _ _ q68 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) q69
                                   have q71 := Oom.fuse_neg _ _ _ _ _ _ q70 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q66
                                   have q72 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q48 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.M) Oom.dotZ)))) _
                                     (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q71
                                   have q73 := Oom.fuse_cancel _ _ _ _ _ _ q44 q48 (Int.negSucc 0) (Int.ofNat 1) rfl
                                   have q74 := Oom.fuse_both _ _ _ _ _ _ q73 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                   have q75 := Oom.fuse_pos _ _ _ _ _ _ q74 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q72)
                                   have q76 := Oom.fuse_left _ _ _ _ _ _ q5 q48 (Int.negSucc 0) (Int.negSucc 0) rfl
                                   have q77 := Oom.fuse_cancel _ _ _ _ _ _ q76 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                   have q78 := Oom.fuse_both _ _ _ _ _ _ q77 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q69
                                   have q79 := Oom.fuse_neg _ _ _ _ _ _ q78 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q75
                                   have q80 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q50 q79)
                                   have q81 := Oom.fuse_pos _ _ _ _ _ _ q46 rfl rfl rfl true _ Oom.miss_zero q80
                                   have q82 := Oom.fuse_left _ _ _ _ _ _ q27 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                   have q83 := Oom.fuse_cancel _ _ _ _ _ _ q82 q41 (Int.ofNat 1) (Int.ofNat 1) rfl
                                   have q84 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                   have q85 := Oom.fuse_both _ _ _ _ _ _ q83 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q84
                                   have q86 := Oom.fuse_neg _ _ _ _ _ _ q85 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q81
                                   have q87 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q41 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R0) Oom.dotZ)))) _
                                     (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q86
                                   have q88 := Oom.fuse_cancel _ _ _ _ _ _ q44 q41 (Int.negSucc 0) (Int.ofNat 1) rfl
                                   have q89 := Oom.fuse_both _ _ _ _ _ _ q88 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                   have q90 := Oom.fuse_pos _ _ _ _ _ _ q89 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q87)
                                   have q91 := Oom.fuse_left _ _ _ _ _ _ q5 q41 (Int.negSucc 0) (Int.negSucc 0) rfl
                                   have q92 := Oom.fuse_cancel _ _ _ _ _ _ q91 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) rfl
                                   have q93 := Oom.fuse_both _ _ _ _ _ _ q92 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q84
                                   have q94 := Oom.fuse_neg _ _ _ _ _ _ q93 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q90
                                   have q95 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q43 q94)
                                   have q96 := Oom.fuse_cancel _ _ _ _ _ _ q44 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
                                   have q97 := Oom.fuse_both _ _ _ _ _ _ q96 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                   have q98 := Oom.fuse_pos _ _ _ _ _ _ q97 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q95
                                   have q99 := Oom.fuse_left _ _ _ _ _ _ q27 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                   have q100 := Oom.fuse_cancel _ _ _ _ _ _ q99 q37 (Int.ofNat 1) (Int.ofNat 1) rfl
                                   have q101 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                   have q102 := Oom.fuse_both _ _ _ _ _ _ q100 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                     (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q101
                                   have q103 := Oom.fuse_neg _ _ _ _ _ _ q102 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q98
                                   have q104 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q37 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R) Oom.dotZ)))) _
                                     (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q103
                                   have q105 := Oom.fuse_cancel _ _ _ _ _ _ q44 q37 (Int.negSucc 0) (Int.ofNat 1) rfl
                                   have q106 := Oom.fuse_both _ _ _ _ _ _ q105 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                   have q107 := Oom.fuse_pos _ _ _ _ _ _ q106 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q104)
                                   have q108 := Oom.fuse_left _ _ _ _ _ _ q5 q37 (Int.negSucc 0) (Int.negSucc 0) rfl
                                   have q109 := Oom.fuse_cancel _ _ _ _ _ _ q108 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) rfl
                                   have q110 := Oom.fuse_both _ _ _ _ _ _ q109 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                     (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q101
                                   have q111 := Oom.fuse_neg _ _ _ _ _ _ q110 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q107
                                   have q112 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q39 q111)
                                   have q113 := Oom.fuse_cancel _ _ _ _ _ _ q44 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                                   have q114 := Oom.fuse_both _ _ _ _ _ _ q113 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                   have q115 := Oom.fuse_pos _ _ _ _ _ _ q114 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q112
                                   have q116 := Oom.fuse_left _ _ _ _ _ _ q27 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                   have q117 := Oom.fuse_cancel _ _ _ _ _ _ q116 q33 (Int.ofNat 1) (Int.ofNat 1) rfl
                                   have q118 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                   have q119 := Oom.fuse_both _ _ _ _ _ _ q117 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                     (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q118
                                   have q120 := Oom.fuse_neg _ _ _ _ _ _ q119 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q115
                                   have q121 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q33 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dS) Oom.dotZ)))) _
                                     (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q120
                                   have q122 := Oom.fuse_cancel _ _ _ _ _ _ q44 q33 (Int.negSucc 0) (Int.ofNat 1) rfl
                                   have q123 := Oom.fuse_both _ _ _ _ _ _ q122 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                   have q124 := Oom.fuse_pos _ _ _ _ _ _ q123 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q121)
                                   have q125 := Oom.fuse_left _ _ _ _ _ _ q5 q33 (Int.negSucc 0) (Int.negSucc 0) rfl
                                   have q126 := Oom.fuse_cancel _ _ _ _ _ _ q125 (Oom.V c.S) (Int.ofNat 1) (Int.ofNat 1) rfl
                                   have q127 := Oom.fuse_both _ _ _ _ _ _ q126 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                     (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q118
                                   have q128 := Oom.fuse_neg _ _ _ _ _ _ q127 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q124
                                   have q129 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q35 q128)
                                   have q130 := Oom.fuse_cancel _ _ _ _ _ _ q44 (Oom.V c.S) (Int.negSucc 0) (Int.ofNat 1) rfl
                                   have q131 := Oom.fuse_both _ _ _ _ _ _ q130 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                   have q132 := Oom.fuse_pos _ _ _ _ _ _ q131 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q129
                                   have q133 := Oom.fuse_neg _ _ _ _ _ _ q31 rfl rfl rfl false false q132
                                   have q134 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q24 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.S) Oom.dotZ)))) _
                                     (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q133
                                   have q135 := Oom.fuse_cancel _ _ _ _ _ _ q44 q24 (Int.negSucc 0) (Int.ofNat 1) rfl
                                   have q136 := Oom.fuse_both _ _ _ _ _ _ q135 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                   have q137 := Oom.fuse_pos _ _ _ _ _ _ q136 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q134)
                                   have q138 := Oom.fuse_left _ _ _ _ _ _ q5 q24 (Int.negSucc 0) (Int.negSucc 0) rfl
                                   have q139 := Oom.fuse_cancel _ _ _ _ _ _ q138 (Oom.V c.dp) (Int.ofNat 1) (Int.ofNat 1) rfl
                                   have q140 := Oom.fuse_both _ _ _ _ _ _ q139 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                     (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q30
                                   have q141 := Oom.fuse_neg _ _ _ _ _ _ q140 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q137
                                   have q142 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q26 q141)
                                   have q143 := Oom.fuse_cancel _ _ _ _ _ _ q44 (Oom.V c.dp) (Int.negSucc 0) (Int.ofNat 1) rfl
                                   have q144 := Oom.fuse_both _ _ _ _ _ _ q143 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                   have q145 := Oom.fuse_pos _ _ _ _ _ _ q144 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q142
                                   have q146 := Oom.fuse_left _ _ _ _ _ _ q5 (Oom.V c.dp) (Int.negSucc 0) (Int.negSucc 0) rfl
                                   have q147 := Oom.fuse_cancel _ _ _ _ _ _ q146 q20 (Int.ofNat 1) (Int.ofNat 1) rfl
                                   have q148 := Oom.fuse_both _ _ _ _ _ _ q147 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                     (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) rfl
                                   have q149 := Oom.fuse_neg _ _ _ _ _ _ q148 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q145
                                   have q150 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q20 (Oom.dot (Int.negSucc 0) (Oom.V c.dp) Oom.dotZ)))) _ (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ
                                     (2 ^ c.dp))) q149
                                   have q151 := Oom.fuse_cancel _ _ _ _ _ _ q44 q20 (Int.negSucc 0) (Int.ofNat 1) rfl
                                   have q152 := Oom.fuse_both _ _ _ _ _ _ q151 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                   have q153 := Oom.fuse_pos _ _ _ _ _ _ q152 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q150)
                                   have q154 := Oom.fuse_left _ _ _ _ _ _ q5 q20 (Int.negSucc 0) (Int.negSucc 0) rfl
                                   have q155 := Oom.fuse_cancel _ _ _ _ _ _ q154 (Oom.L c.p) (Int.ofNat 1) (Int.ofNat 1) rfl
                                   have q156 := Oom.fuse_both _ _ _ _ _ _ q155 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                     (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q30
                                   have q157 := Oom.fuse_neg _ _ _ _ _ _ q156 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q153
                                   have q158 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q22 q157)
                                   have q159 := Oom.fuse_cancel _ _ _ _ _ _ q44 (Oom.L c.p) (Int.negSucc 0) (Int.ofNat 1) rfl
                                   have q160 := Oom.fuse_both _ _ _ _ _ _ q159 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                   have q161 := Oom.fuse_pos _ _ _ _ _ _ q160 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q158
                                   have q162 := Oom.fuse_neg _ _ _ _ _ _ q18 rfl rfl rfl false false q161
                                   have q163 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q10 (Oom.dot (Int.negSucc 2039) (Oom.L c.p) Oom.dotZ)))) _ q14 q162
                                   have q164 := Oom.fuse_cancel _ _ _ _ _ _ q44 q10 (Int.negSucc 0) (Int.ofNat 1) rfl
                                   have q165 := Oom.fuse_both _ _ _ _ _ _ q164 Oom.dotU (Int.ofNat 2040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                     (Int.negSucc 2039999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                   have q166 := Oom.fuse_pos _ _ _ _ _ _ q165 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q163)
                                   have q167 := Oom.fuse_left _ _ _ _ _ _ q5 q10 (Int.negSucc 0) (Int.negSucc 0) rfl
                                   have q168 := Oom.fuse_cancel _ _ _ _ _ _ q167 (Oom.L (cap c)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                   have q169 := @Eq.refl ℤ (Int.ofNat 2040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                   have q170 := Oom.fuse_both _ _ _ _ _ _ q168 Oom.dotU (Int.ofNat 0) (Int.negSucc 2039999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                     (Int.ofNat 2040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q169
                                   have q171 := Oom.fuse_neg _ _ _ _ _ _ q170 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q166
                                   have q172 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q13 q171)
                                   have q173 := Oom.fuse_cancel _ _ _ _ _ _ q44 (Oom.L (cap c)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                   have q174 := Oom.fuse_both _ _ _ _ _ _ q173 Oom.dotU (Int.ofNat 2040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                     (Int.negSucc 2039999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                   have q175 := Oom.fuse_pos _ _ _ _ _ _ q174 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q172
                                   have q176 := Oom.fuse_neg _ _ _ _ _ _ q8 rfl rfl rfl false false q175
                                   have q178 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                   have q179 := Oom.fuse_cancel _ _ _ _ _ _ q178 (Oom.L 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                   have q180 := @Eq.refl ℤ (Int.negSucc 2040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                   have q181 := Oom.fuse_both _ _ _ _ _ _ q179 Oom.dotU (Int.negSucc 0) (Int.negSucc 2039999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                     (Int.negSucc 0) q180
                                   have q183 := fun (q1 : Nat.le (cap c) 0) => have q4 := (fun (q2 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 0) (Oom.dot (Int.negSucc 0) (Oom.L (cap c)) Oom.dotZ)))) =>
                                     Oom.Laws.L_leRow _ _ q1 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q2) :); have q177 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q4 q176) :);
                                     have q182 := (Oom.fuse_pos _ _ _ _ _ _ q181 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q177 :); (Oom.Laws.L_zeroRow _ rfl q182 :)
                                   exact Nat.lt_of_not_ge q183)⟩

/-- Ticket vector from file. -/
def tickets (b : t.BoxFile) := m.ticket ∘ b

/-- Digit vector from file. -/
def digits (b : t.CellFile) := m.digit ∘ b

end Memory

namespace Point

variable {t : Turn f} {P : t.Protocol} {s : Stock f} (x : Point P s) (m : Memory P s)

/-- Intended pre-transaction box data. -/
def pack (b : t.Box) : t.Pack :=
  (t.map x.net b.1, fun k => s.short (x.b (b.1.1, (t.mix x.i).get (b.2, k))))

/-- Intended cache given tickets. -/
def cache (z : t.Tickets) (b : t.Box) : t.Cache := (x.pack b, z b)

/-- Intended cell data before adding digit. -/
def tray (z : t.Tickets) := t.tray x.net (x.mode z) (x.cache z)

/-- Canonical box writing. -/
def boxes (z : t.Tickets) : t.BoxFile := m.save ∘ x.cache z

/-- Canonical cell writing. -/
def cells (z : t.Tickets) (j : t.Digits) : t.CellFile :=
  fun w => m.write (x.tray z w, j w)

lemma tickets (z) : m.tickets (x.boxes m z) = z := funext fun b =>
  field_write _ _ (x.pack b) (z b)

lemma digits_read (z j) : m.digits (x.cells m z j) = j := funext fun w =>
  field_write _ _ (x.tray z w) (j w)

/-- Decodes to intended gate. -/
lemma gate_next (z j w) :
    m.cell.gate (x.cells m z j w) = ((x.swap z).raw.digit j).gate w :=
  m.law (x.tray z w, j w)

end OAI.NumberTheory.HeckeWeil.Flats.Press.Turn.Point
