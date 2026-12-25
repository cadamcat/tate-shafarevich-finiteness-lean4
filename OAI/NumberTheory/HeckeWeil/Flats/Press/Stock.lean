-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Stage

/-! Active stock: decode a row from public graph/exponent/etc + private metadata words. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

open Finset

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

open scoped Circuit Classical

variable {c : Scale}

namespace Format

variable (f : Format c)

/-- Gate code. -/
abbrev Code := Bits f.codeBits

/-- Position type. -/
abbrev Pos := f.B × f.X

/-- Private metadata by position. -/
abbrev File := f.Pos → Word c

end Format

/-- Static memory and codec. -/
structure Stock (f : Format c) where
  p : Placement c f.B
  o : Offset c f.X
  short : Word c → f.Code
  decode : f.Code → Gate f.D f.J

/-- Exponent range during iteration (bounds are deliberately loose). -/
def radius (c : Scale) := c.E * c.H ^ 20

variable (f : Format c)

/-- Public data (not including explicit width tables). -/
structure Header where
  graph : f.Graph
  lines : f.Lines
  exponent : Signed (radius c)

instance _root_.OAI.NumberTheory.HeckeWeil.Flats.Press.Header.bus : Bus (Header f) := Bus.equiv
  (Equiv.mk (fun p : Header f => (p.graph, (p.lines, p.exponent))) (fun t : f.Graph × f.Lines × Signed (radius c) => (⟨t.1, t.2.1, t.2.2⟩ : Header f)) (fun _ => rfl) (fun _ => rfl))

lemma _root_.OAI.NumberTheory.HeckeWeil.Flats.Press.Header.bus_width :
    width (Header f) = width (f.Graph × f.Lines × Signed (radius c)) := rfl

lemma _root_.OAI.NumberTheory.HeckeWeil.Flats.Press.Header.bus_mk :
    Gates (fun t : f.Graph × f.Lines × Signed (radius c) => (⟨t.1, t.2.1, t.2.2⟩ : Header f)) 0 := Cost.own (f.Graph × f.Lines × Signed (radius c))

lemma _root_.OAI.NumberTheory.HeckeWeil.Flats.Press.Header.bus_proj_graph :
    Gates (fun p : Header f => p.graph) 0 :=
  let h : Cost (.own (Header f)) (fun p : Header f => (p.graph, (p.lines, p.exponent))) 0 := Cost.own (Header f)
  (Cost.fst h)

lemma _root_.OAI.NumberTheory.HeckeWeil.Flats.Press.Header.bus_proj_lines :
    Gates (fun p : Header f => p.lines) 0 :=
  let h : Cost (.own (Header f)) (fun p : Header f => (p.graph, (p.lines, p.exponent))) 0 := Cost.own (Header f)
  (Cost.fst (Cost.snd h))

lemma _root_.OAI.NumberTheory.HeckeWeil.Flats.Press.Header.bus_proj_exponent :
    Gates (fun p : Header f => p.exponent) 0 :=
  let h : Cost (.own (Header f)) (fun p : Header f => (p.graph, (p.lines, p.exponent))) 0 := Cost.own (Header f)
  (Cost.snd (Cost.snd h))

instance _root_.OAI.NumberTheory.HeckeWeil.Flats.Press.Header.bus_pin : Finite (Pin (Header f)) :=
  inferInstanceAs (Finite (Pin (f.Graph × f.Lines × Signed (radius c))))

instance _root_.OAI.NumberTheory.HeckeWeil.Flats.Press.Header.bus_finite : Finite (Header f) := Bus.finite (Header f)

variable {f : Format c}

namespace Stock

variable (s : Stock f)

/-- Tape for the file. -/
def tape := s.p.tape s.o

/-- Decode gate via short code. -/
def gate (w : Word c) := s.decode (s.short w)

/-- Decode row (wiring public, widths from private file). -/
def row (a : Header f) (b : f.File) : f.Row :=
  ⟨a.graph, s.gate ∘ b⟩

/-- Invariant during iteration. -/
structure Valid (weight : Weight) (limit : ℕ) (a : Header f) (b : f.File) : Prop where
  thin : a.lines.Thin
  good : (s.row a b).web.Good
  small : (s.row a b).Small
  load z : (s.row a b).web.load z ≤ f.loadCap
  safe : (s.row a b).web.potential weight ≤ limit

/-- Dyadically weighted row. -/
def value (a : Header f) (b : f.File) (x : c.Exterior) : ℚ :=
  2 ^ a.exponent.val * ((s.row a b).eval (a.lines.ext (air x)) : ℚ)

/-- Header-file stage with potential target. -/
abbrev stage (weight : Weight) (limit : ℕ) : Stage c where
  Public := Header f
  Local := f.File
  view := s.tape.get
  ok := s.Valid weight limit
  value := s.value

namespace Valid

variable {s : Stock f} {weight : Weight} {limit : ℕ} {a : Header f} {b : f.File}

lemma W (h : s.Valid weight limit a b) : (s.row a b).web.W ≤ limit := by
  exact_mod_cast ((s.row a b).web.potential_ge weight).trans h.safe

/-- Large absolute exponent: can discard using magnitude bound and integrality. -/
lemma far (h : s.Valid weight limit a b) (x : c.Exterior)
    (e : aim c + limit ≤ a.exponent.val.natAbs) :
    Near (aim c) (s.value a b x) 0 := by
  refine Near.far _ (Coeff.mono ⟨⟨_, rfl⟩, ?_⟩ h.W) e
  exact_mod_cast (s.row a b).abs_eval_le h.small _

end Valid
end Stock

/-- Any metadata with a small type can occupy one word. -/
lemma file_encode {A : Type} [Finite A] (h : Nat.clog 2 (Nat.card A) ≤ word c) :
    Nonempty (A ↪ Word c) := by
  let := Fintype.ofFinite A
  exact Function.Embedding.nonempty_of_card_le (by (set_option backward.isDefEq.respectTransparency false in
                                                    let q2 := word c
                                                    have q3 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                    have q4 := Oom.fuse_cancel _ _ _ _ _ _ q3 (Oom.L (Nat.card A)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                    have q5 := Oom.fuse_cancel _ _ _ _ _ _ q4 (Oom.L (Fintype.card A)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                    have q6 := Oom.fuse_both _ _ _ _ _ _ q5 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                    let q8 := Oom.L (Fintype.card (Fin q2 → Bool))
                                                    have q11 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                    have q12 := Oom.fuse_right _ _ _ _ _ _ q11 (Oom.L (Nat.card A)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                    have q13 := Oom.fuse_left _ _ _ _ _ _ q12 q8 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                    have q14 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.L (Fintype.card A)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                    have q15 := Oom.fuse_both _ _ _ _ _ _ q14 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                    let q17 := Oom.L (Nat.card (Fin q2 → Bool))
                                                    have q18 := Oom.eq_bwd _ _ (@Oom.fcard (Fin q2 → Bool) Pi.instFintype)
                                                    have q20 := fun (q16 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q8 (Oom.dot (Int.negSucc 0) q17 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q18)
                                                      (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q17 q8 _ _ rfl) q16)
                                                    let q22 := Oom.L (2 ^ q2)
                                                    have q24 := fun (q21 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q17 (Oom.dot (Int.negSucc 0) q22 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                                                      (Oom.eq_bwd _ _ (@card_bits q2))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q22 q17 _ _ rfl) q21)
                                                    let q26 := Oom.V (Nat.clog 2 (Nat.card A))
                                                    have q28 := fun (q25 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V q2) (Oom.dot (Int.negSucc 0) q26 Oom.dotZ)))) => Oom.Laws.V_le _ _ h
                                                      (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q26 _ _ _ rfl) q25)
                                                    have q29 := Oom.fuse_left _ _ _ _ _ _ q12 q26 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                    have q30 := Oom.fuse_cancel _ _ _ _ _ _ q29 (Oom.V q2) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                    have q31 := Oom.fuse_both _ _ _ _ _ _ q30 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q32 := Oom.fuse_cancel _ _ _ _ _ _ q4 q26 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                    have q33 := Oom.fuse_both _ _ _ _ _ _ q32 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                    have q34 := Oom.Laws.V_clog_lo _ _ (@Eq.refl ℕ (Nat.clog 2 (Nat.card A)))
                                                    have q35 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q26 (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card A)) Oom.dotZ))) q34
                                                    have q36 := Oom.fuse_pos _ _ _ _ _ _ q33 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q35
                                                    have q37 := Oom.fuse_neg _ _ _ _ _ _ q31 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q36
                                                    have q38 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q28 q37)
                                                    have q39 := Oom.fuse_cancel _ _ _ _ _ _ q4 (Oom.V q2) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                    have q40 := Oom.fuse_both _ _ _ _ _ _ q39 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                    have q41 := Oom.fuse_pos _ _ _ _ _ _ q40 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q38
                                                    have q42 := Oom.fuse_left _ _ _ _ _ _ q12 (Oom.V q2) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                    have q43 := Oom.fuse_cancel _ _ _ _ _ _ q42 q22 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                    have q44 := Oom.fuse_both _ _ _ _ _ _ q43 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q45 := Oom.fuse_neg _ _ _ _ _ _ q44 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q41
                                                    have q46 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q22 (Oom.dot (Int.negSucc 0) (Oom.V q2) Oom.dotZ)))) _ (Oom.Laws.L_powTwo_lo _ _
                                                      (@Eq.refl ℕ (2 ^ q2))) q45
                                                    have q47 := Oom.fuse_cancel _ _ _ _ _ _ q4 q22 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                    have q48 := Oom.fuse_both _ _ _ _ _ _ q47 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                    have q49 := Oom.fuse_pos _ _ _ _ _ _ q48 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q46)
                                                    have q50 := Oom.fuse_left _ _ _ _ _ _ q12 q22 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                    have q51 := Oom.fuse_cancel _ _ _ _ _ _ q50 q17 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                    have q52 := Oom.fuse_both _ _ _ _ _ _ q51 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q53 := Oom.fuse_neg _ _ _ _ _ _ q52 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q49
                                                    have q54 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q24 q53)
                                                    have q55 := Oom.fuse_cancel _ _ _ _ _ _ q4 q17 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                    have q56 := Oom.fuse_both _ _ _ _ _ _ q55 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                    have q57 := Oom.fuse_pos _ _ _ _ _ _ q56 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q54
                                                    have q58 := Oom.fuse_left _ _ _ _ _ _ q12 q17 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                    have q59 := Oom.fuse_cancel _ _ _ _ _ _ q58 q8 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                    have q60 := Oom.fuse_both _ _ _ _ _ _ q59 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q61 := Oom.fuse_neg _ _ _ _ _ _ q60 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q57
                                                    have q62 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q20 q61)
                                                    have q63 := Oom.fuse_cancel _ _ _ _ _ _ q4 q8 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                    have q64 := Oom.fuse_both _ _ _ _ _ _ q63 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                    have q65 := Oom.fuse_pos _ _ _ _ _ _ q64 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q62
                                                    have q66 := Oom.fuse_neg _ _ _ _ _ _ q15 rfl rfl rfl true true q65
                                                    have q70 := fun (q1 : Nat.lt (Fintype.card (Fin q2 → Bool)) (Fintype.card A)) => have q10 := (fun (q7 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L
                                                      (Fintype.card A)) (Oom.dot (Int.negSucc 0) q8 Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q8 _ _ _ rfl) q7) :);
                                                      have q67 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q10 q66) :); have q68 := (Oom.fuse_pos _ _ _ _ _ _ q6 rfl rfl rfl false _ Oom.miss_zero q67 :);
                                                      (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@Oom.fcard A this)) q68 :)
                                                    exact Nat.le_of_not_gt q70))

/-- Word allocation in this format. -/
def spacing (f : Format c) : Offset c f.X := offset (by (set_option backward.isDefEq.respectTransparency false in
                                                         let q2 := word c
                                                         have q3 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                         let q4 := Oom.V c.dp
                                                         have q5 := Oom.fuse_right _ _ _ _ _ _ q3 q4 (Int.negSucc 1999) (Int.ofNat 2000) rfl
                                                         let q6 := Oom.V c.dJ
                                                         have q7 := Oom.fuse_right _ _ _ _ _ _ q5 q6 (Int.ofNat 10) (Int.negSucc 9) rfl
                                                         let q8 := Oom.L (Nat.card (Vec f.n) * Nat.card (Vec (lo c)))
                                                         have q9 := Oom.fuse_left _ _ _ _ _ _ q7 q8 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                         let q10 := Oom.L (Nat.card (Vec f.n × Vec (lo c)))
                                                         have q11 := Oom.fuse_cancel _ _ _ _ _ _ q9 q10 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                         have q12 := Oom.fuse_both _ _ _ _ _ _ q11 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                         have q13 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                         have q14 := Oom.fuse_cancel _ _ _ _ _ _ q13 q4 (Int.ofNat 2000) (Int.negSucc 1999) rfl
                                                         have q15 := Oom.fuse_cancel _ _ _ _ _ _ q14 q6 (Int.negSucc 9) (Int.ofNat 10) rfl
                                                         have q16 := Oom.fuse_cancel _ _ _ _ _ _ q15 q8 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                         have q17 := Oom.fuse_both _ _ _ _ _ _ q16 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                         let q19 := Oom.L (Nat.card (Vec (lo c)))
                                                         let q20 := Oom.L (Nat.card (Vec f.n))
                                                         have q23 := fun (q18 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q8 (Oom.dot (Int.ofNat 1) q19 (Oom.dot (Int.ofNat 1) q20 Oom.dotZ)))))
                                                           (q21 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q8 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _
                                                           (@Oom.Order.ins _ q8 _ _ _ (@Oom.Order.step _ _ q20 q19 _ _ rfl) rfl) q18) q21
                                                         have q24 := Oom.fuse_left _ _ _ _ _ _ q7 q20 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                         have q25 := Oom.fuse_left _ _ _ _ _ _ q24 q19 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                         have q26 := Oom.fuse_cancel _ _ _ _ _ _ q25 q8 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q27 := Oom.fuse_both _ _ _ _ _ _ q26 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q28 := Oom.fuse_both _ _ _ _ _ _ q13 q4 (Int.ofNat 2000) (Int.negSucc 2019) (Int.negSucc 19) rfl
                                                         have q29 := Oom.fuse_cancel _ _ _ _ _ _ q28 q6 (Int.negSucc 9) (Int.ofNat 10) rfl
                                                         have q30 := Oom.fuse_left _ _ _ _ _ _ q29 q20 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                         have q31 := Oom.fuse_cancel _ _ _ _ _ _ q30 q19 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q32 := Oom.fuse_both _ _ _ _ _ _ q31 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                         have q33 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (card_vector f.n))
                                                         have q34 := Oom.fuse_right _ _ _ _ _ _ q3 q4 (Int.ofNat 20) (Int.negSucc 19) rfl
                                                         let q35 := Oom.L (2 ^ f.n)
                                                         have q36 := Oom.fuse_left _ _ _ _ _ _ q34 q35 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                         have q37 := Oom.fuse_cancel _ _ _ _ _ _ q36 q20 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                         have q38 := Oom.fuse_both _ _ _ _ _ _ q37 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q39 := Oom.Laws.V_le _ _ (Oom.eq_le (hi c) _ (@Eq.refl ℕ (20 * c.dp)))
                                                         have q40 := Oom.fuse_cancel _ _ _ _ _ _ q13 q4 (Int.negSucc 19) (Int.ofNat 20) rfl
                                                         let q41 := Oom.V (20 * c.dp)
                                                         have q42 := Oom.fuse_cancel _ _ _ _ _ _ q40 q41 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                         have q43 := Oom.fuse_both _ _ _ _ _ _ q42 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                         have q44 := Oom.Laws.V_mul_l_up _ _ _ (@Eq.refl ℕ (20 * c.dp)) _ (@Eq.refl ℕ 20)
                                                         have q45 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q41 (Oom.dot (Int.ofNat 20) q4 Oom.dotZ))) q44
                                                         have q46 := Oom.fuse_pos _ _ _ _ _ _ q43 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q45
                                                         have q47 := Oom.fuse_left _ _ _ _ _ _ q34 q41 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                         let q48 := Oom.V (hi c)
                                                         have q49 := Oom.fuse_cancel _ _ _ _ _ _ q47 q48 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                         have q50 := Oom.fuse_both _ _ _ _ _ _ q49 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q51 := Oom.fuse_neg _ _ _ _ _ _ q50 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q46
                                                         have q52 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q48 (Oom.dot (Int.ofNat 1) q41 Oom.dotZ)))) _ q39 q51
                                                         have q53 := Oom.fuse_cancel _ _ _ _ _ _ q40 q48 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                         have q54 := Oom.fuse_both _ _ _ _ _ _ q53 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                         have q55 := Oom.fuse_pos _ _ _ _ _ _ q54 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q52)
                                                         have q56 := Oom.fuse_left _ _ _ _ _ _ q34 q48 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                         have q57 := Oom.fuse_cancel _ _ _ _ _ _ q56 (Oom.V f.n) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                         have q58 := Oom.fuse_both _ _ _ _ _ _ q57 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q59 := Oom.fuse_neg _ _ _ _ _ _ q58 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q55
                                                         have q60 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V f.n) (Oom.dot (Int.ofNat 1) q48 Oom.dotZ)))) _ (Oom.Laws.V_le _ _
                                                           (@Format.high c f)) q59
                                                         have q61 := Oom.fuse_cancel _ _ _ _ _ _ q40 (Oom.V f.n) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                         have q62 := Oom.fuse_both _ _ _ _ _ _ q61 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                         have q63 := Oom.fuse_pos _ _ _ _ _ _ q62 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q60)
                                                         have q64 := Oom.fuse_left _ _ _ _ _ _ q34 (Oom.V f.n) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                         have q65 := Oom.fuse_cancel _ _ _ _ _ _ q64 q35 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                         have q66 := Oom.fuse_both _ _ _ _ _ _ q65 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q67 := Oom.fuse_neg _ _ _ _ _ _ q66 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q63
                                                         have q68 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q35 (Oom.dot (Int.ofNat 1) (Oom.V f.n) Oom.dotZ)))) _
                                                           (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ f.n))) q67
                                                         have q69 := Oom.fuse_cancel _ _ _ _ _ _ q40 q35 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                         have q70 := Oom.fuse_both _ _ _ _ _ _ q69 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                         have q71 := Oom.fuse_pos _ _ _ _ _ _ q70 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q68)
                                                         have q72 := Oom.fuse_neg _ _ _ _ _ _ q38 rfl rfl rfl false false q71
                                                         have q73 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q20 (Oom.dot (Int.ofNat 1) q35 Oom.dotZ)))) _ q33 q72
                                                         have q74 := Oom.fuse_cancel _ _ _ _ _ _ q40 q20 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                         have q75 := Oom.fuse_both _ _ _ _ _ _ q74 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                         have q76 := Oom.fuse_pos _ _ _ _ _ _ q75 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q73)
                                                         have q77 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (card_vector (lo c)))
                                                         have q78 := Oom.fuse_right _ _ _ _ _ _ q3 q4 (Int.negSucc 2019) (Int.ofNat 2020) rfl
                                                         have q79 := Oom.fuse_right _ _ _ _ _ _ q78 q6 (Int.ofNat 10) (Int.negSucc 9) rfl
                                                         let q80 := Oom.L (2 ^ lo c)
                                                         have q81 := Oom.fuse_left _ _ _ _ _ _ q79 q80 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                         have q82 := Oom.fuse_cancel _ _ _ _ _ _ q81 q19 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q83 := Oom.fuse_both _ _ _ _ _ _ q82 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                         have q84 := Oom.fuse_cancel _ _ _ _ _ _ q13 q4 (Int.ofNat 2020) (Int.negSucc 2019) rfl
                                                         have q85 := Oom.fuse_cancel _ _ _ _ _ _ q84 q6 (Int.negSucc 9) (Int.ofNat 10) rfl
                                                         have q86 := Oom.fuse_cancel _ _ _ _ _ _ q85 q80 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                         have q87 := Oom.fuse_both _ _ _ _ _ _ q86 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                         let q89 := Oom.V (c.dH - hi c - block c)
                                                         let q90 := Oom.V (block c)
                                                         let q91 := Oom.V (c.dH - hi c)
                                                         have q94 := fun (q88 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q89 (Oom.dot (Int.negSucc 0) q90 (Oom.dot (Int.ofNat 1) q91 Oom.dotZ)))))
                                                           (q92 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q89 Oom.dotZ))) => Oom.Laws.V_sub_up _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q89 _ _ _
                                                           (@Oom.Order.step _ _ q91 q90 _ _ rfl) rfl) q88) q92
                                                         have q95 := Oom.fuse_left _ _ _ _ _ _ q79 q91 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                         have q96 := Oom.fuse_left _ _ _ _ _ _ q95 q90 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                         have q97 := Oom.fuse_cancel _ _ _ _ _ _ q96 q89 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q98 := Oom.fuse_both _ _ _ _ _ _ q97 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q99 := Oom.fuse_both _ _ _ _ _ _ q13 q4 (Int.ofNat 2020) (Int.negSucc 1999) (Int.ofNat 20) rfl
                                                         have q100 := Oom.fuse_left _ _ _ _ _ _ q99 q6 (Int.negSucc 9) (Int.negSucc 9) rfl
                                                         have q101 := Oom.fuse_left _ _ _ _ _ _ q100 q91 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                         have q102 := Oom.fuse_cancel _ _ _ _ _ _ q101 q90 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q103 := Oom.fuse_both _ _ _ _ _ _ q102 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                         have q104 := Oom.fuse_cancel _ _ _ _ _ _ q13 q4 (Int.ofNat 20) (Int.negSucc 19) rfl
                                                         have q105 := Oom.fuse_cancel _ _ _ _ _ _ q104 q6 (Int.negSucc 9) (Int.ofNat 10) rfl
                                                         have q106 := Oom.fuse_cancel _ _ _ _ _ _ q105 q91 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                         have q107 := Oom.fuse_both _ _ _ _ _ _ q106 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                         let q109 := Oom.V c.dH
                                                         have q112 := fun (q108 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q91 (Oom.dot (Int.negSucc 0) q48 (Oom.dot (Int.ofNat 1) q109 Oom.dotZ)))))
                                                           (q110 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q91 Oom.dotZ))) => Oom.Laws.V_sub_up _ _ _ rfl (@Oom.Order.restore _ _ _ _
                                                           (@Oom.Order.ins _ q91 _ _ _ (@Oom.Order.step _ _ q109 q48 _ _ rfl) rfl) q108) q110
                                                         have q113 := Oom.fuse_right _ _ _ _ _ _ q3 q4 (Int.negSucc 19) (Int.ofNat 20) rfl
                                                         have q114 := Oom.fuse_right _ _ _ _ _ _ q113 q6 (Int.ofNat 10) (Int.negSucc 9) rfl
                                                         have q115 := Oom.fuse_left _ _ _ _ _ _ q114 q109 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                         have q116 := Oom.fuse_left _ _ _ _ _ _ q115 q48 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                         have q117 := Oom.fuse_cancel _ _ _ _ _ _ q116 q91 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                         have q118 := Oom.fuse_both _ _ _ _ _ _ q117 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                         have q119 := Oom.fuse_left _ _ _ _ _ _ q104 q6 (Int.negSucc 9) (Int.negSucc 9) rfl
                                                         have q120 := Oom.fuse_left _ _ _ _ _ _ q119 q109 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                         have q121 := Oom.fuse_cancel _ _ _ _ _ _ q120 q48 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q122 := Oom.fuse_both _ _ _ _ _ _ q121 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q123 := Oom.Laws.V_le _ _ (Oom.eq_le _ _ (Scale.dH_eq c))
                                                         have q124 := Oom.fuse_right _ _ _ _ _ _ q3 q6 (Int.ofNat 10) (Int.negSucc 9) rfl
                                                         let q125 := Oom.V (10 * c.dJ)
                                                         have q126 := Oom.fuse_left _ _ _ _ _ _ q124 q125 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                         have q127 := Oom.fuse_cancel _ _ _ _ _ _ q126 q109 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                         have q128 := Oom.fuse_both _ _ _ _ _ _ q127 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q129 := Oom.fuse_cancel _ _ _ _ _ _ q13 q6 (Int.negSucc 9) (Int.ofNat 10) rfl
                                                         have q130 := Oom.fuse_cancel _ _ _ _ _ _ q129 q125 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                         have q131 := Oom.fuse_both _ _ _ _ _ _ q130 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                         have q132 := Oom.Laws.V_mul_l_up _ _ _ (@Eq.refl ℕ (10 * c.dJ)) _ (@Eq.refl ℕ 10)
                                                         have q133 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q125 (Oom.dot (Int.ofNat 10) q6 Oom.dotZ))) q132
                                                         have q134 := Oom.fuse_pos _ _ _ _ _ _ q131 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q133
                                                         have q135 := Oom.fuse_neg _ _ _ _ _ _ q128 rfl rfl rfl false false q134
                                                         have q136 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q109 (Oom.dot (Int.ofNat 1) q125 Oom.dotZ)))) _ q123 q135
                                                         have q137 := Oom.fuse_cancel _ _ _ _ _ _ q129 q109 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                         have q138 := Oom.fuse_both _ _ _ _ _ _ q137 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                         have q139 := Oom.fuse_pos _ _ _ _ _ _ q138 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q136)
                                                         have q142 := fun (q140 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q48 (Oom.dot (Int.negSucc 0) q41 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Oom.eq_le _ (hi c)
                                                           (@Eq.refl ℕ (20 * c.dp))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q41 q48 _ _ rfl) q140)
                                                         have q143 := Oom.fuse_left _ _ _ _ _ _ q113 q41 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                         have q144 := Oom.fuse_cancel _ _ _ _ _ _ q143 q48 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                         have q145 := Oom.fuse_both _ _ _ _ _ _ q144 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q146 := Oom.fuse_cancel _ _ _ _ _ _ q104 q41 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                         have q147 := Oom.fuse_both _ _ _ _ _ _ q146 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                         have q148 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ (20 * c.dp)) _ (@Eq.refl ℕ 20)
                                                         have q149 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q41 (Oom.dot (Int.negSucc 19) q4 Oom.dotZ))) q148
                                                         have q150 := Oom.fuse_pos _ _ _ _ _ _ q147 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q149
                                                         have q151 := Oom.fuse_neg _ _ _ _ _ _ q145 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q150
                                                         have q152 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q142 q151)
                                                         have q153 := Oom.fuse_pos _ _ _ _ _ _ q122 rfl rfl rfl true _ q139 q152
                                                         have q154 := Oom.fuse_neg _ _ _ _ _ _ q118 rfl rfl rfl false false q153
                                                         have q155 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 10)
                                                         have q156 := Oom.fuse_right _ _ _ _ _ _ q155 q4 (Int.negSucc 19) (Int.ofNat 2) rfl
                                                         have q157 := Oom.fuse_right _ _ _ _ _ _ q156 q6 (Int.ofNat 10) (Int.negSucc 0) rfl
                                                         have q158 := Oom.fuse_cancel _ _ _ _ _ _ q157 q91 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                         have q159 := Oom.fuse_both _ _ _ _ _ _ q158 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                         have q160 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 999999999999999998)
                                                         have q161 := Oom.fuse_both _ _ _ _ _ _ q160 q4 (Int.ofNat 2) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                         have q162 := Oom.fuse_cancel _ _ _ _ _ _ q161 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                         have q163 := Oom.fuse_both _ _ _ _ _ _ q162 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                         let q165 := Oom.V (shield 1000000000000000000 * c.S)
                                                         have q167 := fun (q164 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q4 (Oom.dot (Int.negSucc 0) q165 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dp_lower c)
                                                           (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q165 q4 _ _ rfl) q164)
                                                         have q168 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                                                         have q169 := Oom.fuse_left _ _ _ _ _ _ q168 (Oom.V c.S) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                         have q170 := Oom.fuse_cancel _ _ _ _ _ _ q169 q165 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                         have q171 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                         have q172 := Oom.fuse_both _ _ _ _ _ _ q170 Oom.dotU (Int.ofNat 0)
                                                           (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                           (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q171
                                                         let q174 := Oom.V (shield 1000000000000000000 * c.dS)
                                                         have q176 := fun (q173 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.S) (Oom.dot (Int.negSucc 0) q174 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                           (Scale.S_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q174 _ _ _ rfl) q173)
                                                         let q178 := Oom.V (shield 1000000000000000000 * c.R)
                                                         have q180 := fun (q177 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) q178 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                           (Scale.dS_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q178 _ _ _ rfl) q177)
                                                         let q182 := Oom.V (shield 1000000000000000000 * c.R0)
                                                         have q184 := fun (q181 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) q182 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                           (Scale.R_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q182 _ _ _ rfl) q181)
                                                         have q185 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                         have q186 := Oom.fuse_both _ _ _ _ _ _ q185 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                         let q188 := Oom.V (shield 1000000000000000000 * c.M)
                                                         have q190 := fun (q187 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) q188 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                           (Scale.R0_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q188 _ _ _ rfl) q187)
                                                         have q191 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.V c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                         have q192 := Oom.fuse_both _ _ _ _ _ _ q191 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                                         have q195 := fun (q193 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.M) (Oom.dot (Int.negSucc 0) (Oom.V
                                                           (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.M_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q193)
                                                         have q196 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                                                         have q197 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q196)
                                                         have q198 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                         have q199 := Oom.fuse_both _ _ _ _ _ _ q198 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                                         have q200 := Oom.fuse_pos _ _ _ _ _ _ q199 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q197
                                                         have q201 := Oom.fuse_left _ _ _ _ _ _ q3 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                         have q202 := Oom.fuse_cancel _ _ _ _ _ _ q201 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                         have q203 := Oom.fuse_both _ _ _ _ _ _ q202 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
                                                         have q204 := Oom.fuse_neg _ _ _ _ _ _ q203 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q200
                                                         have q205 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q195 q204)
                                                         have q206 := Oom.fuse_pos _ _ _ _ _ _ q192 rfl rfl rfl true _ Oom.miss_zero q205
                                                         have q207 := Oom.fuse_left _ _ _ _ _ _ q168 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                         have q208 := Oom.fuse_cancel _ _ _ _ _ _ q207 q188 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                         have q209 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000)
                                                         have q210 := Oom.fuse_both _ _ _ _ _ _ q208 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) q209
                                                         have q211 := Oom.fuse_neg _ _ _ _ _ _ q210 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q206
                                                         have q212 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q188 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.M) Oom.dotZ)))) _
                                                           (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q211
                                                         have q213 := Oom.fuse_cancel _ _ _ _ _ _ q13 q188 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                         have q214 := Oom.fuse_both _ _ _ _ _ _ q213 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                         have q215 := Oom.fuse_pos _ _ _ _ _ _ q214 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q212)
                                                         have q216 := Oom.fuse_left _ _ _ _ _ _ q3 q188 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                         have q217 := Oom.fuse_cancel _ _ _ _ _ _ q216 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                         have q218 := Oom.fuse_both _ _ _ _ _ _ q217 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q209
                                                         have q219 := Oom.fuse_neg _ _ _ _ _ _ q218 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q215
                                                         have q220 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q190 q219)
                                                         have q221 := Oom.fuse_pos _ _ _ _ _ _ q186 rfl rfl rfl true _ Oom.miss_zero q220
                                                         have q222 := Oom.fuse_left _ _ _ _ _ _ q168 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                         have q223 := Oom.fuse_cancel _ _ _ _ _ _ q222 q182 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                         have q224 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                         have q225 := Oom.fuse_both _ _ _ _ _ _ q223 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                           (Int.ofNat 1000000000000000000000000000000000000) q224
                                                         have q226 := Oom.fuse_neg _ _ _ _ _ _ q225 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q221
                                                         have q227 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q182 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R0) Oom.dotZ)))) _
                                                           (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q226
                                                         have q228 := Oom.fuse_cancel _ _ _ _ _ _ q13 q182 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                         have q229 := Oom.fuse_both _ _ _ _ _ _ q228 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                           (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                         have q230 := Oom.fuse_pos _ _ _ _ _ _ q229 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q227)
                                                         have q231 := Oom.fuse_left _ _ _ _ _ _ q3 q182 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                         have q232 := Oom.fuse_cancel _ _ _ _ _ _ q231 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                         have q233 := Oom.fuse_both _ _ _ _ _ _ q232 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                           (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q224
                                                         have q234 := Oom.fuse_neg _ _ _ _ _ _ q233 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q230
                                                         have q235 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q184 q234)
                                                         have q236 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                         have q237 := Oom.fuse_both _ _ _ _ _ _ q236 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                           (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                         have q238 := Oom.fuse_pos _ _ _ _ _ _ q237 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q235
                                                         have q239 := Oom.fuse_left _ _ _ _ _ _ q168 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                         have q240 := Oom.fuse_cancel _ _ _ _ _ _ q239 q178 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                         have q241 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                                         have q242 := Oom.fuse_both _ _ _ _ _ _ q240 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                           (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q241
                                                         have q243 := Oom.fuse_neg _ _ _ _ _ _ q242 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q238
                                                         have q244 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q178 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R) Oom.dotZ)))) _
                                                           (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q243
                                                         have q245 := Oom.fuse_cancel _ _ _ _ _ _ q13 q178 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                         have q246 := Oom.fuse_both _ _ _ _ _ _ q245 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                                           (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                         have q247 := Oom.fuse_pos _ _ _ _ _ _ q246 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q244)
                                                         have q248 := Oom.fuse_left _ _ _ _ _ _ q3 q178 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                         have q249 := Oom.fuse_cancel _ _ _ _ _ _ q248 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                         have q250 := Oom.fuse_both _ _ _ _ _ _ q249 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                           (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q241
                                                         have q251 := Oom.fuse_neg _ _ _ _ _ _ q250 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q247
                                                         have q252 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q180 q251)
                                                         have q253 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                         have q254 := Oom.fuse_both _ _ _ _ _ _ q253 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                                           (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                         have q255 := Oom.fuse_pos _ _ _ _ _ _ q254 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q252
                                                         have q256 := Oom.fuse_left _ _ _ _ _ _ q168 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                         have q257 := Oom.fuse_cancel _ _ _ _ _ _ q256 q174 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                         have q258 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                         have q259 := Oom.fuse_both _ _ _ _ _ _ q257 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                           (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q258
                                                         have q260 := Oom.fuse_neg _ _ _ _ _ _ q259 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q255
                                                         have q261 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q174 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dS) Oom.dotZ)))) _
                                                           (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q260
                                                         have q262 := Oom.fuse_cancel _ _ _ _ _ _ q13 q174 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                         have q263 := Oom.fuse_both _ _ _ _ _ _ q262 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                           (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                         have q264 := Oom.fuse_pos _ _ _ _ _ _ q263 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q261)
                                                         have q265 := Oom.fuse_left _ _ _ _ _ _ q3 q174 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                         have q266 := Oom.fuse_cancel _ _ _ _ _ _ q265 (Oom.V c.S) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                         have q267 := Oom.fuse_both _ _ _ _ _ _ q266 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                           (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q258
                                                         have q268 := Oom.fuse_neg _ _ _ _ _ _ q267 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q264
                                                         have q269 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q176 q268)
                                                         have q270 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.V c.S) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                         have q271 := Oom.fuse_both _ _ _ _ _ _ q270 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                           (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                         have q272 := Oom.fuse_pos _ _ _ _ _ _ q271 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q269
                                                         have q273 := Oom.fuse_neg _ _ _ _ _ _ q172 rfl rfl rfl false false q272
                                                         have q274 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q165 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.S) Oom.dotZ)))) _
                                                           (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q273
                                                         have q275 := Oom.fuse_cancel _ _ _ _ _ _ q13 q165 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                         have q276 := Oom.fuse_both _ _ _ _ _ _ q275 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                           (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                         have q277 := Oom.fuse_pos _ _ _ _ _ _ q276 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q274)
                                                         have q278 := Oom.fuse_left _ _ _ _ _ _ q3 q165 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                         have q279 := Oom.fuse_cancel _ _ _ _ _ _ q278 q4 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                         have q280 := Oom.fuse_both _ _ _ _ _ _ q279 Oom.dotU (Int.ofNat 0)
                                                           (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                           (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q171
                                                         have q281 := Oom.fuse_neg _ _ _ _ _ _ q280 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q277
                                                         have q282 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q167 q281)
                                                         have q283 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                         have q284 := Oom.fuse_cancel _ _ _ _ _ _ q283 q4 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q285 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                         have q286 := Oom.fuse_both _ _ _ _ _ _ q284 Oom.dotU (Int.ofNat 0)
                                                           (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q285
                                                         have q287 := Oom.fuse_pos _ _ _ _ _ _ q286 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q282
                                                         let q289 := Oom.V (shield 1000000000000000000 * c.dp)
                                                         have q291 := fun (q288 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q6 (Oom.dot (Int.negSucc 0) q289 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dJ_lower c)
                                                           (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q289 q6 _ _ rfl) q288)
                                                         have q292 := Oom.fuse_right _ _ _ _ _ _ q3 q4 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                         have q293 := Oom.fuse_left _ _ _ _ _ _ q292 q289 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                         have q294 := Oom.fuse_cancel _ _ _ _ _ _ q293 q6 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q295 := Oom.fuse_both _ _ _ _ _ _ q294 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q296 := Oom.fuse_cancel _ _ _ _ _ _ q13 q4 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                                         have q297 := Oom.fuse_cancel _ _ _ _ _ _ q296 q289 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                         have q298 := Oom.fuse_both _ _ _ _ _ _ q297 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q299 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q289 (Oom.dot (Int.negSucc 999999999999999999) q4 Oom.dotZ)))
                                                           (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                                         have q300 := Oom.fuse_pos _ _ _ _ _ _ q298 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q299
                                                         have q301 := Oom.fuse_neg _ _ _ _ _ _ q295 rfl rfl rfl false false q300
                                                         have q302 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q291 q301)
                                                         have q303 := Oom.fuse_pos _ _ _ _ _ _ q163 rfl rfl rfl true _ q287 q302
                                                         have q304 := Oom.fuse_neg _ _ _ _ _ _ q159 rfl rfl rfl false false q303
                                                         have q305 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q112 q154 q304)
                                                         have q306 := Oom.fuse_pos _ _ _ _ _ _ q107 rfl rfl rfl true _ Oom.miss_zero q305
                                                         let q308 := Oom.V (shield 2000 * c.dp)
                                                         have q309 := Oom.eq_le _ (block c) (@Eq.refl ℕ (shield 2000 * c.dp))
                                                         have q311 := fun (q307 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q90 (Oom.dot (Int.negSucc 0) q308 Oom.dotZ)))) => Oom.Laws.V_le _ _ q309
                                                           (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q308 q90 _ _ rfl) q307)
                                                         have q312 := Oom.fuse_cancel _ _ _ _ _ _ q14 q308 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                         have q313 := Oom.fuse_both _ _ _ _ _ _ q312 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                         have q314 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ (shield 2000 * c.dp)) _ (shield_eq 2000)
                                                         have q315 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q308 (Oom.dot (Int.negSucc 1999) q4 Oom.dotZ))) q314
                                                         have q316 := Oom.fuse_pos _ _ _ _ _ _ q313 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q315
                                                         have q317 := Oom.fuse_left _ _ _ _ _ _ q5 q308 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                         have q318 := Oom.fuse_cancel _ _ _ _ _ _ q317 q90 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                         have q319 := Oom.fuse_both _ _ _ _ _ _ q318 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q320 := Oom.fuse_neg _ _ _ _ _ _ q319 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q316
                                                         have q321 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q311 q320)
                                                         have q322 := Oom.fuse_pos _ _ _ _ _ _ q103 rfl rfl rfl true _ q306 q321
                                                         have q323 := Oom.fuse_neg _ _ _ _ _ _ q98 rfl rfl rfl false false q322
                                                         have q324 := Oom.fuse_right _ _ _ _ _ _ q155 q4 (Int.negSucc 2019) (Int.ofNat 202) rfl
                                                         have q325 := Oom.fuse_right _ _ _ _ _ _ q324 q6 (Int.ofNat 10) (Int.negSucc 0) rfl
                                                         have q326 := Oom.fuse_cancel _ _ _ _ _ _ q325 q89 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                         have q327 := Oom.fuse_both _ _ _ _ _ _ q326 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q328 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 999999999999999798)
                                                         have q329 := Oom.fuse_both _ _ _ _ _ _ q328 q4 (Int.ofNat 202) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                         have q330 := Oom.fuse_cancel _ _ _ _ _ _ q329 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                         have q331 := Oom.fuse_both _ _ _ _ _ _ q330 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q332 := Oom.fuse_pos _ _ _ _ _ _ q331 rfl rfl rfl true _ q287 q302
                                                         have q333 := Oom.fuse_neg _ _ _ _ _ _ q327 rfl rfl rfl false false q332
                                                         have q334 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q94 q323 q333)
                                                         have q335 := Oom.fuse_cancel _ _ _ _ _ _ q85 q89 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                         have q336 := Oom.fuse_both _ _ _ _ _ _ q335 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q337 := Oom.fuse_pos _ _ _ _ _ _ q336 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q334
                                                         have q338 := Oom.fuse_left _ _ _ _ _ _ q79 q89 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                         have q339 := Oom.fuse_cancel _ _ _ _ _ _ q338 (Oom.V (lo c)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q340 := Oom.fuse_both _ _ _ _ _ _ q339 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q341 := Oom.fuse_neg _ _ _ _ _ _ q340 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q337
                                                         have q342 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (lo c)) (Oom.dot (Int.ofNat 1) q89 Oom.dotZ)))) _ (@Oom.Laws.V_le _ _
                                                           (@Oom.eq_le _ _ rfl)) q341
                                                         have q343 := Oom.fuse_cancel _ _ _ _ _ _ q85 (Oom.V (lo c)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                         have q344 := Oom.fuse_both _ _ _ _ _ _ q343 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q345 := Oom.fuse_pos _ _ _ _ _ _ q344 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q342)
                                                         have q346 := Oom.fuse_left _ _ _ _ _ _ q79 (Oom.V (lo c)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                         have q347 := Oom.fuse_cancel _ _ _ _ _ _ q346 q80 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q348 := Oom.fuse_both _ _ _ _ _ _ q347 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q349 := Oom.fuse_neg _ _ _ _ _ _ q348 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q345
                                                         have q350 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q80 (Oom.dot (Int.ofNat 1) (Oom.V (lo c)) Oom.dotZ)))) _
                                                           (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ lo c))) q349
                                                         have q351 := Oom.fuse_pos _ _ _ _ _ _ q87 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q350)
                                                         have q352 := Oom.fuse_neg _ _ _ _ _ _ q83 rfl rfl rfl false false q351
                                                         have q353 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q19 (Oom.dot (Int.ofNat 1) q80 Oom.dotZ)))) _ q77 q352
                                                         have q354 := Oom.fuse_pos _ _ _ _ _ _ q32 rfl rfl rfl true _ q76 (Oom.FM.Forward.toHolds _ _ q353)
                                                         have q355 := Oom.fuse_neg _ _ _ _ _ _ q27 rfl rfl rfl false false q354
                                                         have q356 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10) (Int.ofNat 1)
                                                         have q357 := Oom.fuse_both _ _ _ _ _ _ q356 q4 (Int.ofNat 2000) (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999997999) rfl
                                                         have q358 := Oom.fuse_cancel _ _ _ _ _ _ q357 q6 (Int.negSucc 9) (Int.ofNat 1) rfl
                                                         have q359 := Oom.fuse_both _ _ _ _ _ _ q358 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                         have q360 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9999999999999998000)
                                                           (Int.ofNat 9999999999999998000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                         have q361 := Oom.fuse_cancel _ _ _ _ _ _ q360 q4 (Int.negSucc 9999999999999997999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q362 := @Eq.refl ℤ (Int.negSucc 9999999999999998000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                         have q363 := Oom.fuse_both _ _ _ _ _ _ q361 Oom.dotU (Int.negSucc 0)
                                                           (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q362
                                                         have q364 := Oom.fuse_pos _ _ _ _ _ _ q363 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q282
                                                         have q365 := Oom.fuse_pos _ _ _ _ _ _ q359 rfl rfl rfl true _ q364 q302
                                                         have q366 := Oom.fuse_cancel _ _ _ _ _ _ q7 q8 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                         have q367 := Oom.fuse_both _ _ _ _ _ _ q366 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                         have q368 := Oom.fuse_neg _ _ _ _ _ _ q367 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q365
                                                         have q369 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q23 q355 q368)
                                                         have q370 := Oom.fuse_pos _ _ _ _ _ _ q17 rfl rfl rfl true _ Oom.miss_zero q369
                                                         have q371 := Oom.fuse_neg _ _ _ _ _ _ q12 rfl rfl rfl false false q370
                                                         have q372 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1852)
                                                         have q373 := Oom.fuse_both _ _ _ _ _ _ q372 q4 (Int.negSucc 1999) (Int.ofNat 148) (Int.negSucc 0) rfl
                                                         have q374 := Oom.fuse_cancel _ _ _ _ _ _ q373 q6 (Int.ofNat 10) (Int.negSucc 9) rfl
                                                         have q375 := Oom.fuse_cancel _ _ _ _ _ _ q374 q10 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                         have q376 := Oom.fuse_both _ _ _ _ _ _ q375 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                         let q378 := Oom.L (c.q / q2)
                                                         have q381 := Oom.fuse_right _ _ _ _ _ _ q3 q4 (Int.ofNat 148) (Int.negSucc 147) rfl
                                                         have q382 := Oom.fuse_right _ _ _ _ _ _ q381 q6 (Int.negSucc 9) (Int.ofNat 10) rfl
                                                         have q383 := Oom.fuse_left _ _ _ _ _ _ q382 q378 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                         have q384 := Oom.fuse_cancel _ _ _ _ _ _ q383 q10 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q385 := Oom.fuse_both _ _ _ _ _ _ q384 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                         have q386 := Oom.fuse_cancel _ _ _ _ _ _ q13 q4 (Int.negSucc 147) (Int.ofNat 148) rfl
                                                         have q387 := Oom.fuse_cancel _ _ _ _ _ _ q386 q6 (Int.ofNat 10) (Int.negSucc 9) rfl
                                                         have q388 := Oom.fuse_cancel _ _ _ _ _ _ q387 q378 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                         have q389 := Oom.fuse_both _ _ _ _ _ _ q388 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q390 := Oom.binary_num _ _ (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true)
                                                         have q391 := Oom.binary_eq _ _ (Scale.H_eq c) (Binary.pow c.dH q390)
                                                         have q392 := Oom.binary_eq _ _ (Scale.p_eq c) (Binary.pow c.dp q390)
                                                         have q393 := Oom.binary_eq _ _ (Scale.q_eq c) (Binary.div q391 (Binary.pow 20 q392))
                                                         have q394 := Oom.binary_eq q2 _ rfl (Binary.pow (shield 128) q392)
                                                         let q395 := Oom.L q2
                                                         have q396 := Oom.fuse_left _ _ _ _ _ _ q381 q395 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                         have q397 := Oom.fuse_right _ _ _ _ _ _ q396 q6 (Int.negSucc 9) (Int.ofNat 10) rfl
                                                         have q398 := Oom.fuse_left _ _ _ _ _ _ q397 (Oom.L c.q) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                         have q399 := Oom.fuse_cancel _ _ _ _ _ _ q398 q378 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q400 := Oom.fuse_both _ _ _ _ _ _ q399 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                         have q401 := Oom.fuse_both _ _ _ _ _ _ q13 q4 (Int.negSucc 147) (Int.ofNat 20) (Int.negSucc 127) rfl
                                                         have q402 := Oom.fuse_left _ _ _ _ _ _ q401 q395 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                         have q403 := Oom.fuse_cancel _ _ _ _ _ _ q402 q6 (Int.ofNat 10) (Int.negSucc 9) rfl
                                                         have q404 := Oom.fuse_cancel _ _ _ _ _ _ q403 (Oom.L c.q) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q405 := Oom.fuse_both _ _ _ _ _ _ q404 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                         have q406 := Oom.Laws.L_leRow _ _ (Oom.eq_le q2 _ (@Eq.refl ℕ (c.p ^ shield 128)))
                                                         have q407 := Oom.fuse_right _ _ _ _ _ _ q3 q4 (Int.ofNat 128) (Int.negSucc 127) rfl
                                                         let q408 := Oom.L (c.p ^ shield 128)
                                                         have q409 := Oom.fuse_left _ _ _ _ _ _ q407 q408 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                         have q410 := Oom.fuse_cancel _ _ _ _ _ _ q409 q395 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                         have q411 := Oom.fuse_both _ _ _ _ _ _ q410 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q412 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.p ^ shield 128)) _ (shield_eq 128) (@Eq.refl Bool true)
                                                         have q413 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 128)
                                                         have q414 := Oom.fuse_right _ _ _ _ _ _ q413 q4 (Int.ofNat 128) (Int.negSucc 0) rfl
                                                         let q415 := Oom.L c.p
                                                         have q416 := Oom.fuse_left _ _ _ _ _ _ q414 q415 (Int.ofNat 128) (Int.ofNat 1) rfl
                                                         have q417 := Oom.fuse_cancel _ _ _ _ _ _ q416 q408 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                         have q418 := Oom.fuse_both _ _ _ _ _ _ q417 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                         have q419 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.p_eq c))
                                                         have q420 := Oom.fuse_right _ _ _ _ _ _ q3 q4 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                         let q421 := Oom.L (2 ^ c.dp)
                                                         have q422 := Oom.fuse_left _ _ _ _ _ _ q420 q421 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                         have q423 := Oom.fuse_cancel _ _ _ _ _ _ q422 q415 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                         have q424 := Oom.fuse_both _ _ _ _ _ _ q423 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q425 := Oom.fuse_cancel _ _ _ _ _ _ q13 q4 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                         have q426 := Oom.fuse_cancel _ _ _ _ _ _ q425 q421 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                         have q427 := Oom.fuse_both _ _ _ _ _ _ q426 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                         have q428 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q421 (Oom.dot (Int.ofNat 1) q4 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ
                                                           (2 ^ c.dp)))
                                                         have q429 := Oom.fuse_pos _ _ _ _ _ _ q427 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q428
                                                         have q430 := Oom.fuse_neg _ _ _ _ _ _ q424 rfl rfl rfl false false q429
                                                         have q431 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q415 (Oom.dot (Int.ofNat 1) q421 Oom.dotZ)))) _ q419 q430
                                                         have q432 := Oom.fuse_cancel _ _ _ _ _ _ q425 q415 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                         have q433 := Oom.fuse_both _ _ _ _ _ _ q432 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                         have q434 := Oom.fuse_pos _ _ _ _ _ _ q433 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q431)
                                                         have q435 := Oom.fuse_neg _ _ _ _ _ _ q418 rfl rfl rfl false false q434
                                                         have q436 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 128) (Int.ofNat 128000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                         have q437 := Oom.fuse_cancel _ _ _ _ _ _ q436 q4 (Int.negSucc 127) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q438 := @Eq.refl ℤ (Int.negSucc 128000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                         have q439 := Oom.fuse_both _ _ _ _ _ _ q437 Oom.dotU (Int.negSucc 0)
                                                           (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q438
                                                         have q440 := Oom.fuse_pos _ _ _ _ _ _ q439 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q282
                                                         have q441 := Oom.fuse_cancel _ _ _ _ _ _ q407 q408 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                         have q442 := Oom.fuse_both _ _ _ _ _ _ q441 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                         have q443 := Oom.fuse_neg _ _ _ _ _ _ q442 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q440
                                                         let q444 := Oom.dot (Int.negSucc 0) q408 Oom.dotZ
                                                         have q445 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q408 (Oom.dot (Int.ofNat 128) q415 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                           (Int.negSucc 0) Oom.dotU q444)) _ q412 q435 q443
                                                         have q446 := Oom.fuse_cancel _ _ _ _ _ _ q13 q4 (Int.negSucc 127) (Int.ofNat 128) rfl
                                                         have q447 := Oom.fuse_cancel _ _ _ _ _ _ q446 q408 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                         have q448 := Oom.fuse_both _ _ _ _ _ _ q447 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                         have q449 := Oom.fuse_pos _ _ _ _ _ _ q448 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q445)
                                                         have q450 := Oom.fuse_neg _ _ _ _ _ _ q411 rfl rfl rfl false false q449
                                                         have q451 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q395 (Oom.dot (Int.ofNat 1) q408 Oom.dotZ)))) _ q406 q450
                                                         have q452 := Oom.fuse_cancel _ _ _ _ _ _ q446 q395 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                         have q453 := Oom.fuse_both _ _ _ _ _ _ q452 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                         have q454 := Oom.fuse_pos _ _ _ _ _ _ q453 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q451)
                                                         let q456 := Oom.L (c.H / c.p ^ 20)
                                                         have q458 := fun (q455 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.q) (Oom.dot (Int.negSucc 0) q456 Oom.dotZ)))) => Oom.Laws.L_leRow _ _
                                                           (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.q_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q456 _ _ _ rfl) q455)
                                                         have q459 := Oom.fuse_right _ _ _ _ _ _ q34 q6 (Int.negSucc 9) (Int.ofNat 10) rfl
                                                         have q460 := Oom.fuse_left _ _ _ _ _ _ q459 q456 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                         have q461 := Oom.fuse_cancel _ _ _ _ _ _ q460 (Oom.L c.q) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q462 := Oom.fuse_both _ _ _ _ _ _ q461 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q463 := Oom.Laws.L_div_exact _ _ _ rfl q391 (Binary.pow 20 q392)
                                                         let q464 := Oom.L (c.p ^ 20)
                                                         have q465 := Oom.fuse_left _ _ _ _ _ _ q34 q464 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                         have q466 := Oom.fuse_right _ _ _ _ _ _ q465 q6 (Int.negSucc 9) (Int.ofNat 10) rfl
                                                         have q467 := Oom.fuse_left _ _ _ _ _ _ q466 (Oom.L c.H) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                         have q468 := Oom.fuse_cancel _ _ _ _ _ _ q467 q456 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q469 := Oom.fuse_both _ _ _ _ _ _ q468 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                         have q470 := Oom.fuse_left _ _ _ _ _ _ q13 q4 (Int.negSucc 19) (Int.negSucc 19) rfl
                                                         have q471 := Oom.fuse_left _ _ _ _ _ _ q470 q464 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                         have q472 := Oom.fuse_cancel _ _ _ _ _ _ q471 q6 (Int.ofNat 10) (Int.negSucc 9) rfl
                                                         have q473 := Oom.fuse_cancel _ _ _ _ _ _ q472 (Oom.L c.H) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q474 := Oom.fuse_both _ _ _ _ _ _ q473 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                         have q475 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.p ^ 20)) _ (@Eq.refl ℕ 20) (@Eq.refl Bool true)
                                                         have q476 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 20)
                                                         have q477 := Oom.fuse_right _ _ _ _ _ _ q476 q4 (Int.ofNat 20) (Int.negSucc 0) rfl
                                                         have q478 := Oom.fuse_left _ _ _ _ _ _ q477 q415 (Int.ofNat 20) (Int.ofNat 1) rfl
                                                         have q479 := Oom.fuse_cancel _ _ _ _ _ _ q478 q464 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                         have q480 := Oom.fuse_both _ _ _ _ _ _ q479 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                         have q481 := Oom.fuse_neg _ _ _ _ _ _ q480 rfl rfl rfl false false q434
                                                         have q482 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 20) (Int.ofNat 20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                         have q483 := Oom.fuse_cancel _ _ _ _ _ _ q482 q4 (Int.negSucc 19) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q484 := @Eq.refl ℤ (Int.negSucc 20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                         have q485 := Oom.fuse_both _ _ _ _ _ _ q483 Oom.dotU (Int.negSucc 0)
                                                           (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q484
                                                         have q486 := Oom.fuse_pos _ _ _ _ _ _ q485 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q282
                                                         have q487 := Oom.fuse_cancel _ _ _ _ _ _ q34 q464 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                         have q488 := Oom.fuse_both _ _ _ _ _ _ q487 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                         have q489 := Oom.fuse_neg _ _ _ _ _ _ q488 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q486
                                                         let q490 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q464 Oom.dotZ)
                                                         have q491 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q464 (Oom.dot (Int.ofNat 20) q415 Oom.dotZ))))
                                                           (Oom.Miss false q490) _ q475 q481 q489
                                                         have q492 := Oom.fuse_cancel _ _ _ _ _ _ q40 q464 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                         have q493 := Oom.fuse_both _ _ _ _ _ _ q492 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                         have q494 := Oom.fuse_pos _ _ _ _ _ _ q493 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q491)
                                                         let q496 := Oom.L (2 ^ c.dH)
                                                         have q498 := fun (q495 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.H) (Oom.dot (Int.negSucc 0) q496 Oom.dotZ)))) => Oom.Laws.L_leRow _ _
                                                           (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.H_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q496 _ _ _ rfl) q495)
                                                         have q499 := Oom.fuse_right _ _ _ _ _ _ q3 q6 (Int.negSucc 9) (Int.ofNat 10) rfl
                                                         have q500 := Oom.fuse_left _ _ _ _ _ _ q499 q496 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                         have q501 := Oom.fuse_cancel _ _ _ _ _ _ q500 (Oom.L c.H) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                         have q502 := Oom.fuse_both _ _ _ _ _ _ q501 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q505 := fun (q503 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q109 (Oom.dot (Int.negSucc 0) q125 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Oom.eq_le _ _
                                                           (Oom.eq_bwd _ _ (Scale.dH_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q125 q109 _ _ rfl) q503)
                                                         have q506 := Oom.fuse_cancel _ _ _ _ _ _ q13 q6 (Int.ofNat 10) (Int.negSucc 9) rfl
                                                         have q507 := Oom.fuse_cancel _ _ _ _ _ _ q506 q125 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                         have q508 := Oom.fuse_both _ _ _ _ _ _ q507 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                         have q509 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ (10 * c.dJ)) _ (@Eq.refl ℕ 10)
                                                         have q510 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q125 (Oom.dot (Int.negSucc 9) q6 Oom.dotZ))) q509
                                                         have q511 := Oom.fuse_pos _ _ _ _ _ _ q508 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q510
                                                         have q512 := Oom.fuse_left _ _ _ _ _ _ q499 q125 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                         have q513 := Oom.fuse_cancel _ _ _ _ _ _ q512 q109 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                         have q514 := Oom.fuse_both _ _ _ _ _ _ q513 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q515 := Oom.fuse_neg _ _ _ _ _ _ q514 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q511
                                                         have q516 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q505 q515)
                                                         have q517 := Oom.fuse_cancel _ _ _ _ _ _ q506 q109 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                         have q518 := Oom.fuse_both _ _ _ _ _ _ q517 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                         have q519 := Oom.fuse_pos _ _ _ _ _ _ q518 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q516
                                                         have q520 := Oom.fuse_left _ _ _ _ _ _ q499 q109 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                         have q521 := Oom.fuse_cancel _ _ _ _ _ _ q520 q496 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                         have q522 := Oom.fuse_both _ _ _ _ _ _ q521 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q523 := Oom.fuse_neg _ _ _ _ _ _ q522 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q519
                                                         have q524 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q496 (Oom.dot (Int.negSucc 0) q109 Oom.dotZ)))) _ (Oom.Laws.L_powTwo_lo _ _
                                                           (@Eq.refl ℕ (2 ^ c.dH))) q523
                                                         have q525 := Oom.fuse_cancel _ _ _ _ _ _ q506 q496 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                         have q526 := Oom.fuse_both _ _ _ _ _ _ q525 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                         have q527 := Oom.fuse_pos _ _ _ _ _ _ q526 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q524)
                                                         have q528 := Oom.fuse_neg _ _ _ _ _ _ q502 rfl rfl rfl false false q527
                                                         have q529 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q498 q528)
                                                         have q530 := Oom.fuse_pos _ _ _ _ _ _ q474 rfl rfl rfl true _ q494 q529
                                                         have q531 := Oom.fuse_neg _ _ _ _ _ _ q469 rfl rfl rfl false false q530
                                                         have q532 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.p ^ 20)) _ (@Eq.refl ℕ 20) (@Eq.refl Bool true)
                                                         have q533 := Oom.fuse_right _ _ _ _ _ _ q476 q4 (Int.negSucc 19) (Int.ofNat 1) rfl
                                                         have q534 := Oom.fuse_left _ _ _ _ _ _ q533 q415 (Int.negSucc 19) (Int.negSucc 0) rfl
                                                         have q535 := Oom.fuse_cancel _ _ _ _ _ _ q534 q464 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                         have q536 := Oom.fuse_both _ _ _ _ _ _ q535 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q539 := fun (q537 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q415 (Oom.dot (Int.negSucc 0) q421 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                                                           (Oom.eq_bwd _ _ (Scale.p_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q421 q415 _ _ rfl) q537)
                                                         have q540 := Oom.fuse_right _ _ _ _ _ _ q3 q4 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                         have q541 := Oom.fuse_left _ _ _ _ _ _ q540 q421 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                         have q542 := Oom.fuse_cancel _ _ _ _ _ _ q541 q415 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                         have q543 := Oom.fuse_both _ _ _ _ _ _ q542 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q544 := Oom.fuse_cancel _ _ _ _ _ _ q13 q4 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                         have q545 := Oom.fuse_cancel _ _ _ _ _ _ q544 q421 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                         have q546 := Oom.fuse_both _ _ _ _ _ _ q545 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                         have q547 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q421 (Oom.dot (Int.negSucc 0) q4 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ
                                                           (2 ^ c.dp)))
                                                         have q548 := Oom.fuse_pos _ _ _ _ _ _ q546 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q547
                                                         have q549 := Oom.fuse_neg _ _ _ _ _ _ q543 rfl rfl rfl false false q548
                                                         have q550 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q539 q549)
                                                         have q551 := Oom.fuse_cancel _ _ _ _ _ _ q544 q415 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                         have q552 := Oom.fuse_both _ _ _ _ _ _ q551 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                         have q553 := Oom.fuse_pos _ _ _ _ _ _ q552 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q550
                                                         have q554 := Oom.fuse_neg _ _ _ _ _ _ q536 rfl rfl rfl false false q553
                                                         have q555 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q464 (Oom.dot (Int.negSucc 19) q415 Oom.dotZ)))) _ q532 q554
                                                         have q556 := Oom.fuse_right _ _ _ _ _ _ q13 q4 (Int.negSucc 19) (Int.negSucc 19) rfl
                                                         have q557 := Oom.fuse_cancel _ _ _ _ _ _ q556 q464 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                         have q558 := Oom.fuse_both _ _ _ _ _ _ q557 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                         have q559 := Oom.fuse_pos _ _ _ _ _ _ q485 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q282
                                                         have q560 := Oom.fuse_pos _ _ _ _ _ _ q558 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q559 (Oom.FM.Forward.toHolds _ _ q555)
                                                         have q561 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q456 (Oom.dot (Int.negSucc 9) q6 (Oom.dot
                                                           (Int.ofNat 20) q4 Oom.dotZ))))) _ q560
                                                         have q562 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q456 (Oom.dot (Int.negSucc 0) (Oom.L c.H) (Oom.dot
                                                           (Int.ofNat 1) q464 Oom.dotZ))))) (Oom.Miss false q490) _ q463 q531 q561
                                                         have q563 := Oom.fuse_cancel _ _ _ _ _ _ q40 q6 (Int.ofNat 10) (Int.negSucc 9) rfl
                                                         have q564 := Oom.fuse_cancel _ _ _ _ _ _ q563 q456 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                         have q565 := Oom.fuse_both _ _ _ _ _ _ q564 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q566 := Oom.fuse_pos _ _ _ _ _ _ q565 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q562)
                                                         have q567 := Oom.fuse_neg _ _ _ _ _ _ q462 rfl rfl rfl false false q566
                                                         have q568 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q458 q567)
                                                         have q569 := Oom.fuse_pos _ _ _ _ _ _ q405 rfl rfl rfl true _ q454 q568
                                                         have q570 := Oom.fuse_neg _ _ _ _ _ _ q400 rfl rfl rfl false false q569
                                                         have q573 := fun (q571 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q395 q444))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ q2 (@Eq.refl ℕ (c.p ^ shield 128)))
                                                           (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q408 q395 _ q444 rfl) q571)
                                                         have q574 := Oom.fuse_right _ _ _ _ _ _ q3 q4 (Int.negSucc 127) (Int.ofNat 128) rfl
                                                         have q575 := Oom.fuse_left _ _ _ _ _ _ q574 q408 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                         have q576 := Oom.fuse_cancel _ _ _ _ _ _ q575 q395 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                         have q577 := Oom.fuse_both _ _ _ _ _ _ q576 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q578 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.p ^ shield 128)) _ (shield_eq 128) (@Eq.refl Bool true)
                                                         have q579 := Oom.fuse_right _ _ _ _ _ _ q413 q4 (Int.negSucc 127) (Int.ofNat 1) rfl
                                                         have q580 := Oom.fuse_left _ _ _ _ _ _ q579 q415 (Int.negSucc 127) (Int.negSucc 0) rfl
                                                         have q581 := Oom.fuse_cancel _ _ _ _ _ _ q580 q408 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                         have q582 := Oom.fuse_both _ _ _ _ _ _ q581 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q583 := Oom.fuse_neg _ _ _ _ _ _ q582 rfl rfl rfl false false q553
                                                         have q584 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q408 (Oom.dot (Int.negSucc 127) q415 Oom.dotZ)))) _ q578 q583
                                                         have q585 := Oom.fuse_cancel _ _ _ _ _ _ q13 q4 (Int.ofNat 128) (Int.negSucc 127) rfl
                                                         have q586 := Oom.fuse_cancel _ _ _ _ _ _ q585 q408 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                         have q587 := Oom.fuse_both _ _ _ _ _ _ q586 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                         have q588 := Oom.fuse_pos _ _ _ _ _ _ q587 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q584)
                                                         have q589 := Oom.fuse_neg _ _ _ _ _ _ q577 rfl rfl rfl false false q588
                                                         have q590 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q573 q589)
                                                         have q591 := Oom.fuse_right _ _ _ _ _ _ q13 q4 (Int.negSucc 127) (Int.negSucc 127) rfl
                                                         have q592 := Oom.fuse_cancel _ _ _ _ _ _ q591 q395 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                         have q593 := Oom.fuse_both _ _ _ _ _ _ q592 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                         have q594 := Oom.fuse_pos _ _ _ _ _ _ q439 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q282
                                                         have q595 := Oom.fuse_pos _ _ _ _ _ _ q593 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q594 q590
                                                         have q596 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q378 (Oom.dot (Int.negSucc 9) q6 (Oom.dot
                                                           (Int.ofNat 148) q4 Oom.dotZ))))) _ q595
                                                         have q597 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q378 (Oom.dot (Int.negSucc 0) (Oom.L c.q) (Oom.dot
                                                           (Int.ofNat 1) q395 Oom.dotZ))))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q395 Oom.dotZ))) _ (Oom.Laws.L_div_exact _ _ _ rfl q393 q394) q570 q596
                                                         have q598 := Oom.fuse_pos _ _ _ _ _ _ q389 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q597)
                                                         have q599 := Oom.fuse_neg _ _ _ _ _ _ q385 rfl rfl rfl true true q598
                                                         have q603 := fun (q1 : Nat.lt (c.q / q2) (Nat.card (Vec f.n × Vec (lo c)))) => have q380 := (fun (q377 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q10
                                                           (Oom.dot (Int.negSucc 0) q378 Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q378 q10 _ _ rfl) q377) :);
                                                           have q600 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q380 q599) :); have q601 := (Oom.fuse_pos _ _ _ _ _ _ q376 rfl rfl rfl false _ q287 q600 :);
                                                           (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q10 (Oom.dot (Int.ofNat 1) q8 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _
                                                              (@Nat.card_prod _ _))) q371 q601 :)
                                                         exact Nat.le_of_not_gt q603))

set_option maxHeartbeats 4000000 in
lemma place {B : Type} [Finite B] (n) (room : n < c.p)
    (small : Nat.card B ≤ c.E / c.H * c.p ^ 4) :
    ∃ p : Placement c B, p.start = floorAt c n :=
  placement _ (by (set_option backward.isDefEq.respectTransparency false in
                   let q2 := floorAt c n + strip c
                   have q3 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                   let q4 := Oom.V c.R
                   have q5 := Oom.fuse_right _ _ _ _ _ _ q3 q4 (Int.ofNat 2000) (Int.ofNat 2000) rfl
                   let q6 := Oom.V c.dT
                   have q7 := Oom.fuse_right _ _ _ _ _ _ q5 q6 (Int.negSucc 1) (Int.negSucc 1) rfl
                   let q8 := Oom.L (floorAt c n)
                   have q9 := Oom.fuse_left _ _ _ _ _ _ q7 q8 (Int.ofNat 1) (Int.ofNat 1) rfl
                   let q10 := Oom.L q2
                   have q11 := Oom.fuse_cancel _ _ _ _ _ _ q9 q10 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q12 := Oom.fuse_both _ _ _ _ _ _ q11 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                   have q13 := Oom.fuse_left _ _ _ _ _ _ q3 q4 (Int.ofNat 2000) (Int.ofNat 2000) rfl
                   let q14 := Oom.V c.dp
                   have q15 := Oom.fuse_right _ _ _ _ _ _ q13 q14 (Int.negSucc 12) (Int.negSucc 12) rfl
                   have q16 := Oom.fuse_cancel _ _ _ _ _ _ q15 q6 (Int.negSucc 1) (Int.ofNat 2) rfl
                   have q17 := Oom.fuse_right _ _ _ _ _ _ q16 (Oom.L n) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                   have q18 := Oom.fuse_cancel _ _ _ _ _ _ q17 q8 (Int.ofNat 1) (Int.negSucc 0) rfl
                   have q19 := Oom.fuse_both _ _ _ _ _ _ q18 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                   have q20 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 12) (Int.ofNat 1)
                   have q21 := Oom.fuse_both _ _ _ _ _ _ q20 q4 (Int.ofNat 2000) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 11999999999999999999999999999999999999999999999999997999) rfl
                   have q22 := Oom.fuse_cancel _ _ _ _ _ _ q21 q14 (Int.negSucc 11) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q23 := Oom.fuse_both _ _ _ _ _ _ q22 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                   let q25 := Oom.V (shield 1000000000000000000 * c.R0)
                   have q27 := fun (q24 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q4 (Oom.dot (Int.negSucc 0) q25 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R_lower c) (@Oom.Order.restore _ _ _ _
                     (@Oom.Order.step _ _ q25 q4 _ _ rfl) q24)
                   have q28 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                   have q29 := Oom.fuse_left _ _ _ _ _ _ q28 q25 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q30 := Oom.fuse_cancel _ _ _ _ _ _ q29 q4 (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q31 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                   have q32 := Oom.fuse_both _ _ _ _ _ _ q30 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q31
                   have q33 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                   have q34 := Oom.fuse_left _ _ _ _ _ _ q33 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                   have q35 := Oom.fuse_cancel _ _ _ _ _ _ q34 q25 (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q36 := Oom.fuse_both _ _ _ _ _ _ q35 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q31
                   have q37 := Oom.fuse_cancel _ _ _ _ _ _ q3 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q38 := Oom.fuse_both _ _ _ _ _ _ q37 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                   let q40 := Oom.V (shield 1000000000000000000 * c.M)
                   have q42 := fun (q39 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) q40 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R0_lower c) (@Oom.Order.restore _ _ _ _
                     (@Oom.Order.step _ _ q40 _ _ _ rfl) q39)
                   have q43 := Oom.fuse_cancel _ _ _ _ _ _ q3 (Oom.V c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q44 := Oom.fuse_both _ _ _ _ _ _ q43 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                   have q47 := fun (q45 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.M) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.M_lower c)
                     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q45)
                   have q48 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                   have q49 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q48)
                   have q50 := Oom.fuse_cancel _ _ _ _ _ _ q3 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q51 := Oom.fuse_both _ _ _ _ _ _ q50 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                   have q52 := Oom.fuse_pos _ _ _ _ _ _ q51 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q49
                   have q53 := Oom.fuse_left _ _ _ _ _ _ q28 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q54 := Oom.fuse_cancel _ _ _ _ _ _ q53 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q55 := Oom.fuse_both _ _ _ _ _ _ q54 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
                   have q56 := Oom.fuse_neg _ _ _ _ _ _ q55 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q52
                   have q57 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q47 q56)
                   have q58 := Oom.fuse_pos _ _ _ _ _ _ q44 rfl rfl rfl true _ Oom.miss_zero q57
                   have q59 := Oom.fuse_left _ _ _ _ _ _ q33 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                   have q60 := Oom.fuse_cancel _ _ _ _ _ _ q59 q40 (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q61 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000)
                   have q62 := Oom.fuse_both _ _ _ _ _ _ q60 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) q61
                   have q63 := Oom.fuse_neg _ _ _ _ _ _ q62 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q58
                   have q64 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q40 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.M) Oom.dotZ)))) _
                     (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q63
                   have q65 := Oom.fuse_cancel _ _ _ _ _ _ q3 q40 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q66 := Oom.fuse_both _ _ _ _ _ _ q65 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                   have q67 := Oom.fuse_pos _ _ _ _ _ _ q66 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q64)
                   have q68 := Oom.fuse_left _ _ _ _ _ _ q28 q40 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q69 := Oom.fuse_cancel _ _ _ _ _ _ q68 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q70 := Oom.fuse_both _ _ _ _ _ _ q69 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q61
                   have q71 := Oom.fuse_neg _ _ _ _ _ _ q70 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q67
                   have q72 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q42 q71)
                   have q73 := Oom.fuse_pos _ _ _ _ _ _ q38 rfl rfl rfl true _ Oom.miss_zero q72
                   have q74 := Oom.fuse_neg _ _ _ _ _ _ q36 rfl rfl rfl false false q73
                   have q75 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q25 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R0) Oom.dotZ)))) _
                     (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q74
                   have q76 := Oom.fuse_cancel _ _ _ _ _ _ q3 q25 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q77 := Oom.fuse_both _ _ _ _ _ _ q76 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                   have q78 := Oom.fuse_pos _ _ _ _ _ _ q77 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q75)
                   have q79 := Oom.fuse_neg _ _ _ _ _ _ q32 rfl rfl rfl false false q78
                   have q80 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q27 q79)
                   have q81 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 11999999999999999999999999999999999999999999999999998000)
                     (Int.ofNat 11999999999999999999999999999999999999999999999999997999999999999999999999999999999999999999999999999999999999)
                   have q82 := Oom.fuse_cancel _ _ _ _ _ _ q81 q4 (Int.negSucc 11999999999999999999999999999999999999999999999999997999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q83 := @Eq.refl ℤ (Int.negSucc 11999999999999999999999999999999999999999999999999997999999999999999999999999999999999999999999999999999999998)
                   have q84 := Oom.fuse_both _ _ _ _ _ _ q82 Oom.dotU (Int.ofNat 1) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q83
                   have q85 := Oom.fuse_pos _ _ _ _ _ _ q84 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q80
                   let q87 := Oom.V (shield 1000000000000000000 * c.S)
                   have q89 := fun (q86 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q14 (Oom.dot (Int.negSucc 0) q87 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dp_lower c) (@Oom.Order.restore _ _ _ _
                     (@Oom.Order.step _ _ q87 q14 _ _ rfl) q86)
                   have q90 := Oom.fuse_right _ _ _ _ _ _ q28 q4 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) rfl
                   have q91 := Oom.fuse_left _ _ _ _ _ _ q90 q87 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                   have q92 := Oom.fuse_cancel _ _ _ _ _ _ q91 q14 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q93 := Oom.fuse_both _ _ _ _ _ _ q92 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q94 := Oom.fuse_right _ _ _ _ _ _ q33 q4 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                   have q95 := Oom.fuse_left _ _ _ _ _ _ q94 (Oom.V c.S) (Int.negSucc 999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
                   have q96 := Oom.fuse_cancel _ _ _ _ _ _ q95 q87 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q97 := Oom.fuse_both _ _ _ _ _ _ q96 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   let q99 := Oom.V (shield 1000000000000000000 * c.dS)
                   have q101 := fun (q98 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.S) (Oom.dot (Int.negSucc 0) q99 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.S_lower c) (@Oom.Order.restore _ _ _ _
                     (@Oom.Order.step _ _ q99 _ _ _ rfl) q98)
                   have q102 := Oom.fuse_right _ _ _ _ _ _ q28 q4 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                   have q103 := Oom.fuse_left _ _ _ _ _ _ q102 q99 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q104 := Oom.fuse_cancel _ _ _ _ _ _ q103 (Oom.V c.S) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q105 := Oom.fuse_both _ _ _ _ _ _ q104 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q106 := Oom.fuse_right _ _ _ _ _ _ q33 q4 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
                   have q107 := Oom.fuse_left _ _ _ _ _ _ q106 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                   have q108 := Oom.fuse_cancel _ _ _ _ _ _ q107 q99 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q109 := Oom.fuse_both _ _ _ _ _ _ q108 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   let q111 := Oom.V (shield 1000000000000000000 * c.R)
                   have q113 := fun (q110 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) q111 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dS_lower c) (@Oom.Order.restore _ _ _ _
                     (@Oom.Order.step _ _ q111 _ _ _ rfl) q110)
                   have q114 := Oom.fuse_right _ _ _ _ _ _ q28 q4 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                   have q115 := Oom.fuse_left _ _ _ _ _ _ q114 q111 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q116 := Oom.fuse_cancel _ _ _ _ _ _ q115 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q117 := Oom.fuse_both _ _ _ _ _ _ q116 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q118 := Oom.fuse_cancel _ _ _ _ _ _ q3 q4 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                   have q119 := Oom.fuse_cancel _ _ _ _ _ _ q118 q111 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q120 := Oom.fuse_both _ _ _ _ _ _ q119 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q121 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q111 (Oom.dot (Int.negSucc 999999999999999999) q4 Oom.dotZ))) (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
                     (shield_eq 1000000000000000000))
                   have q122 := Oom.fuse_pos _ _ _ _ _ _ q120 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q121
                   have q123 := Oom.fuse_neg _ _ _ _ _ _ q117 rfl rfl rfl false false q122
                   have q124 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q113 q123)
                   have q125 := Oom.fuse_cancel _ _ _ _ _ _ q118 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q126 := Oom.fuse_both _ _ _ _ _ _ q125 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q127 := Oom.fuse_pos _ _ _ _ _ _ q126 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q124
                   have q128 := Oom.fuse_neg _ _ _ _ _ _ q109 rfl rfl rfl false false q127
                   have q129 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q99 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dS) Oom.dotZ)))) _
                     (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q128
                   have q130 := Oom.fuse_cancel _ _ _ _ _ _ q3 q4 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
                   have q131 := Oom.fuse_cancel _ _ _ _ _ _ q130 q99 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q132 := Oom.fuse_both _ _ _ _ _ _ q131 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q133 := Oom.fuse_pos _ _ _ _ _ _ q132 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q129)
                   have q134 := Oom.fuse_neg _ _ _ _ _ _ q105 rfl rfl rfl false false q133
                   have q135 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q101 q134)
                   have q136 := Oom.fuse_cancel _ _ _ _ _ _ q130 (Oom.V c.S) (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q137 := Oom.fuse_both _ _ _ _ _ _ q136 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q138 := Oom.fuse_pos _ _ _ _ _ _ q137 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q135
                   have q139 := Oom.fuse_neg _ _ _ _ _ _ q97 rfl rfl rfl false false q138
                   have q140 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q87 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.S) Oom.dotZ)))) _
                     (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q139
                   have q141 := Oom.fuse_cancel _ _ _ _ _ _ q3 q4 (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                   have q142 := Oom.fuse_cancel _ _ _ _ _ _ q141 q87 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q143 := Oom.fuse_both _ _ _ _ _ _ q142 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q144 := Oom.fuse_pos _ _ _ _ _ _ q143 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q140)
                   have q145 := Oom.fuse_neg _ _ _ _ _ _ q93 rfl rfl rfl false false q144
                   have q146 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q89 q145)
                   have q147 := Oom.fuse_pos _ _ _ _ _ _ q23 rfl rfl rfl true _ q85 q146
                   have q148 := Oom.fuse_right _ _ _ _ _ _ q28 q14 (Int.ofNat 1) (Int.negSucc 0) rfl
                   let q149 := Oom.L c.p
                   have q150 := Oom.fuse_left _ _ _ _ _ _ q148 q149 (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q151 := Oom.fuse_cancel _ _ _ _ _ _ q150 (Oom.L n) (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q152 := Oom.fuse_both _ _ _ _ _ _ q151 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q153 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.p_eq c))
                   have q154 := Oom.fuse_cancel _ _ _ _ _ _ q3 q14 (Int.negSucc 0) (Int.ofNat 1) rfl
                   let q155 := Oom.L (2 ^ c.dp)
                   have q156 := Oom.fuse_cancel _ _ _ _ _ _ q154 q155 (Int.ofNat 1) (Int.negSucc 0) rfl
                   have q157 := Oom.fuse_both _ _ _ _ _ _ q156 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                   have q158 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q155 (Oom.dot (Int.ofNat 1) q14 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dp)))
                   have q159 := Oom.fuse_pos _ _ _ _ _ _ q157 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q158
                   have q160 := Oom.fuse_left _ _ _ _ _ _ q148 q155 (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q161 := Oom.fuse_cancel _ _ _ _ _ _ q160 q149 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q162 := Oom.fuse_both _ _ _ _ _ _ q161 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q163 := Oom.fuse_neg _ _ _ _ _ _ q162 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q159
                   have q164 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q149 (Oom.dot (Int.ofNat 1) q155 Oom.dotZ)))) _ q153 q163
                   have q165 := Oom.fuse_cancel _ _ _ _ _ _ q154 q149 (Int.ofNat 1) (Int.negSucc 0) rfl
                   have q166 := Oom.fuse_both _ _ _ _ _ _ q165 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                   have q167 := Oom.fuse_pos _ _ _ _ _ _ q166 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q164)
                   have q168 := Oom.fuse_neg _ _ _ _ _ _ q152 rfl rfl rfl true true q167
                   have q169 := Oom.FM.Forward.lift1 (Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L n) (Oom.dot (Int.ofNat 1) q149 Oom.dotZ)))) _ (And.left (Oom.Laws.L_ltRow _ _ room)) q168
                   have q170 := Oom.fuse_both _ _ _ _ _ _ q13 q14 (Int.negSucc 12) (Int.ofNat 1) (Int.negSucc 11) rfl
                   have q171 := Oom.fuse_cancel _ _ _ _ _ _ q170 (Oom.L n) (Int.ofNat 1) (Int.negSucc 0) rfl
                   have q172 := Oom.fuse_both _ _ _ _ _ _ q171 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                   have q173 := Oom.fuse_pos _ _ _ _ _ _ q172 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q147 (Oom.FM.Forward.toHolds _ _ q169)
                   have q174 := Oom.eq_le (floorAt c n) _ (@Eq.refl ℕ (n * strip c))
                   have q175 := Oom.fuse_right _ _ _ _ _ _ q28 q14 (Int.negSucc 12) (Int.ofNat 13) rfl
                   have q176 := Oom.fuse_right _ _ _ _ _ _ q175 q6 (Int.ofNat 2) (Int.negSucc 1) rfl
                   have q177 := Oom.fuse_right _ _ _ _ _ _ q176 (Oom.L n) (Int.ofNat 1) (Int.negSucc 0) rfl
                   let q178 := Oom.L (n * strip c)
                   have q179 := Oom.fuse_left _ _ _ _ _ _ q177 q178 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                   have q180 := Oom.fuse_cancel _ _ _ _ _ _ q179 q8 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q181 := Oom.fuse_both _ _ _ _ _ _ q180 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                   have q182 := Oom.fuse_cancel _ _ _ _ _ _ q3 q14 (Int.ofNat 13) (Int.negSucc 12) rfl
                   have q183 := Oom.fuse_cancel _ _ _ _ _ _ q182 q6 (Int.negSucc 1) (Int.ofNat 2) rfl
                   have q184 := Oom.fuse_cancel _ _ _ _ _ _ q183 (Oom.L n) (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q185 := Oom.fuse_cancel _ _ _ _ _ _ q184 q178 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q186 := Oom.fuse_both _ _ _ _ _ _ q185 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                   let q188 := Oom.L (strip c)
                   have q190 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (n * strip c))
                   have q192 := fun (q187 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q178 (Oom.dot (Int.ofNat 1) q188 (Oom.dot (Int.ofNat 1) (Oom.L n) Oom.dotZ))))) (q189 : Oom.Miss false (Oom.dot
                     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q178 Oom.dotZ))) => And.left q190 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q178 _ _ _ (@Oom.Order.step _ _ _ q188 _ _ rfl) rfl) q187) q189
                   have q193 := Oom.fuse_cancel _ _ _ _ _ _ q176 (Oom.L n) (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q194 := Oom.fuse_left _ _ _ _ _ _ q193 q188 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                   have q195 := Oom.fuse_cancel _ _ _ _ _ _ q194 q178 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q196 := Oom.fuse_both _ _ _ _ _ _ q195 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   let q198 := c.T ^ 2
                   let q199 := Oom.L (q198 / c.p ^ 13)
                   let q200 := Oom.L (c.p ^ 13)
                   let q201 := Oom.L q198
                   have q204 := fun (q197 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q199 (Oom.dot (Int.negSucc 0) q200 (Oom.dot (Int.ofNat 1) q201 Oom.dotZ))))) (q202 : Oom.Miss false (Oom.dot
                     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q199 Oom.dotZ))) => And.left (@Oom.Laws.L_div_up q198 _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q199 _ _ _
                     (@Oom.Order.step _ _ q201 q200 _ _ rfl) rfl) q197) q202
                   have q205 := Oom.fuse_left _ _ _ _ _ _ q176 q201 (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q206 := Oom.fuse_left _ _ _ _ _ _ q205 q200 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                   have q207 := Oom.fuse_cancel _ _ _ _ _ _ q206 q199 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q208 := Oom.fuse_both _ _ _ _ _ _ q207 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q209 := Oom.fuse_left _ _ _ _ _ _ q182 q6 (Int.negSucc 1) (Int.negSucc 1) rfl
                   have q210 := Oom.fuse_left _ _ _ _ _ _ q209 q201 (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q211 := Oom.fuse_cancel _ _ _ _ _ _ q210 q200 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q212 := Oom.fuse_both _ _ _ _ _ _ q211 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q213 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ q198) _ (@Eq.refl ℕ 2) (@Eq.refl Bool true)
                   have q214 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2)
                   have q215 := Oom.fuse_right _ _ _ _ _ _ q214 q6 (Int.ofNat 2) (Int.negSucc 0) rfl
                   let q216 := Oom.L c.T
                   have q217 := Oom.fuse_left _ _ _ _ _ _ q215 q216 (Int.ofNat 2) (Int.ofNat 1) rfl
                   have q218 := Oom.fuse_cancel _ _ _ _ _ _ q217 q201 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q219 := Oom.fuse_both _ _ _ _ _ _ q218 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                   have q220 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.T_eq c))
                   have q221 := Oom.fuse_right _ _ _ _ _ _ q28 q6 (Int.ofNat 1) (Int.negSucc 0) rfl
                   let q222 := Oom.L (2 ^ c.dT)
                   have q223 := Oom.fuse_left _ _ _ _ _ _ q221 q222 (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q224 := Oom.fuse_cancel _ _ _ _ _ _ q223 q216 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q225 := Oom.fuse_both _ _ _ _ _ _ q224 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q226 := Oom.fuse_cancel _ _ _ _ _ _ q3 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q227 := Oom.fuse_cancel _ _ _ _ _ _ q226 q222 (Int.ofNat 1) (Int.negSucc 0) rfl
                   have q228 := Oom.fuse_both _ _ _ _ _ _ q227 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                   have q229 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q222 (Oom.dot (Int.ofNat 1) q6 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dT)))
                   have q230 := Oom.fuse_pos _ _ _ _ _ _ q228 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q229
                   have q231 := Oom.fuse_neg _ _ _ _ _ _ q225 rfl rfl rfl false false q230
                   have q232 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q216 (Oom.dot (Int.ofNat 1) q222 Oom.dotZ)))) _ q220 q231
                   have q233 := Oom.fuse_cancel _ _ _ _ _ _ q226 q216 (Int.ofNat 1) (Int.negSucc 0) rfl
                   have q234 := Oom.fuse_both _ _ _ _ _ _ q233 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                   have q235 := Oom.fuse_pos _ _ _ _ _ _ q234 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q232)
                   have q236 := Oom.fuse_neg _ _ _ _ _ _ q219 rfl rfl rfl false false q235
                   have q237 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 1)
                   have q238 := Oom.fuse_right _ _ _ _ _ _ q237 q14 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 1999999999999999999999999999999999999) rfl
                   have q239 := Oom.fuse_cancel _ _ _ _ _ _ q238 q6 (Int.negSucc 1) (Int.ofNat 1) rfl
                   have q240 := Oom.fuse_both _ _ _ _ _ _ q239 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                   have q241 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2000000000000000000000000000000000000) (Int.ofNat 1)
                   have q242 := Oom.fuse_right _ _ _ _ _ _ q241 q4 (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                     (Int.negSucc 1999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                   have q243 := Oom.fuse_cancel _ _ _ _ _ _ q242 q14 (Int.negSucc 1999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q244 := Oom.fuse_both _ _ _ _ _ _ q243 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                   have q245 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                     (Int.ofNat 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                   have q246 := Oom.fuse_cancel _ _ _ _ _ _ q245 q4 (Int.negSucc 1999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q247 := @Eq.refl ℤ (Int.negSucc 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                   have q248 := Oom.fuse_both _ _ _ _ _ _ q246 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q247
                   have q249 := Oom.fuse_pos _ _ _ _ _ _ q248 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q80
                   have q250 := Oom.fuse_pos _ _ _ _ _ _ q244 rfl rfl rfl true _ q249 q146
                   let q252 := Oom.V (shield 1000000000000000000 * c.dJ)
                   have q254 := fun (q251 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q6 (Oom.dot (Int.negSucc 0) q252 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dT_lower c) (@Oom.Order.restore _ _ _ _
                     (@Oom.Order.step _ _ q252 q6 _ _ rfl) q251)
                   have q255 := Oom.fuse_right _ _ _ _ _ _ q28 q14 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                   have q256 := Oom.fuse_left _ _ _ _ _ _ q255 q252 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q257 := Oom.fuse_cancel _ _ _ _ _ _ q256 q6 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q258 := Oom.fuse_both _ _ _ _ _ _ q257 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q259 := Oom.fuse_right _ _ _ _ _ _ q33 q14 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
                   have q260 := Oom.fuse_left _ _ _ _ _ _ q259 (Oom.V c.dJ) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                   have q261 := Oom.fuse_cancel _ _ _ _ _ _ q260 q252 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q262 := Oom.fuse_both _ _ _ _ _ _ q261 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   let q264 := Oom.V (shield 1000000000000000000 * c.dp)
                   have q266 := fun (q263 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dJ) (Oom.dot (Int.negSucc 0) q264 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dJ_lower c) (@Oom.Order.restore _ _ _ _
                     (@Oom.Order.step _ _ q264 _ _ _ rfl) q263)
                   have q267 := Oom.fuse_right _ _ _ _ _ _ q28 q14 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                   have q268 := Oom.fuse_left _ _ _ _ _ _ q267 q264 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q269 := Oom.fuse_cancel _ _ _ _ _ _ q268 (Oom.V c.dJ) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q270 := Oom.fuse_both _ _ _ _ _ _ q269 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q271 := Oom.fuse_cancel _ _ _ _ _ _ q3 q14 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                   have q272 := Oom.fuse_cancel _ _ _ _ _ _ q271 q264 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q273 := Oom.fuse_both _ _ _ _ _ _ q272 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q274 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q264 (Oom.dot (Int.negSucc 999999999999999999) q14 Oom.dotZ))) (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
                     (shield_eq 1000000000000000000))
                   have q275 := Oom.fuse_pos _ _ _ _ _ _ q273 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q274
                   have q276 := Oom.fuse_neg _ _ _ _ _ _ q270 rfl rfl rfl false false q275
                   have q277 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q266 q276)
                   have q278 := Oom.fuse_cancel _ _ _ _ _ _ q271 (Oom.V c.dJ) (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q279 := Oom.fuse_both _ _ _ _ _ _ q278 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q280 := Oom.fuse_pos _ _ _ _ _ _ q279 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q277
                   have q281 := Oom.fuse_neg _ _ _ _ _ _ q262 rfl rfl rfl false false q280
                   have q282 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q252 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dJ) Oom.dotZ)))) _
                     (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q281
                   have q283 := Oom.fuse_cancel _ _ _ _ _ _ q3 q14 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
                   have q284 := Oom.fuse_cancel _ _ _ _ _ _ q283 q252 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q285 := Oom.fuse_both _ _ _ _ _ _ q284 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q286 := Oom.fuse_pos _ _ _ _ _ _ q285 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q282)
                   have q287 := Oom.fuse_neg _ _ _ _ _ _ q258 rfl rfl rfl false false q286
                   have q288 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q254 q287)
                   have q289 := Oom.fuse_pos _ _ _ _ _ _ q240 rfl rfl rfl true _ q250 q288
                   have q290 := Oom.fuse_right _ _ _ _ _ _ q28 q6 (Int.ofNat 2) (Int.negSucc 1) rfl
                   have q291 := Oom.fuse_cancel _ _ _ _ _ _ q290 q201 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q292 := Oom.fuse_both _ _ _ _ _ _ q291 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                   have q293 := Oom.fuse_neg _ _ _ _ _ _ q292 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q289
                   let q294 := Oom.dot (Int.negSucc 0) q201 Oom.dotZ
                   have q295 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q201 (Oom.dot (Int.ofNat 2) q216 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                     (Int.negSucc 0) Oom.dotU q294)) _ q213 q236 q293
                   have q296 := Oom.fuse_cancel _ _ _ _ _ _ q3 q6 (Int.negSucc 1) (Int.ofNat 2) rfl
                   have q297 := Oom.fuse_cancel _ _ _ _ _ _ q296 q201 (Int.ofNat 1) (Int.negSucc 0) rfl
                   have q298 := Oom.fuse_both _ _ _ _ _ _ q297 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                   have q299 := Oom.fuse_pos _ _ _ _ _ _ q298 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q295)
                   have q300 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.p ^ 13)) _ (@Eq.refl ℕ 13) (@Eq.refl Bool true)
                   have q301 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 13)
                   have q302 := Oom.fuse_right _ _ _ _ _ _ q301 q14 (Int.negSucc 12) (Int.ofNat 1) rfl
                   have q303 := Oom.fuse_left _ _ _ _ _ _ q302 q149 (Int.negSucc 12) (Int.negSucc 0) rfl
                   have q304 := Oom.fuse_cancel _ _ _ _ _ _ q303 q200 (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q305 := Oom.fuse_both _ _ _ _ _ _ q304 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                   have q308 := fun (q306 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q149 (Oom.dot (Int.negSucc 0) q155 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.p_eq c)))
                     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q155 q149 _ _ rfl) q306)
                   have q309 := Oom.fuse_right _ _ _ _ _ _ q28 q14 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q310 := Oom.fuse_left _ _ _ _ _ _ q309 q155 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q311 := Oom.fuse_cancel _ _ _ _ _ _ q310 q149 (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q312 := Oom.fuse_both _ _ _ _ _ _ q311 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q313 := Oom.fuse_cancel _ _ _ _ _ _ q3 q14 (Int.ofNat 1) (Int.negSucc 0) rfl
                   have q314 := Oom.fuse_cancel _ _ _ _ _ _ q313 q155 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q315 := Oom.fuse_both _ _ _ _ _ _ q314 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                   have q316 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q155 (Oom.dot (Int.negSucc 0) q14 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dp)))
                   have q317 := Oom.fuse_pos _ _ _ _ _ _ q315 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q316
                   have q318 := Oom.fuse_neg _ _ _ _ _ _ q312 rfl rfl rfl false false q317
                   have q319 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q308 q318)
                   have q320 := Oom.fuse_cancel _ _ _ _ _ _ q313 q149 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q321 := Oom.fuse_both _ _ _ _ _ _ q320 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                   have q322 := Oom.fuse_pos _ _ _ _ _ _ q321 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q319
                   have q323 := Oom.fuse_neg _ _ _ _ _ _ q305 rfl rfl rfl false false q322
                   have q324 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q200 (Oom.dot (Int.negSucc 12) q149 Oom.dotZ)))) _ q300 q323
                   have q325 := Oom.fuse_pos _ _ _ _ _ _ q212 rfl rfl rfl true _ q299 (Oom.FM.Forward.toHolds _ _ q324)
                   have q326 := Oom.fuse_neg _ _ _ _ _ _ q208 rfl rfl rfl false false q325
                   have q327 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1999999999999999999999999999999999987) (Int.ofNat 1)
                   have q328 := Oom.fuse_right _ _ _ _ _ _ q327 q4 (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                     (Int.negSucc 1999999999999999999999999999999999986999999999999999999999999999999999999999999999999999999) rfl
                   have q329 := Oom.fuse_cancel _ _ _ _ _ _ q328 q14 (Int.negSucc 1999999999999999999999999999999999986) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q330 := Oom.fuse_both _ _ _ _ _ _ q329 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                   have q331 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1999999999999999999999999999999999987000000000000000000000000000000000000000000000000000000)
                     (Int.ofNat 1999999999999999999999999999999999987000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                   have q332 := Oom.fuse_cancel _ _ _ _ _ _ q331 q4 (Int.negSucc 1999999999999999999999999999999999986999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q333 := @Eq.refl ℤ (Int.negSucc 1999999999999999999999999999999999987000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                   have q334 := Oom.fuse_both _ _ _ _ _ _ q332 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q333
                   have q335 := Oom.fuse_pos _ _ _ _ _ _ q334 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q80
                   have q336 := Oom.fuse_pos _ _ _ _ _ _ q330 rfl rfl rfl true _ q335 q146
                   have q337 := Oom.fuse_both _ _ _ _ _ _ q237 q14 (Int.ofNat 13) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 1999999999999999999999999999999999986) rfl
                   have q338 := Oom.fuse_cancel _ _ _ _ _ _ q337 q6 (Int.negSucc 1) (Int.ofNat 1) rfl
                   have q339 := Oom.fuse_both _ _ _ _ _ _ q338 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                   have q340 := Oom.fuse_pos _ _ _ _ _ _ q339 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q336 q288
                   have q341 := Oom.fuse_cancel _ _ _ _ _ _ q176 q199 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q342 := Oom.fuse_both _ _ _ _ _ _ q341 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                   have q343 := Oom.fuse_neg _ _ _ _ _ _ q342 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q340
                   have q344 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q204 q326 q343)
                   have q345 := Oom.fuse_cancel _ _ _ _ _ _ q183 q199 (Int.ofNat 1) (Int.negSucc 0) rfl
                   have q346 := Oom.fuse_both _ _ _ _ _ _ q345 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q347 := Oom.fuse_pos _ _ _ _ _ _ q346 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q344
                   have q348 := Oom.fuse_left _ _ _ _ _ _ q176 q199 (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q349 := Oom.fuse_cancel _ _ _ _ _ _ q348 q188 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q350 := Oom.fuse_both _ _ _ _ _ _ q349 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q351 := Oom.fuse_neg _ _ _ _ _ _ q350 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q347
                   have q352 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q188 (Oom.dot (Int.ofNat 1) q199 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) q351
                   have q353 := Oom.fuse_cancel _ _ _ _ _ _ q183 q188 (Int.ofNat 1) (Int.negSucc 0) rfl
                   have q354 := Oom.fuse_both _ _ _ _ _ _ q353 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q355 := Oom.fuse_pos _ _ _ _ _ _ q354 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q352)
                   have q356 := Oom.fuse_neg _ _ _ _ _ _ q196 rfl rfl rfl false false q355
                   have q357 := Oom.fuse_left _ _ _ _ _ _ q3 q14 (Int.ofNat 13) (Int.ofNat 13) rfl
                   have q358 := Oom.fuse_left _ _ _ _ _ _ q357 q6 (Int.negSucc 1) (Int.negSucc 1) rfl
                   have q359 := Oom.fuse_cancel _ _ _ _ _ _ q358 (Oom.L n) (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q360 := Oom.fuse_both _ _ _ _ _ _ q359 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q361 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 1999999999999999999999999999999999987)
                   have q362 := Oom.fuse_both _ _ _ _ _ _ q361 q14 (Int.ofNat 13) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 0) rfl
                   have q363 := Oom.fuse_cancel _ _ _ _ _ _ q362 q6 (Int.negSucc 1) (Int.ofNat 1) rfl
                   have q364 := Oom.fuse_both _ _ _ _ _ _ q363 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q365 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                   have q366 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                   have q367 := Oom.fuse_right _ _ _ _ _ _ q365 q4 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q366
                   have q368 := Oom.fuse_cancel _ _ _ _ _ _ q367 q14 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q369 := Oom.fuse_both _ _ _ _ _ _ q368 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q370 := Oom.fuse_pos _ _ _ _ _ _ q369 rfl rfl rfl true _ (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q365 q4 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ q366) (@Eq.refl Bool true)
                     (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg true (Int.negSucc 0) rfl) q80) q146
                   have q371 := Oom.fuse_pos _ _ _ _ _ _ q364 rfl rfl rfl true _ q370 q288
                   have q372 := Oom.fuse_pos _ _ _ _ _ _ q360 rfl rfl rfl true _ q371 (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_base n))
                   have q373 := Oom.fuse_cancel _ _ _ _ _ _ q177 q178 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q374 := Oom.fuse_both _ _ _ _ _ _ q373 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                   have q375 := Oom.fuse_neg _ _ _ _ _ _ q374 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q372
                   have q376 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q192 q356 q375)
                   have q377 := Oom.fuse_pos _ _ _ _ _ _ q186 rfl rfl rfl true _ Oom.miss_zero q376
                   have q378 := Oom.fuse_neg _ _ _ _ _ _ q181 rfl rfl rfl false false q377
                   have q379 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q8 (Oom.dot (Int.ofNat 1) q178 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q174) q378
                   have q380 := Oom.fuse_pos _ _ _ _ _ _ q19 rfl rfl rfl true _ q173 (Oom.FM.Forward.toHolds _ _ q379)
                   let q382 := Oom.L (Scale.innerFill c)
                   have q385 := Oom.fuse_right _ _ _ _ _ _ q28 q4 (Int.ofNat 2000) (Int.negSucc 1999) rfl
                   have q386 := Oom.fuse_right _ _ _ _ _ _ q385 q6 (Int.negSucc 1) (Int.ofNat 2) rfl
                   have q387 := Oom.fuse_left _ _ _ _ _ _ q386 q382 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q388 := Oom.fuse_cancel _ _ _ _ _ _ q387 q10 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q389 := Oom.fuse_both _ _ _ _ _ _ q388 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                   have q390 := Oom.fuse_cancel _ _ _ _ _ _ q3 q4 (Int.negSucc 1999) (Int.ofNat 2000) rfl
                   have q391 := Oom.fuse_cancel _ _ _ _ _ _ q390 q6 (Int.ofNat 2) (Int.negSucc 1) rfl
                   have q392 := Oom.fuse_cancel _ _ _ _ _ _ q391 q382 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q393 := Oom.fuse_both _ _ _ _ _ _ q392 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   let q395 := c.r ^ shield 2000
                   let q396 := Oom.L (q198 / q395)
                   have q398 := fun (q394 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q382 (Oom.dot (Int.negSucc 0) q396 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl) (@Oom.Order.restore _ _ _ _
                     (@Oom.Order.step _ _ q396 q382 _ _ rfl) q394)
                   let q400 := Oom.L q395
                   let q402 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q400 Oom.dotZ)
                   have q403 := Oom.binary_num _ _ (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true)
                   have q404 := Oom.binary_eq _ _ (Scale.T_eq c) (Binary.pow c.dT q403)
                   have q405 := Oom.binary_eq _ _ (Scale.r_eq c) (Binary.pow c.R q403)
                   have q407 := fun (q399 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q396 (Oom.dot (Int.ofNat 1) q400 q294)))) (q401 : Oom.Miss false q402) => Oom.Laws.L_div_exact _ _ _ rfl (Binary.pow 2 q404)
                     (Binary.pow (shield 2000) q405) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q396 _ _ _ (@Oom.Order.step _ _ q201 q400 _ q294 rfl) rfl) q399) q401
                   have q408 := Oom.fuse_left _ _ _ _ _ _ q386 q201 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q409 := Oom.fuse_left _ _ _ _ _ _ q408 q400 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                   have q410 := Oom.fuse_cancel _ _ _ _ _ _ q409 q396 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q411 := Oom.fuse_both _ _ _ _ _ _ q410 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q412 := Oom.fuse_left _ _ _ _ _ _ q390 q6 (Int.ofNat 2) (Int.ofNat 2) rfl
                   have q413 := Oom.fuse_left _ _ _ _ _ _ q412 q201 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q414 := Oom.fuse_cancel _ _ _ _ _ _ q413 q400 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q415 := Oom.fuse_both _ _ _ _ _ _ q414 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q416 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ q198) _ (@Eq.refl ℕ 2) (@Eq.refl Bool true)
                   have q417 := Oom.fuse_right _ _ _ _ _ _ q214 q6 (Int.negSucc 1) (Int.ofNat 1) rfl
                   have q418 := Oom.fuse_left _ _ _ _ _ _ q417 q216 (Int.negSucc 1) (Int.negSucc 0) rfl
                   have q419 := Oom.fuse_cancel _ _ _ _ _ _ q418 q201 (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q420 := Oom.fuse_both _ _ _ _ _ _ q419 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q423 := fun (q421 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q216 (Oom.dot (Int.negSucc 0) q222 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.T_eq c)))
                     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q222 q216 _ _ rfl) q421)
                   have q424 := Oom.fuse_right _ _ _ _ _ _ q28 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q425 := Oom.fuse_left _ _ _ _ _ _ q424 q222 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q426 := Oom.fuse_cancel _ _ _ _ _ _ q425 q216 (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q427 := Oom.fuse_both _ _ _ _ _ _ q426 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q428 := Oom.fuse_cancel _ _ _ _ _ _ q3 q6 (Int.ofNat 1) (Int.negSucc 0) rfl
                   have q429 := Oom.fuse_cancel _ _ _ _ _ _ q428 q222 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q430 := Oom.fuse_both _ _ _ _ _ _ q429 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                   have q431 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q222 (Oom.dot (Int.negSucc 0) q6 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dT)))
                   have q432 := Oom.fuse_pos _ _ _ _ _ _ q430 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q431
                   have q433 := Oom.fuse_neg _ _ _ _ _ _ q427 rfl rfl rfl false false q432
                   have q434 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q423 q433)
                   have q435 := Oom.fuse_cancel _ _ _ _ _ _ q428 q216 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q436 := Oom.fuse_both _ _ _ _ _ _ q435 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                   have q437 := Oom.fuse_pos _ _ _ _ _ _ q436 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q434
                   have q438 := Oom.fuse_neg _ _ _ _ _ _ q420 rfl rfl rfl false false q437
                   have q439 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q201 (Oom.dot (Int.negSucc 1) q216 Oom.dotZ)))) _ q416 q438
                   have q440 := Oom.fuse_cancel _ _ _ _ _ _ q3 q6 (Int.ofNat 2) (Int.negSucc 1) rfl
                   have q441 := Oom.fuse_cancel _ _ _ _ _ _ q440 q201 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q442 := Oom.fuse_both _ _ _ _ _ _ q441 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                   have q443 := Oom.fuse_pos _ _ _ _ _ _ q442 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q439)
                   have q444 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ q395) _ (shield_eq 2000) (@Eq.refl Bool true)
                   have q445 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2000)
                   have q446 := Oom.fuse_right _ _ _ _ _ _ q445 q4 (Int.ofNat 2000) (Int.negSucc 0) rfl
                   let q447 := Oom.L c.r
                   have q448 := Oom.fuse_left _ _ _ _ _ _ q446 q447 (Int.ofNat 2000) (Int.ofNat 1) rfl
                   have q449 := Oom.fuse_cancel _ _ _ _ _ _ q448 q400 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q450 := Oom.fuse_both _ _ _ _ _ _ q449 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                   have q451 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.r_eq c))
                   have q452 := Oom.fuse_right _ _ _ _ _ _ q28 q4 (Int.ofNat 1) (Int.negSucc 0) rfl
                   let q453 := Oom.L (2 ^ c.R)
                   have q454 := Oom.fuse_left _ _ _ _ _ _ q452 q453 (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q455 := Oom.fuse_cancel _ _ _ _ _ _ q454 q447 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q456 := Oom.fuse_both _ _ _ _ _ _ q455 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q457 := Oom.fuse_cancel _ _ _ _ _ _ q3 q4 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q458 := Oom.fuse_cancel _ _ _ _ _ _ q457 q453 (Int.ofNat 1) (Int.negSucc 0) rfl
                   have q459 := Oom.fuse_both _ _ _ _ _ _ q458 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                   have q460 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q453 (Oom.dot (Int.ofNat 1) q4 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.R)))
                   have q461 := Oom.fuse_pos _ _ _ _ _ _ q459 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q460
                   have q462 := Oom.fuse_neg _ _ _ _ _ _ q456 rfl rfl rfl false false q461
                   have q463 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q447 (Oom.dot (Int.ofNat 1) q453 Oom.dotZ)))) _ q451 q462
                   have q464 := Oom.fuse_cancel _ _ _ _ _ _ q457 q447 (Int.ofNat 1) (Int.negSucc 0) rfl
                   have q465 := Oom.fuse_both _ _ _ _ _ _ q464 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                   have q466 := Oom.fuse_pos _ _ _ _ _ _ q465 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q463)
                   have q467 := Oom.fuse_neg _ _ _ _ _ _ q450 rfl rfl rfl false false q466
                   have q468 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2000) (Int.ofNat 2000000000000000000000000000000000000000000000000000000001)
                   have q469 := Oom.fuse_cancel _ _ _ _ _ _ q468 q4 (Int.negSucc 1999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q470 := @Eq.refl ℤ (Int.negSucc 2000000000000000000000000000000000000000000000000000000000)
                   have q471 := Oom.fuse_both _ _ _ _ _ _ q469 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q470
                   have q472 := Oom.fuse_pos _ _ _ _ _ _ q471 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q80
                   have q473 := Oom.fuse_cancel _ _ _ _ _ _ q385 q400 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q474 := Oom.fuse_both _ _ _ _ _ _ q473 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                   have q475 := Oom.fuse_neg _ _ _ _ _ _ q474 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q472
                   have q476 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q400 (Oom.dot (Int.ofNat 2000) q447 Oom.dotZ)))) (Oom.Miss false q402) _ q444 q467 q475
                   have q477 := Oom.fuse_pos _ _ _ _ _ _ q415 rfl rfl rfl true _ q443 (Oom.FM.Forward.toHolds _ _ q476)
                   have q478 := Oom.fuse_neg _ _ _ _ _ _ q411 rfl rfl rfl false false q477
                   have q479 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ q395) _ (shield_eq 2000) (@Eq.refl Bool true)
                   have q480 := Oom.fuse_right _ _ _ _ _ _ q445 q4 (Int.negSucc 1999) (Int.ofNat 1) rfl
                   have q481 := Oom.fuse_left _ _ _ _ _ _ q480 q447 (Int.negSucc 1999) (Int.negSucc 0) rfl
                   have q482 := Oom.fuse_cancel _ _ _ _ _ _ q481 q400 (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q483 := Oom.fuse_both _ _ _ _ _ _ q482 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q486 := fun (q484 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q447 (Oom.dot (Int.negSucc 0) q453 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.r_eq c)))
                     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q453 q447 _ _ rfl) q484)
                   have q487 := Oom.fuse_right _ _ _ _ _ _ q28 q4 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q488 := Oom.fuse_left _ _ _ _ _ _ q487 q453 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q489 := Oom.fuse_cancel _ _ _ _ _ _ q488 q447 (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q490 := Oom.fuse_both _ _ _ _ _ _ q489 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q491 := Oom.fuse_cancel _ _ _ _ _ _ q3 q4 (Int.ofNat 1) (Int.negSucc 0) rfl
                   have q492 := Oom.fuse_cancel _ _ _ _ _ _ q491 q453 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q493 := Oom.fuse_both _ _ _ _ _ _ q492 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                   have q494 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q453 (Oom.dot (Int.negSucc 0) q4 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.R)))
                   have q495 := Oom.fuse_pos _ _ _ _ _ _ q493 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q494
                   have q496 := Oom.fuse_neg _ _ _ _ _ _ q490 rfl rfl rfl false false q495
                   have q497 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q486 q496)
                   have q498 := Oom.fuse_cancel _ _ _ _ _ _ q491 q447 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q499 := Oom.fuse_both _ _ _ _ _ _ q498 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                   have q500 := Oom.fuse_pos _ _ _ _ _ _ q499 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q497
                   have q501 := Oom.fuse_neg _ _ _ _ _ _ q483 rfl rfl rfl false false q500
                   have q502 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q400 (Oom.dot (Int.negSucc 1999) q447 Oom.dotZ)))) _ q479 q501
                   have q503 := Oom.fuse_right _ _ _ _ _ _ q3 q4 (Int.negSucc 1999) (Int.negSucc 1999) rfl
                   have q504 := Oom.fuse_cancel _ _ _ _ _ _ q503 q400 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q505 := Oom.fuse_both _ _ _ _ _ _ q504 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                   have q506 := Oom.fuse_pos _ _ _ _ _ _ q471 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q80
                   have q507 := Oom.fuse_pos _ _ _ _ _ _ q505 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q506 (Oom.FM.Forward.toHolds _ _ q502)
                   have q508 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q396 (Oom.dot (Int.negSucc 1) q6 (Oom.dot (Int.ofNat 2000) q4 Oom.dotZ))))) _ q507
                   have q509 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q407 q478 q508)
                   have q510 := Oom.fuse_cancel _ _ _ _ _ _ q391 q396 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q511 := Oom.fuse_both _ _ _ _ _ _ q510 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q512 := Oom.fuse_pos _ _ _ _ _ _ q511 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q509
                   have q513 := Oom.fuse_left _ _ _ _ _ _ q386 q396 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q514 := Oom.fuse_cancel _ _ _ _ _ _ q513 q382 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q515 := Oom.fuse_both _ _ _ _ _ _ q514 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q516 := Oom.fuse_neg _ _ _ _ _ _ q515 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q512
                   have q517 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q398 q516)
                   have q518 := Oom.fuse_pos _ _ _ _ _ _ q393 rfl rfl rfl true _ Oom.miss_zero q517
                   have q519 := Oom.fuse_neg _ _ _ _ _ _ q389 rfl rfl rfl true true q518
                   have q522 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 13) (Int.ofNat 1)
                   have q523 := Oom.fuse_both _ _ _ _ _ _ q522 q4 (Int.ofNat 2000) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 12999999999999999999999999999999999999999999999999997999) rfl
                   have q524 := Oom.fuse_cancel _ _ _ _ _ _ q523 q14 (Int.negSucc 12) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q525 := Oom.fuse_both _ _ _ _ _ _ q524 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                   have q526 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 12999999999999999999999999999999999999999999999999998000)
                     (Int.ofNat 12999999999999999999999999999999999999999999999999997999999999999999999999999999999999999999999999999999999999)
                   have q527 := Oom.fuse_cancel _ _ _ _ _ _ q526 q4 (Int.negSucc 12999999999999999999999999999999999999999999999999997999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q528 := @Eq.refl ℤ (Int.negSucc 12999999999999999999999999999999999999999999999999997999999999999999999999999999999999999999999999999999999998)
                   have q529 := Oom.fuse_both _ _ _ _ _ _ q527 Oom.dotU (Int.ofNat 1) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q528
                   have q530 := Oom.fuse_pos _ _ _ _ _ _ q529 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q80
                   have q531 := Oom.fuse_pos _ _ _ _ _ _ q525 rfl rfl rfl true _ q530 q146
                   have q532 := Oom.fuse_cancel _ _ _ _ _ _ q16 q188 (Int.ofNat 1) (Int.negSucc 0) rfl
                   have q533 := Oom.fuse_both _ _ _ _ _ _ q532 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                   have q534 := Oom.fuse_pos _ _ _ _ _ _ q533 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q531 (Oom.FM.Forward.toHolds _ _ q352)
                   have q535 := Oom.fuse_left _ _ _ _ _ _ q7 q188 (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q536 := Oom.fuse_cancel _ _ _ _ _ _ q535 q10 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q537 := Oom.fuse_both _ _ _ _ _ _ q536 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                   have q540 := fun (q1 : Nat.lt (Scale.innerFill c) q2) => have q384 := (fun (q381 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q10 (Oom.dot (Int.negSucc 0) q382 Oom.dotZ)))) => And.left
                     (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q382 q10 _ _ rfl) q381) :); have q520 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q384 q519) :);
                     have q521 := (Oom.fuse_pos _ _ _ _ _ _ q12 rfl rfl rfl false _ q380 q520 :); have q538 := (Oom.fuse_pos _ _ _ _ _ _ q537 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q534 q520 :);
                     (And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q2)) q521 q538 :)
                   exact Nat.le_of_not_gt q540)) (by (set_option backward.isDefEq.respectTransparency false in
                                                      have q2 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                      let q3 := Oom.V c.S
                                                      have q4 := Oom.fuse_right _ _ _ _ _ _ q2 q3 (Int.negSucc 3) (Int.ofNat 4) rfl
                                                      let q5 := Oom.V c.dp
                                                      have q6 := Oom.fuse_right _ _ _ _ _ _ q4 q5 (Int.ofNat 10004) (Int.negSucc 10003) rfl
                                                      let q7 := Oom.V c.dJ
                                                      have q8 := Oom.fuse_right _ _ _ _ _ _ q6 q7 (Int.negSucc 9) (Int.ofNat 10) rfl
                                                      let q9 := Oom.V c.dT
                                                      have q10 := Oom.fuse_right _ _ _ _ _ _ q8 q9 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      let q11 := Oom.V c.h
                                                      have q12 := Oom.fuse_right _ _ _ _ _ _ q10 q11 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      let q13 := Oom.L (c.E / c.H * c.p ^ 4)
                                                      have q14 := Oom.fuse_left _ _ _ _ _ _ q12 q13 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q15 := Oom.fuse_cancel _ _ _ _ _ _ q14 (Oom.L (Nat.card B)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q16 := Oom.fuse_both _ _ _ _ _ _ q15 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q17 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                      have q18 := Oom.fuse_cancel _ _ _ _ _ _ q17 q3 (Int.ofNat 4) (Int.negSucc 3) rfl
                                                      have q19 := Oom.fuse_cancel _ _ _ _ _ _ q18 q5 (Int.negSucc 10003) (Int.ofNat 10004) rfl
                                                      have q20 := Oom.fuse_cancel _ _ _ _ _ _ q19 q7 (Int.ofNat 10) (Int.negSucc 9) rfl
                                                      have q21 := Oom.fuse_cancel _ _ _ _ _ _ q20 q9 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q22 := Oom.fuse_cancel _ _ _ _ _ _ q21 q11 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q23 := Oom.fuse_cancel _ _ _ _ _ _ q22 q13 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      have q24 := Oom.fuse_both _ _ _ _ _ _ q23 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      let q26 := Oom.L (c.p ^ 4)
                                                      let q27 := Oom.L (c.E / c.H)
                                                      have q30 := fun (q25 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q13 (Oom.dot (Int.ofNat 1) q26 (Oom.dot (Int.ofNat 1) q27 Oom.dotZ)))))
                                                        (q28 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q13 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _
                                                        (@Oom.Order.ins _ q13 _ _ _ (@Oom.Order.step _ _ q27 q26 _ _ rfl) rfl) q25) q28
                                                      have q31 := Oom.fuse_left _ _ _ _ _ _ q12 q27 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q32 := Oom.fuse_left _ _ _ _ _ _ q31 q26 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                      have q33 := Oom.fuse_cancel _ _ _ _ _ _ q32 q13 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q34 := Oom.fuse_both _ _ _ _ _ _ q33 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q35 := Oom.fuse_left _ _ _ _ _ _ q17 q3 (Int.ofNat 4) (Int.ofNat 4) rfl
                                                      have q36 := Oom.fuse_both _ _ _ _ _ _ q35 q5 (Int.negSucc 10003) (Int.ofNat 4) (Int.negSucc 9999) rfl
                                                      have q37 := Oom.fuse_left _ _ _ _ _ _ q36 q7 (Int.ofNat 10) (Int.ofNat 10) rfl
                                                      have q38 := Oom.fuse_left _ _ _ _ _ _ q37 q9 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                      have q39 := Oom.fuse_left _ _ _ _ _ _ q38 q11 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q40 := Oom.fuse_left _ _ _ _ _ _ q39 q27 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q41 := Oom.fuse_cancel _ _ _ _ _ _ q40 q26 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      have q42 := Oom.fuse_both _ _ _ _ _ _ q41 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q43 := Oom.fuse_cancel _ _ _ _ _ _ q18 q5 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                                                      have q44 := Oom.fuse_cancel _ _ _ _ _ _ q43 q7 (Int.ofNat 10) (Int.negSucc 9) rfl
                                                      have q45 := Oom.fuse_cancel _ _ _ _ _ _ q44 q9 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q46 := Oom.fuse_cancel _ _ _ _ _ _ q45 q11 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q47 := Oom.fuse_cancel _ _ _ _ _ _ q46 q27 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      have q48 := Oom.fuse_both _ _ _ _ _ _ q47 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q49 := And.left (Oom.Laws.L_div_up _ _ _ (@Eq.refl ℕ (c.E / c.H)))
                                                      have q50 := Oom.fuse_right _ _ _ _ _ _ q4 q5 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                                                      have q51 := Oom.fuse_right _ _ _ _ _ _ q50 q7 (Int.negSucc 9) (Int.ofNat 10) rfl
                                                      let q52 := Oom.L c.H
                                                      have q53 := Oom.fuse_left _ _ _ _ _ _ q51 q52 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                      have q54 := Oom.fuse_right _ _ _ _ _ _ q53 q9 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                      have q55 := Oom.fuse_right _ _ _ _ _ _ q54 q11 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      have q56 := Oom.fuse_left _ _ _ _ _ _ q55 (Oom.L c.E) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q57 := Oom.fuse_cancel _ _ _ _ _ _ q56 q27 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q58 := Oom.fuse_both _ _ _ _ _ _ q57 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q59 := Oom.fuse_left _ _ _ _ _ _ q43 q7 (Int.ofNat 10) (Int.ofNat 10) rfl
                                                      have q60 := Oom.fuse_left _ _ _ _ _ _ q59 q52 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                      have q61 := Oom.fuse_cancel _ _ _ _ _ _ q60 q9 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q62 := Oom.fuse_cancel _ _ _ _ _ _ q61 q11 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q63 := Oom.fuse_cancel _ _ _ _ _ _ q62 (Oom.L c.E) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      have q64 := Oom.fuse_both _ _ _ _ _ _ q63 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      let q66 := Oom.L (2 ^ c.dH)
                                                      have q68 := fun (q65 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q52 (Oom.dot (Int.negSucc 0) q66 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                                                        (Oom.eq_bwd _ _ (Scale.H_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q66 q52 _ _ rfl) q65)
                                                      have q69 := Oom.fuse_right _ _ _ _ _ _ q2 q7 (Int.negSucc 9) (Int.ofNat 10) rfl
                                                      have q70 := Oom.fuse_left _ _ _ _ _ _ q69 q66 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q71 := Oom.fuse_cancel _ _ _ _ _ _ q70 q52 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q72 := Oom.fuse_both _ _ _ _ _ _ q71 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      let q74 := Oom.V c.dH
                                                      let q75 := Oom.V (10 * c.dJ)
                                                      have q77 := fun (q73 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q74 (Oom.dot (Int.negSucc 0) q75 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Oom.eq_le _ _
                                                        (Oom.eq_bwd _ _ (Scale.dH_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q75 q74 _ _ rfl) q73)
                                                      have q78 := Oom.fuse_cancel _ _ _ _ _ _ q17 q7 (Int.ofNat 10) (Int.negSucc 9) rfl
                                                      have q79 := Oom.fuse_cancel _ _ _ _ _ _ q78 q75 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q80 := Oom.fuse_both _ _ _ _ _ _ q79 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q81 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ (10 * c.dJ)) _ (@Eq.refl ℕ 10)
                                                      have q82 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q75 (Oom.dot (Int.negSucc 9) q7 Oom.dotZ))) q81
                                                      have q83 := Oom.fuse_pos _ _ _ _ _ _ q80 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q82
                                                      have q84 := Oom.fuse_left _ _ _ _ _ _ q69 q75 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q85 := Oom.fuse_cancel _ _ _ _ _ _ q84 q74 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q86 := Oom.fuse_both _ _ _ _ _ _ q85 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q87 := Oom.fuse_neg _ _ _ _ _ _ q86 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q83
                                                      have q88 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q77 q87)
                                                      have q89 := Oom.fuse_cancel _ _ _ _ _ _ q78 q74 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q90 := Oom.fuse_both _ _ _ _ _ _ q89 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q91 := Oom.fuse_pos _ _ _ _ _ _ q90 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q88
                                                      have q92 := Oom.fuse_left _ _ _ _ _ _ q69 q74 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q93 := Oom.fuse_cancel _ _ _ _ _ _ q92 q66 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q94 := Oom.fuse_both _ _ _ _ _ _ q93 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q95 := Oom.fuse_neg _ _ _ _ _ _ q94 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q91
                                                      have q96 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q66 (Oom.dot (Int.negSucc 0) q74 Oom.dotZ)))) _ (Oom.Laws.L_powTwo_lo _ _
                                                        (@Eq.refl ℕ (2 ^ c.dH))) q95
                                                      have q97 := Oom.fuse_cancel _ _ _ _ _ _ q78 q66 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q98 := Oom.fuse_both _ _ _ _ _ _ q97 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q99 := Oom.fuse_pos _ _ _ _ _ _ q98 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q96)
                                                      have q100 := Oom.fuse_neg _ _ _ _ _ _ q72 rfl rfl rfl false false q99
                                                      have q101 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q68 q100)
                                                      have q102 := Oom.fuse_cancel _ _ _ _ _ _ q78 q52 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q103 := Oom.fuse_both _ _ _ _ _ _ q102 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q104 := Oom.fuse_pos _ _ _ _ _ _ q103 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q101
                                                      have q105 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.E_eq c))
                                                      have q106 := Oom.fuse_right _ _ _ _ _ _ q50 q9 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      have q107 := Oom.fuse_right _ _ _ _ _ _ q106 q11 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                      let q108 := Oom.L (c.T * c.P)
                                                      have q109 := Oom.fuse_left _ _ _ _ _ _ q107 q108 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                      have q110 := Oom.fuse_cancel _ _ _ _ _ _ q109 (Oom.L c.E) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q111 := Oom.fuse_both _ _ _ _ _ _ q110 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q112 := Oom.fuse_cancel _ _ _ _ _ _ q43 q9 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q113 := Oom.fuse_cancel _ _ _ _ _ _ q112 q11 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q114 := Oom.fuse_cancel _ _ _ _ _ _ q113 q108 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q115 := Oom.fuse_both _ _ _ _ _ _ q114 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      let q117 := Oom.L c.P
                                                      let q118 := Oom.L c.T
                                                      have q120 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (c.T * c.P))
                                                      have q122 := fun (q116 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q108 (Oom.dot (Int.ofNat 1) q117 (Oom.dot (Int.ofNat 1) q118 Oom.dotZ)))))
                                                        (q119 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q108 Oom.dotZ))) => And.left q120 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q108 _ _ _
                                                        (@Oom.Order.step _ _ q118 q117 _ _ rfl) rfl) q116) q119
                                                      have q123 := Oom.fuse_left _ _ _ _ _ _ q106 q118 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q124 := Oom.fuse_right _ _ _ _ _ _ q123 q11 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                      have q125 := Oom.fuse_left _ _ _ _ _ _ q124 q117 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                      have q126 := Oom.fuse_cancel _ _ _ _ _ _ q125 q108 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q127 := Oom.fuse_both _ _ _ _ _ _ q126 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q128 := Oom.fuse_left _ _ _ _ _ _ q43 q9 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q129 := Oom.fuse_left _ _ _ _ _ _ q128 q118 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                      have q130 := Oom.fuse_cancel _ _ _ _ _ _ q129 q11 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q131 := Oom.fuse_cancel _ _ _ _ _ _ q130 q117 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q132 := Oom.fuse_both _ _ _ _ _ _ q131 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q133 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.T_eq c))
                                                      have q134 := Oom.fuse_right _ _ _ _ _ _ q2 q9 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      let q135 := Oom.L (2 ^ c.dT)
                                                      have q136 := Oom.fuse_left _ _ _ _ _ _ q134 q135 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q137 := Oom.fuse_cancel _ _ _ _ _ _ q136 q118 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q138 := Oom.fuse_both _ _ _ _ _ _ q137 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q139 := Oom.fuse_cancel _ _ _ _ _ _ q17 q9 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q140 := Oom.fuse_cancel _ _ _ _ _ _ q139 q135 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      have q141 := Oom.fuse_both _ _ _ _ _ _ q140 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q142 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q135 (Oom.dot (Int.ofNat 1) q9 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ
                                                        (2 ^ c.dT)))
                                                      have q143 := Oom.fuse_pos _ _ _ _ _ _ q141 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q142
                                                      have q144 := Oom.fuse_neg _ _ _ _ _ _ q138 rfl rfl rfl false false q143
                                                      have q145 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q118 (Oom.dot (Int.ofNat 1) q135 Oom.dotZ)))) _ q133 q144
                                                      have q146 := Oom.fuse_cancel _ _ _ _ _ _ q139 q118 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      have q147 := Oom.fuse_both _ _ _ _ _ _ q146 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q148 := Oom.fuse_pos _ _ _ _ _ _ q147 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q145)
                                                      have q149 := Oom.fuse_right _ _ _ _ _ _ q50 q11 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      let q150 := 2 ^ c.h
                                                      let q151 := q150 * c.h
                                                      let q152 := Oom.L (q151 / c.s ^ 4)
                                                      have q153 := Oom.fuse_left _ _ _ _ _ _ q149 q152 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                      have q154 := Oom.fuse_cancel _ _ _ _ _ _ q153 q117 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q155 := Oom.fuse_both _ _ _ _ _ _ q154 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      let q157 := Oom.L (c.s ^ 4)
                                                      let q158 := Oom.L q151
                                                      let q160 := Oom.dot (Int.negSucc 0) q152 Oom.dotZ
                                                      have q162 := fun (q156 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q152 (Oom.dot (Int.negSucc 0) q157 (Oom.dot (Int.ofNat 1) q158 Oom.dotZ)))))
                                                        (q159 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q160)) => And.left (@Oom.Laws.L_div_up q151 _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q152 _ _ _
                                                        (@Oom.Order.step _ _ q158 q157 _ _ rfl) rfl) q156) q159
                                                      have q163 := Oom.fuse_left _ _ _ _ _ _ q149 q158 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q164 := Oom.fuse_left _ _ _ _ _ _ q163 q157 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                      have q165 := Oom.fuse_cancel _ _ _ _ _ _ q164 q152 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q166 := Oom.fuse_both _ _ _ _ _ _ q165 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q167 := Oom.fuse_left _ _ _ _ _ _ q18 q5 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                                      have q168 := Oom.fuse_left _ _ _ _ _ _ q167 q11 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q169 := Oom.fuse_left _ _ _ _ _ _ q168 q158 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                      have q170 := Oom.fuse_cancel _ _ _ _ _ _ q169 q157 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q171 := Oom.fuse_both _ _ _ _ _ _ q170 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q172 := Oom.fuse_cancel _ _ _ _ _ _ q17 q5 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                                                      have q173 := Oom.fuse_cancel _ _ _ _ _ _ q172 q11 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q174 := Oom.fuse_cancel _ _ _ _ _ _ q173 q158 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      have q175 := Oom.fuse_both _ _ _ _ _ _ q174 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      let q177 := Oom.L c.h
                                                      let q178 := Oom.L q150
                                                      let q180 := Oom.dot (Int.negSucc 0) q158 Oom.dotZ
                                                      have q182 := fun (q176 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q158 (Oom.dot (Int.ofNat 1) q177 (Oom.dot (Int.ofNat 1) q178 Oom.dotZ)))))
                                                        (q179 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q180)) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q151)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q158 _ _ _
                                                        (@Oom.Order.step _ _ q178 q177 _ _ rfl) rfl) q176) q179
                                                      have q183 := Oom.fuse_right _ _ _ _ _ _ q2 q5 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                                                      have q184 := Oom.fuse_right _ _ _ _ _ _ q183 q11 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      have q185 := Oom.fuse_left _ _ _ _ _ _ q184 q178 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q186 := Oom.fuse_left _ _ _ _ _ _ q185 q177 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                      have q187 := Oom.fuse_cancel _ _ _ _ _ _ q186 q158 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q188 := Oom.fuse_both _ _ _ _ _ _ q187 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q189 := Oom.fuse_left _ _ _ _ _ _ q172 q11 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q190 := Oom.fuse_left _ _ _ _ _ _ q189 q178 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q191 := Oom.fuse_cancel _ _ _ _ _ _ q190 q177 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q192 := Oom.fuse_both _ _ _ _ _ _ q191 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q193 := Oom.fuse_cancel _ _ _ _ _ _ q17 q11 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q194 := Oom.fuse_cancel _ _ _ _ _ _ q193 q178 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      have q195 := Oom.fuse_both _ _ _ _ _ _ q194 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q196 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q178 (Oom.dot (Int.ofNat 1) q11 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ q150))
                                                      have q197 := Oom.fuse_pos _ _ _ _ _ _ q195 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q196
                                                      have q198 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.h_eq c))
                                                      have q199 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.p ^ shield 10000)) _ (shield_eq 10000) (@Eq.refl Bool true)
                                                      have q200 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 10000)
                                                      have q201 := Oom.fuse_right _ _ _ _ _ _ q200 q5 (Int.ofNat 10000) (Int.negSucc 0) rfl
                                                      let q202 := Oom.L c.p
                                                      have q203 := Oom.fuse_left _ _ _ _ _ _ q201 q202 (Int.ofNat 10000) (Int.ofNat 1) rfl
                                                      let q204 := Oom.L (c.p ^ shield 10000)
                                                      have q205 := Oom.fuse_cancel _ _ _ _ _ _ q203 q204 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q206 := Oom.fuse_both _ _ _ _ _ _ q205 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q207 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.p_eq c))
                                                      have q208 := Oom.fuse_right _ _ _ _ _ _ q2 q5 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      let q209 := Oom.L (2 ^ c.dp)
                                                      have q210 := Oom.fuse_left _ _ _ _ _ _ q208 q209 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q211 := Oom.fuse_cancel _ _ _ _ _ _ q210 q202 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q212 := Oom.fuse_both _ _ _ _ _ _ q211 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q213 := Oom.fuse_cancel _ _ _ _ _ _ q17 q5 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q214 := Oom.fuse_cancel _ _ _ _ _ _ q213 q209 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      have q215 := Oom.fuse_both _ _ _ _ _ _ q214 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q216 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q209 (Oom.dot (Int.ofNat 1) q5 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ
                                                        (2 ^ c.dp)))
                                                      have q217 := Oom.fuse_pos _ _ _ _ _ _ q215 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q216
                                                      have q218 := Oom.fuse_neg _ _ _ _ _ _ q212 rfl rfl rfl false false q217
                                                      have q219 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q202 (Oom.dot (Int.ofNat 1) q209 Oom.dotZ)))) _ q207 q218
                                                      have q220 := Oom.fuse_cancel _ _ _ _ _ _ q213 q202 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      have q221 := Oom.fuse_both _ _ _ _ _ _ q220 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q222 := Oom.fuse_pos _ _ _ _ _ _ q221 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q219)
                                                      have q223 := Oom.fuse_neg _ _ _ _ _ _ q206 rfl rfl rfl false false q222
                                                      have q224 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000) (Int.ofNat 1)
                                                      have q225 := Oom.fuse_right _ _ _ _ _ _ q224 q3 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999) rfl
                                                      have q226 := Oom.fuse_cancel _ _ _ _ _ _ q225 q5 (Int.negSucc 9999) (Int.ofNat 1) rfl
                                                      have q227 := Oom.fuse_both _ _ _ _ _ _ q226 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                      let q229 := Oom.V (shield 1000000000000000000 * c.dS)
                                                      have q231 := fun (q228 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q3 (Oom.dot (Int.negSucc 0) q229 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.S_lower c)
                                                        (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q229 q3 _ _ rfl) q228)
                                                      have q232 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                                                      have q233 := Oom.fuse_left _ _ _ _ _ _ q232 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                      have q234 := Oom.fuse_cancel _ _ _ _ _ _ q233 q229 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q235 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                      have q236 := Oom.fuse_both _ _ _ _ _ _ q234 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                        (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q235
                                                      let q238 := Oom.V (shield 1000000000000000000 * c.R)
                                                      have q240 := fun (q237 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) q238 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                        (Scale.dS_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q238 _ _ _ rfl) q237)
                                                      let q242 := Oom.V (shield 1000000000000000000 * c.R0)
                                                      have q244 := fun (q241 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) q242 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                        (Scale.R_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q242 _ _ _ rfl) q241)
                                                      have q245 := Oom.fuse_cancel _ _ _ _ _ _ q17 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q246 := Oom.fuse_both _ _ _ _ _ _ q245 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                      let q248 := Oom.V (shield 1000000000000000000 * c.M)
                                                      have q250 := fun (q247 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) q248 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                        (Scale.R0_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q248 _ _ _ rfl) q247)
                                                      have q251 := Oom.fuse_cancel _ _ _ _ _ _ q17 (Oom.V c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q252 := Oom.fuse_both _ _ _ _ _ _ q251 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                                      have q255 := fun (q253 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.M) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) =>
                                                        Oom.Laws.V_le _ _ (Scale.M_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q253)
                                                      have q256 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                                                      have q257 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q256)
                                                      have q258 := Oom.fuse_cancel _ _ _ _ _ _ q17 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q259 := Oom.fuse_both _ _ _ _ _ _ q258 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                                      have q260 := Oom.fuse_pos _ _ _ _ _ _ q259 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q257
                                                      have q261 := Oom.fuse_left _ _ _ _ _ _ q2 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q262 := Oom.fuse_cancel _ _ _ _ _ _ q261 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q263 := Oom.fuse_both _ _ _ _ _ _ q262 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
                                                      have q264 := Oom.fuse_neg _ _ _ _ _ _ q263 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q260
                                                      have q265 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q255 q264)
                                                      have q266 := Oom.fuse_pos _ _ _ _ _ _ q252 rfl rfl rfl true _ Oom.miss_zero q265
                                                      have q267 := Oom.fuse_left _ _ _ _ _ _ q232 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                      have q268 := Oom.fuse_cancel _ _ _ _ _ _ q267 q248 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q269 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000)
                                                      have q270 := Oom.fuse_both _ _ _ _ _ _ q268 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) q269
                                                      have q271 := Oom.fuse_neg _ _ _ _ _ _ q270 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q266
                                                      have q272 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q248 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.M) Oom.dotZ)))) _
                                                        (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q271
                                                      have q273 := Oom.fuse_cancel _ _ _ _ _ _ q17 q248 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q274 := Oom.fuse_both _ _ _ _ _ _ q273 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                      have q275 := Oom.fuse_pos _ _ _ _ _ _ q274 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q272)
                                                      have q276 := Oom.fuse_left _ _ _ _ _ _ q2 q248 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q277 := Oom.fuse_cancel _ _ _ _ _ _ q276 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q278 := Oom.fuse_both _ _ _ _ _ _ q277 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q269
                                                      have q279 := Oom.fuse_neg _ _ _ _ _ _ q278 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q275
                                                      have q280 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q250 q279)
                                                      have q281 := Oom.fuse_pos _ _ _ _ _ _ q246 rfl rfl rfl true _ Oom.miss_zero q280
                                                      have q282 := Oom.fuse_left _ _ _ _ _ _ q232 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                      have q283 := Oom.fuse_cancel _ _ _ _ _ _ q282 q242 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q284 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                      have q285 := Oom.fuse_both _ _ _ _ _ _ q283 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                        (Int.ofNat 1000000000000000000000000000000000000) q284
                                                      have q286 := Oom.fuse_neg _ _ _ _ _ _ q285 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q281
                                                      have q287 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q242 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R0) Oom.dotZ)))) _
                                                        (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q286
                                                      have q288 := Oom.fuse_cancel _ _ _ _ _ _ q17 q242 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q289 := Oom.fuse_both _ _ _ _ _ _ q288 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                        (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                      have q290 := Oom.fuse_pos _ _ _ _ _ _ q289 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q287)
                                                      have q291 := Oom.fuse_left _ _ _ _ _ _ q2 q242 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q292 := Oom.fuse_cancel _ _ _ _ _ _ q291 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q293 := Oom.fuse_both _ _ _ _ _ _ q292 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                        (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q284
                                                      have q294 := Oom.fuse_neg _ _ _ _ _ _ q293 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q290
                                                      have q295 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q244 q294)
                                                      have q296 := Oom.fuse_cancel _ _ _ _ _ _ q17 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q297 := Oom.fuse_both _ _ _ _ _ _ q296 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                        (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                      have q298 := Oom.fuse_pos _ _ _ _ _ _ q297 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q295
                                                      have q299 := Oom.fuse_left _ _ _ _ _ _ q232 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                      have q300 := Oom.fuse_cancel _ _ _ _ _ _ q299 q238 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q301 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                                      have q302 := Oom.fuse_both _ _ _ _ _ _ q300 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                        (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q301
                                                      have q303 := Oom.fuse_neg _ _ _ _ _ _ q302 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q298
                                                      have q304 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q238 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R) Oom.dotZ)))) _
                                                        (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q303
                                                      have q305 := Oom.fuse_cancel _ _ _ _ _ _ q17 q238 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q306 := Oom.fuse_both _ _ _ _ _ _ q305 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                                        (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                      have q307 := Oom.fuse_pos _ _ _ _ _ _ q306 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q304)
                                                      have q308 := Oom.fuse_left _ _ _ _ _ _ q2 q238 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q309 := Oom.fuse_cancel _ _ _ _ _ _ q308 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q310 := Oom.fuse_both _ _ _ _ _ _ q309 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                        (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q301
                                                      have q311 := Oom.fuse_neg _ _ _ _ _ _ q310 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q307
                                                      have q312 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q240 q311)
                                                      have q313 := Oom.fuse_cancel _ _ _ _ _ _ q17 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q314 := Oom.fuse_both _ _ _ _ _ _ q313 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                                        (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                      have q315 := Oom.fuse_pos _ _ _ _ _ _ q314 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q312
                                                      have q316 := Oom.fuse_neg _ _ _ _ _ _ q236 rfl rfl rfl false false q315
                                                      have q317 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q229 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dS) Oom.dotZ)))) _
                                                        (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q316
                                                      have q318 := Oom.fuse_cancel _ _ _ _ _ _ q17 q229 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q319 := Oom.fuse_both _ _ _ _ _ _ q318 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                        (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                      have q320 := Oom.fuse_pos _ _ _ _ _ _ q319 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q317)
                                                      have q321 := Oom.fuse_left _ _ _ _ _ _ q2 q229 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q322 := Oom.fuse_cancel _ _ _ _ _ _ q321 q3 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q323 := Oom.fuse_both _ _ _ _ _ _ q322 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                        (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q235
                                                      have q324 := Oom.fuse_neg _ _ _ _ _ _ q323 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q320
                                                      have q325 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q231 q324)
                                                      have q326 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000)
                                                        (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                      have q327 := Oom.fuse_cancel _ _ _ _ _ _ q326 q3 (Int.negSucc 9999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q328 := @Eq.refl ℤ (Int.negSucc 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                      have q329 := Oom.fuse_both _ _ _ _ _ _ q327 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                        (Int.negSucc 0) q328
                                                      have q330 := Oom.fuse_pos _ _ _ _ _ _ q329 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q325
                                                      let q332 := Oom.V (shield 1000000000000000000 * c.S)
                                                      have q334 := fun (q331 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q5 (Oom.dot (Int.negSucc 0) q332 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dp_lower c)
                                                        (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q332 q5 _ _ rfl) q331)
                                                      have q335 := Oom.fuse_right _ _ _ _ _ _ q2 q3 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                      have q336 := Oom.fuse_left _ _ _ _ _ _ q335 q332 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q337 := Oom.fuse_cancel _ _ _ _ _ _ q336 q5 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q338 := Oom.fuse_both _ _ _ _ _ _ q337 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q339 := Oom.fuse_cancel _ _ _ _ _ _ q17 q3 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                                      have q340 := Oom.fuse_cancel _ _ _ _ _ _ q339 q332 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q341 := Oom.fuse_both _ _ _ _ _ _ q340 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q342 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q332 (Oom.dot (Int.negSucc 999999999999999999) q3 Oom.dotZ)))
                                                        (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                                      have q343 := Oom.fuse_pos _ _ _ _ _ _ q341 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q342
                                                      have q344 := Oom.fuse_neg _ _ _ _ _ _ q338 rfl rfl rfl false false q343
                                                      have q345 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q334 q344)
                                                      have q346 := Oom.fuse_pos _ _ _ _ _ _ q227 rfl rfl rfl true _ q330 q345
                                                      have q347 := Oom.fuse_cancel _ _ _ _ _ _ q183 q204 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q348 := Oom.fuse_both _ _ _ _ _ _ q347 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                      have q349 := Oom.fuse_neg _ _ _ _ _ _ q348 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q346
                                                      let q350 := Oom.dot (Int.negSucc 0) q204 Oom.dotZ
                                                      have q351 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q204 (Oom.dot (Int.ofNat 10000) q202 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                        (Int.negSucc 0) Oom.dotU q350)) _ q199 q223 q349
                                                      have q352 := Oom.fuse_cancel _ _ _ _ _ _ q172 q204 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      have q353 := Oom.fuse_both _ _ _ _ _ _ q352 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q354 := Oom.fuse_pos _ _ _ _ _ _ q353 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q351)
                                                      have q355 := Oom.fuse_left _ _ _ _ _ _ q183 q204 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q356 := Oom.fuse_cancel _ _ _ _ _ _ q355 q177 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q357 := Oom.fuse_both _ _ _ _ _ _ q356 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q358 := Oom.fuse_neg _ _ _ _ _ _ q357 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q354
                                                      have q359 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q177 (Oom.dot (Int.ofNat 1) q204 Oom.dotZ)))) _ q198 q358
                                                      have q360 := Oom.fuse_pos _ _ _ _ _ _ q192 rfl rfl rfl true _ q197 (Oom.FM.Forward.toHolds _ _ q359)
                                                      have q361 := Oom.fuse_neg _ _ _ _ _ _ q188 rfl rfl rfl false false q360
                                                      have q362 := Oom.fuse_left _ _ _ _ _ _ q17 q5 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                                      have q363 := Oom.fuse_right _ _ _ _ _ _ q362 q9 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                                                      have q364 := Oom.fuse_cancel _ _ _ _ _ _ q363 q11 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q365 := Oom.fuse_both _ _ _ _ _ _ q364 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                      have q366 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000) (Int.ofNat 1)
                                                      have q367 := Oom.fuse_left _ _ _ _ _ _ q366 q5 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                                      have q368 := Oom.fuse_right _ _ _ _ _ _ q367 q7 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
                                                      have q369 := Oom.fuse_cancel _ _ _ _ _ _ q368 q9 (Int.negSucc 999999999999999999) (Int.ofNat 1) rfl
                                                      have q370 := Oom.fuse_both _ _ _ _ _ _ q369 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                      have q371 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000) (Int.ofNat 1)
                                                      have q372 := Oom.fuse_both _ _ _ _ _ _ q371 q5 (Int.negSucc 9999) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999) rfl
                                                      have q373 := Oom.fuse_cancel _ _ _ _ _ _ q372 q7 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q374 := Oom.fuse_both _ _ _ _ _ _ q373 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                      have q375 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000010000) (Int.ofNat 1)
                                                      have q376 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999)
                                                      have q377 := Oom.fuse_right _ _ _ _ _ _ q375 q3 (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999) q376
                                                      have q378 := Oom.fuse_cancel _ _ _ _ _ _ q377 q5 (Int.negSucc 1000000000000000000000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q379 := Oom.fuse_both _ _ _ _ _ _ q378 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                      have q380 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000010000000000000000000000)
                                                        (Int.ofNat 1000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                      have q381 := Oom.fuse_cancel _ _ _ _ _ _ q380 q3 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q382 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                      have q383 := Oom.fuse_both _ _ _ _ _ _ q381 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                        (Int.negSucc 0) q382
                                                      have q384 := Oom.fuse_pos _ _ _ _ _ _ q383 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q325
                                                      have q385 := Oom.fuse_pos _ _ _ _ _ _ q379 rfl rfl rfl true _ q384 q345
                                                      let q387 := Oom.V (shield 1000000000000000000 * c.dp)
                                                      have q389 := fun (q386 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q7 (Oom.dot (Int.negSucc 0) q387 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dJ_lower c)
                                                        (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q387 q7 _ _ rfl) q386)
                                                      have q390 := Oom.fuse_right _ _ _ _ _ _ q2 q5 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                      have q391 := Oom.fuse_left _ _ _ _ _ _ q390 q387 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q392 := Oom.fuse_cancel _ _ _ _ _ _ q391 q7 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q393 := Oom.fuse_both _ _ _ _ _ _ q392 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q394 := Oom.fuse_cancel _ _ _ _ _ _ q17 q5 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                                      have q395 := Oom.fuse_cancel _ _ _ _ _ _ q394 q387 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q396 := Oom.fuse_both _ _ _ _ _ _ q395 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q397 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q387 (Oom.dot (Int.negSucc 999999999999999999) q5 Oom.dotZ)))
                                                        (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                                      have q398 := Oom.fuse_pos _ _ _ _ _ _ q396 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q397
                                                      have q399 := Oom.fuse_neg _ _ _ _ _ _ q393 rfl rfl rfl false false q398
                                                      have q400 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q389 q399)
                                                      have q401 := Oom.fuse_pos _ _ _ _ _ _ q374 rfl rfl rfl true _ q385 q400
                                                      let q403 := Oom.V (shield 1000000000000000000 * c.dJ)
                                                      have q405 := fun (q402 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q9 (Oom.dot (Int.negSucc 0) q403 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dT_lower c)
                                                        (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q403 q9 _ _ rfl) q402)
                                                      have q406 := Oom.fuse_right _ _ _ _ _ _ q2 q7 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                      have q407 := Oom.fuse_left _ _ _ _ _ _ q406 q403 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q408 := Oom.fuse_cancel _ _ _ _ _ _ q407 q9 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q409 := Oom.fuse_both _ _ _ _ _ _ q408 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q410 := Oom.fuse_cancel _ _ _ _ _ _ q17 q7 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                                      have q411 := Oom.fuse_cancel _ _ _ _ _ _ q410 q403 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q412 := Oom.fuse_both _ _ _ _ _ _ q411 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q413 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q403 (Oom.dot (Int.negSucc 999999999999999999) q7 Oom.dotZ)))
                                                        (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                                      have q414 := Oom.fuse_pos _ _ _ _ _ _ q412 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q413
                                                      have q415 := Oom.fuse_neg _ _ _ _ _ _ q409 rfl rfl rfl false false q414
                                                      have q416 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q405 q415)
                                                      have q417 := Oom.fuse_pos _ _ _ _ _ _ q370 rfl rfl rfl true _ q401 q416
                                                      let q419 := Oom.V (shield 1000000000000000000 * c.dT)
                                                      have q421 := fun (q418 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q11 (Oom.dot (Int.negSucc 0) q419 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.h_lower c)
                                                        (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q419 q11 _ _ rfl) q418)
                                                      have q422 := Oom.fuse_right _ _ _ _ _ _ q2 q9 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                      have q423 := Oom.fuse_left _ _ _ _ _ _ q422 q419 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q424 := Oom.fuse_cancel _ _ _ _ _ _ q423 q11 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q425 := Oom.fuse_both _ _ _ _ _ _ q424 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q426 := Oom.fuse_cancel _ _ _ _ _ _ q17 q9 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                                      have q427 := Oom.fuse_cancel _ _ _ _ _ _ q426 q419 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q428 := Oom.fuse_both _ _ _ _ _ _ q427 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q429 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q419 (Oom.dot (Int.negSucc 999999999999999999) q9 Oom.dotZ)))
                                                        (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                                      have q430 := Oom.fuse_pos _ _ _ _ _ _ q428 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q429
                                                      have q431 := Oom.fuse_neg _ _ _ _ _ _ q425 rfl rfl rfl false false q430
                                                      have q432 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q421 q431)
                                                      have q433 := Oom.fuse_pos _ _ _ _ _ _ q365 rfl rfl rfl true _ q417 q432
                                                      have q434 := Oom.fuse_cancel _ _ _ _ _ _ q184 q158 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q435 := Oom.fuse_both _ _ _ _ _ _ q434 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                      have q436 := Oom.fuse_neg _ _ _ _ _ _ q435 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q433
                                                      have q437 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q182 q361 q436)
                                                      have q438 := Oom.fuse_pos _ _ _ _ _ _ q175 rfl rfl rfl true _ Oom.miss_zero q437
                                                      have q439 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.s ^ 4)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
                                                      have q440 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 4)
                                                      have q441 := Oom.fuse_right _ _ _ _ _ _ q440 q3 (Int.negSucc 3) (Int.ofNat 1) rfl
                                                      let q442 := Oom.L c.s
                                                      have q443 := Oom.fuse_left _ _ _ _ _ _ q441 q442 (Int.negSucc 3) (Int.negSucc 0) rfl
                                                      have q444 := Oom.fuse_cancel _ _ _ _ _ _ q443 q157 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q445 := Oom.fuse_both _ _ _ _ _ _ q444 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      let q447 := Oom.L (2 ^ c.S)
                                                      have q449 := fun (q446 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q442 (Oom.dot (Int.negSucc 0) q447 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                                                        (Oom.eq_bwd _ _ (Scale.s_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q447 q442 _ _ rfl) q446)
                                                      have q450 := Oom.fuse_right _ _ _ _ _ _ q2 q3 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q451 := Oom.fuse_left _ _ _ _ _ _ q450 q447 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q452 := Oom.fuse_cancel _ _ _ _ _ _ q451 q442 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q453 := Oom.fuse_both _ _ _ _ _ _ q452 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q454 := Oom.fuse_cancel _ _ _ _ _ _ q17 q3 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      have q455 := Oom.fuse_cancel _ _ _ _ _ _ q454 q447 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q456 := Oom.fuse_both _ _ _ _ _ _ q455 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q457 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q447 (Oom.dot (Int.negSucc 0) q3 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ
                                                        (2 ^ c.S)))
                                                      have q458 := Oom.fuse_pos _ _ _ _ _ _ q456 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q457
                                                      have q459 := Oom.fuse_neg _ _ _ _ _ _ q453 rfl rfl rfl false false q458
                                                      have q460 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q449 q459)
                                                      have q461 := Oom.fuse_cancel _ _ _ _ _ _ q454 q442 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q462 := Oom.fuse_both _ _ _ _ _ _ q461 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q463 := Oom.fuse_pos _ _ _ _ _ _ q462 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q460
                                                      have q464 := Oom.fuse_neg _ _ _ _ _ _ q445 rfl rfl rfl false false q463
                                                      have q465 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q157 (Oom.dot (Int.negSucc 3) q442 Oom.dotZ)))) _ q439 q464
                                                      have q466 := Oom.fuse_pos _ _ _ _ _ _ q171 rfl rfl rfl true _ q438 (Oom.FM.Forward.toHolds _ _ q465)
                                                      have q467 := Oom.fuse_neg _ _ _ _ _ _ q166 rfl rfl rfl false false q466
                                                      have q468 := Oom.fuse_left _ _ _ _ _ _ q35 q5 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                                      have q469 := Oom.fuse_right _ _ _ _ _ _ q468 q9 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                                                      have q470 := Oom.fuse_cancel _ _ _ _ _ _ q469 q11 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q471 := Oom.fuse_both _ _ _ _ _ _ q470 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                      have q472 := Oom.fuse_left _ _ _ _ _ _ q366 q3 (Int.ofNat 4) (Int.ofNat 4) rfl
                                                      have q473 := Oom.fuse_left _ _ _ _ _ _ q472 q5 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                                      have q474 := Oom.fuse_right _ _ _ _ _ _ q473 q7 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
                                                      have q475 := Oom.fuse_cancel _ _ _ _ _ _ q474 q9 (Int.negSucc 999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q476 := Oom.fuse_both _ _ _ _ _ _ q475 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                      have q477 := Oom.fuse_left _ _ _ _ _ _ q371 q3 (Int.ofNat 4) (Int.ofNat 4) rfl
                                                      have q478 := Oom.fuse_both _ _ _ _ _ _ q477 q5 (Int.negSucc 9999) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999) rfl
                                                      have q479 := Oom.fuse_cancel _ _ _ _ _ _ q478 q7 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q480 := Oom.fuse_both _ _ _ _ _ _ q479 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                      have q481 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996)
                                                        (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                      have q482 := Oom.fuse_cancel _ _ _ _ _ _ q481 q3 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q483 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                      have q484 := Oom.fuse_both _ _ _ _ _ _ q482 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                        (Int.negSucc 0) q483
                                                      have q485 := Oom.fuse_pos _ _ _ _ _ _ q484 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q325
                                                      have q486 := Oom.fuse_both _ _ _ _ _ _ q375 q3 (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995) rfl
                                                      have q487 := Oom.fuse_cancel _ _ _ _ _ _ q486 q5 (Int.negSucc 1000000000000000000000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q488 := Oom.fuse_both _ _ _ _ _ _ q487 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                      have q489 := Oom.fuse_pos _ _ _ _ _ _ q488 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q485 q345
                                                      have q490 := Oom.fuse_pos _ _ _ _ _ _ q480 rfl rfl rfl true _ q489 q400
                                                      have q491 := Oom.fuse_pos _ _ _ _ _ _ q476 rfl rfl rfl true _ q490 q416
                                                      have q492 := Oom.fuse_pos _ _ _ _ _ _ q471 rfl rfl rfl true _ q491 q432
                                                      have q493 := Oom.fuse_cancel _ _ _ _ _ _ q149 q152 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q494 := Oom.fuse_both _ _ _ _ _ _ q493 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                      have q495 := Oom.fuse_neg _ _ _ _ _ _ q494 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q492
                                                      have q496 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q162 q467 q495)
                                                      have q497 := Oom.fuse_cancel _ _ _ _ _ _ q43 q11 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q498 := Oom.fuse_cancel _ _ _ _ _ _ q497 q152 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q499 := Oom.fuse_both _ _ _ _ _ _ q498 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q500 := Oom.fuse_pos _ _ _ _ _ _ q499 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q496
                                                      have q501 := Oom.fuse_neg _ _ _ _ _ _ q155 rfl rfl rfl false false q500
                                                      have q502 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q117 (Oom.dot (Int.ofNat 1) q152 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _
                                                        (@Oom.eq_le _ _ (@Scale.P_eq c))) q501
                                                      have q503 := Oom.fuse_pos _ _ _ _ _ _ q132 rfl rfl rfl true _ q148 (Oom.FM.Forward.toHolds _ _ q502)
                                                      have q504 := Oom.fuse_neg _ _ _ _ _ _ q127 rfl rfl rfl false false q503
                                                      have q505 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001) (Int.ofNat 1)
                                                      have q506 := Oom.fuse_left _ _ _ _ _ _ q505 q3 (Int.ofNat 4) (Int.ofNat 4) rfl
                                                      have q507 := Oom.fuse_left _ _ _ _ _ _ q506 q5 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                                      have q508 := Oom.fuse_right _ _ _ _ _ _ q507 q7 (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999999) rfl
                                                      have q509 := Oom.fuse_cancel _ _ _ _ _ _ q508 q9 (Int.negSucc 1000000000000000000) (Int.ofNat 1) rfl
                                                      have q510 := Oom.fuse_both _ _ _ _ _ _ q509 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                      have q511 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000) (Int.ofNat 1)
                                                      have q512 := Oom.fuse_left _ _ _ _ _ _ q511 q3 (Int.ofNat 4) (Int.ofNat 4) rfl
                                                      have q513 := Oom.fuse_both _ _ _ _ _ _ q512 q5 (Int.negSucc 9999) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000001000000000000000000000000000000009999) rfl
                                                      have q514 := Oom.fuse_cancel _ _ _ _ _ _ q513 q7 (Int.negSucc 1000000000000000000999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q515 := Oom.fuse_both _ _ _ _ _ _ q514 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                      have q516 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000010000) (Int.ofNat 1)
                                                      have q517 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995)
                                                      have q518 := Oom.fuse_both _ _ _ _ _ _ q516 q3 (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) q517
                                                      have q519 := Oom.fuse_cancel _ _ _ _ _ _ q518 q5 (Int.negSucc 1000000000000000001000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q520 := Oom.fuse_both _ _ _ _ _ _ q519 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                      have q521 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996)
                                                        (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                      have q522 := Oom.fuse_cancel _ _ _ _ _ _ q521 q3 (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q523 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                      have q524 := Oom.fuse_both _ _ _ _ _ _ q522 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                        (Int.negSucc 0) q523
                                                      have q525 := Oom.fuse_pos _ _ _ _ _ _ q524 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q325
                                                      have q526 := Oom.fuse_pos _ _ _ _ _ _ q520 rfl rfl rfl true _ q525 q345
                                                      have q527 := Oom.fuse_pos _ _ _ _ _ _ q515 rfl rfl rfl true _ q526 q400
                                                      have q528 := Oom.fuse_pos _ _ _ _ _ _ q510 rfl rfl rfl true _ q527 q416
                                                      have q529 := Oom.fuse_both _ _ _ _ _ _ q468 q9 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000) rfl
                                                      have q530 := Oom.fuse_cancel _ _ _ _ _ _ q529 q11 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q531 := Oom.fuse_both _ _ _ _ _ _ q530 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                      have q532 := Oom.fuse_pos _ _ _ _ _ _ q531 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q528 q432
                                                      have q533 := Oom.fuse_cancel _ _ _ _ _ _ q107 q108 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q534 := Oom.fuse_both _ _ _ _ _ _ q533 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                      have q535 := Oom.fuse_neg _ _ _ _ _ _ q534 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q532
                                                      have q536 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q122 q504 q535)
                                                      have q537 := Oom.fuse_pos _ _ _ _ _ _ q115 rfl rfl rfl true _ Oom.miss_zero q536
                                                      have q538 := Oom.fuse_neg _ _ _ _ _ _ q111 rfl rfl rfl false false q537
                                                      have q539 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.E) (Oom.dot (Int.ofNat 1) q108 Oom.dotZ)))) _ q105 q538
                                                      have q540 := Oom.fuse_pos _ _ _ _ _ _ q64 rfl rfl rfl true _ q104 (Oom.FM.Forward.toHolds _ _ q539)
                                                      have q541 := Oom.fuse_neg _ _ _ _ _ _ q58 rfl rfl rfl false false q540
                                                      have q542 := Oom.fuse_right _ _ _ _ _ _ q51 q9 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      have q543 := Oom.fuse_right _ _ _ _ _ _ q542 q11 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                      have q544 := Oom.fuse_cancel _ _ _ _ _ _ q543 q27 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q545 := Oom.fuse_both _ _ _ _ _ _ q544 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                      have q546 := Oom.fuse_left _ _ _ _ _ _ q468 q7 (Int.ofNat 10) (Int.ofNat 10) rfl
                                                      have q547 := Oom.fuse_both _ _ _ _ _ _ q546 q9 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000) (@Eq.refl ℤ (Int.negSucc 1000000000000000000))
                                                      have q548 := Oom.fuse_cancel _ _ _ _ _ _ q547 q11 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q549 := Oom.fuse_both _ _ _ _ _ _ q548 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                      have q550 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990) (Int.ofNat 1)
                                                      have q551 := Oom.fuse_left _ _ _ _ _ _ q550 q3 (Int.ofNat 4) (Int.ofNat 4) rfl
                                                      have q552 := Oom.fuse_both _ _ _ _ _ _ q551 q5 (Int.negSucc 9999) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999990000000000000009999) rfl
                                                      have q553 := Oom.fuse_cancel _ _ _ _ _ _ q552 q7 (Int.negSucc 1000000000000000000999999999999999989) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q554 := Oom.fuse_both _ _ _ _ _ _ q553 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                      have q555 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990000000000000010000) (Int.ofNat 1)
                                                      have q556 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999990000000000000009999999999999999999995)
                                                      have q557 := Oom.fuse_both _ _ _ _ _ _ q555 q3 (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999990000000000000009999999999999999999995) q556
                                                      have q558 := Oom.fuse_cancel _ _ _ _ _ _ q557 q5 (Int.negSucc 1000000000000000000999999999999999990000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q559 := Oom.fuse_both _ _ _ _ _ _ q558 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                      have q560 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990000000000000009999999999999999999996)
                                                        (Int.ofNat 1000000000000000000999999999999999990000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                      have q561 := Oom.fuse_cancel _ _ _ _ _ _ q560 q3 (Int.negSucc 1000000000000000000999999999999999990000000000000009999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q562 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999990000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                      have q563 := Oom.fuse_both _ _ _ _ _ _ q561 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                        (Int.negSucc 0) q562
                                                      have q564 := Oom.fuse_pos _ _ _ _ _ _ q563 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q325
                                                      have q565 := Oom.fuse_pos _ _ _ _ _ _ q559 rfl rfl rfl true _ q564 q345
                                                      have q566 := Oom.fuse_pos _ _ _ _ _ _ q554 rfl rfl rfl true _ q565 q400
                                                      have q567 := Oom.fuse_both _ _ _ _ _ _ q507 q7 (Int.ofNat 10) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999989) rfl
                                                      have q568 := Oom.fuse_cancel _ _ _ _ _ _ q567 q9 (Int.negSucc 1000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q569 := Oom.fuse_both _ _ _ _ _ _ q568 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                      have q570 := Oom.fuse_pos _ _ _ _ _ _ q569 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q566 q416
                                                      have q571 := Oom.fuse_pos _ _ _ _ _ _ q549 rfl rfl rfl true _ q570 q432
                                                      have q572 := Oom.fuse_neg _ _ _ _ _ _ q545 rfl rfl rfl false false q571
                                                      have q573 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q27 (Oom.dot (Int.ofNat 1) (Oom.L c.E) (Oom.dot
                                                        (Int.negSucc 0) q52 Oom.dotZ))))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q27 Oom.dotZ))) _ q49 q541 q572
                                                      have q574 := Oom.fuse_pos _ _ _ _ _ _ q48 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q573)
                                                      have q575 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.p ^ 4)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
                                                      have q576 := Oom.fuse_right _ _ _ _ _ _ q440 q5 (Int.ofNat 4) (Int.negSucc 0) rfl
                                                      have q577 := Oom.fuse_left _ _ _ _ _ _ q576 q202 (Int.ofNat 4) (Int.ofNat 1) rfl
                                                      have q578 := Oom.fuse_cancel _ _ _ _ _ _ q577 q26 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q579 := Oom.fuse_both _ _ _ _ _ _ q578 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q580 := Oom.fuse_neg _ _ _ _ _ _ q579 rfl rfl rfl false false q222
                                                      have q581 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 1)
                                                      have q582 := Oom.fuse_right _ _ _ _ _ _ q581 q3 (Int.negSucc 999999999999999999) (Int.negSucc 3999999999999999999) rfl
                                                      have q583 := Oom.fuse_cancel _ _ _ _ _ _ q582 q5 (Int.negSucc 3) (Int.ofNat 1) rfl
                                                      have q584 := Oom.fuse_both _ _ _ _ _ _ q583 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                      have q585 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4000000000000000000)
                                                        (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                      have q586 := Oom.fuse_cancel _ _ _ _ _ _ q585 q3 (Int.negSucc 3999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q587 := @Eq.refl ℤ (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                      have q588 := Oom.fuse_both _ _ _ _ _ _ q586 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                        (Int.negSucc 0) q587
                                                      have q589 := Oom.fuse_pos _ _ _ _ _ _ q588 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q325
                                                      have q590 := Oom.fuse_pos _ _ _ _ _ _ q584 rfl rfl rfl true _ q589 q345
                                                      have q591 := Oom.fuse_right _ _ _ _ _ _ q2 q5 (Int.ofNat 4) (Int.negSucc 3) rfl
                                                      have q592 := Oom.fuse_cancel _ _ _ _ _ _ q591 q26 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q593 := Oom.fuse_both _ _ _ _ _ _ q592 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                      have q594 := Oom.fuse_neg _ _ _ _ _ _ q593 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q590
                                                      have q595 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q26 (Oom.dot (Int.ofNat 4) q202 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                        (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q26 Oom.dotZ))) _ q575 q580 q594
                                                      have q596 := Oom.fuse_pos _ _ _ _ _ _ q42 rfl rfl rfl true _ q574 (Oom.FM.Forward.toHolds _ _ q595)
                                                      have q597 := Oom.fuse_neg _ _ _ _ _ _ q34 rfl rfl rfl false false q596
                                                      have q598 := Oom.fuse_left _ _ _ _ _ _ q35 q5 (Int.negSucc 10003) (Int.negSucc 10003) rfl
                                                      have q599 := Oom.fuse_left _ _ _ _ _ _ q598 q7 (Int.ofNat 10) (Int.ofNat 10) rfl
                                                      have q600 := Oom.fuse_both _ _ _ _ _ _ q599 q9 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000) (@Eq.refl ℤ (Int.negSucc 1000000000000000000))
                                                      have q601 := Oom.fuse_cancel _ _ _ _ _ _ q600 q11 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q602 := Oom.fuse_both _ _ _ _ _ _ q601 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                      have q603 := Oom.fuse_left _ _ _ _ _ _ q506 q5 (Int.negSucc 10003) (Int.negSucc 10003) rfl
                                                      have q604 := Oom.fuse_both _ _ _ _ _ _ q603 q7 (Int.ofNat 10) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999989) rfl
                                                      have q605 := Oom.fuse_cancel _ _ _ _ _ _ q604 q9 (Int.negSucc 1000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q606 := Oom.fuse_both _ _ _ _ _ _ q605 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                      have q607 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990000000000000010004) (Int.ofNat 1)
                                                      have q608 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999990000000000000010003999999999999999995)
                                                      have q609 := Oom.fuse_both _ _ _ _ _ _ q607 q3 (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999990000000000000010003999999999999999995) q608
                                                      have q610 := Oom.fuse_cancel _ _ _ _ _ _ q609 q5 (Int.negSucc 1000000000000000000999999999999999990000000000000010003) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q611 := Oom.fuse_both _ _ _ _ _ _ q610 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                      have q612 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990000000000000010003999999999999999996)
                                                        (Int.ofNat 1000000000000000000999999999999999990000000000000010003999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                      have q613 := Oom.fuse_cancel _ _ _ _ _ _ q612 q3 (Int.negSucc 1000000000000000000999999999999999990000000000000010003999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q614 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999990000000000000010003999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                      have q615 := Oom.fuse_both _ _ _ _ _ _ q613 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                        (Int.negSucc 0) q614
                                                      have q616 := Oom.fuse_pos _ _ _ _ _ _ q615 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q325
                                                      have q617 := Oom.fuse_pos _ _ _ _ _ _ q611 rfl rfl rfl true _ q616 q345
                                                      have q618 := Oom.fuse_both _ _ _ _ _ _ q551 q5 (Int.negSucc 10003) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999990000000000000010003) rfl
                                                      have q619 := Oom.fuse_cancel _ _ _ _ _ _ q618 q7 (Int.negSucc 1000000000000000000999999999999999989) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q620 := Oom.fuse_both _ _ _ _ _ _ q619 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                      have q621 := Oom.fuse_pos _ _ _ _ _ _ q620 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q617 q400
                                                      have q622 := Oom.fuse_pos _ _ _ _ _ _ q606 rfl rfl rfl true _ q621 q416
                                                      have q623 := Oom.fuse_pos _ _ _ _ _ _ q602 rfl rfl rfl true _ q622 q432
                                                      have q624 := Oom.fuse_cancel _ _ _ _ _ _ q12 q13 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q625 := Oom.fuse_both _ _ _ _ _ _ q624 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                      have q626 := Oom.fuse_neg _ _ _ _ _ _ q625 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q623
                                                      have q627 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q30 q597 q626)
                                                      have q628 := Oom.fuse_pos _ _ _ _ _ _ q24 rfl rfl rfl true _ Oom.miss_zero q627
                                                      have q629 := Oom.fuse_neg _ _ _ _ _ _ q16 rfl rfl rfl false false q628
                                                      have q630 := Oom.fuse_cancel _ _ _ _ _ _ q17 q3 (Int.negSucc 3) (Int.ofNat 4) rfl
                                                      have q631 := Oom.fuse_both _ _ _ _ _ _ q630 q5 (Int.ofNat 10004) (Int.negSucc 10006) (Int.negSucc 2) rfl
                                                      have q632 := Oom.fuse_cancel _ _ _ _ _ _ q631 q7 (Int.negSucc 9) (Int.ofNat 10) rfl
                                                      have q633 := Oom.fuse_cancel _ _ _ _ _ _ q632 q9 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q634 := Oom.fuse_cancel _ _ _ _ _ _ q633 q11 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      have q635 := Oom.fuse_cancel _ _ _ _ _ _ q634 (Oom.L (Nat.card B)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q636 := Oom.fuse_both _ _ _ _ _ _ q635 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q637 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 1)
                                                      have q638 := Oom.fuse_right _ _ _ _ _ _ q637 q3 (Int.negSucc 999999999999999999) (Int.negSucc 2999999999999999999) rfl
                                                      have q639 := Oom.fuse_cancel _ _ _ _ _ _ q638 q5 (Int.negSucc 2) (Int.ofNat 1) rfl
                                                      have q640 := Oom.fuse_both _ _ _ _ _ _ q639 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                      have q641 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 3000000000000000000)
                                                        (Int.ofNat 3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                      have q642 := Oom.fuse_cancel _ _ _ _ _ _ q641 q3 (Int.negSucc 2999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q643 := @Eq.refl ℤ (Int.negSucc 3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                      have q644 := Oom.fuse_both _ _ _ _ _ _ q642 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                        (Int.negSucc 0) q643
                                                      have q645 := Oom.fuse_pos _ _ _ _ _ _ q644 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q325
                                                      have q646 := Oom.fuse_pos _ _ _ _ _ _ q640 rfl rfl rfl true _ q645 q345
                                                      let q648 := Oom.L (Scale.pageCount c * strip c)
                                                      have q651 := Oom.fuse_right _ _ _ _ _ _ q2 q3 (Int.ofNat 4) (Int.negSucc 3) rfl
                                                      have q652 := Oom.fuse_right _ _ _ _ _ _ q651 q5 (Int.negSucc 10006) (Int.ofNat 10007) rfl
                                                      have q653 := Oom.fuse_right _ _ _ _ _ _ q652 q7 (Int.ofNat 10) (Int.negSucc 9) rfl
                                                      have q654 := Oom.fuse_right _ _ _ _ _ _ q653 q9 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                      have q655 := Oom.fuse_right _ _ _ _ _ _ q654 q11 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q656 := Oom.fuse_left _ _ _ _ _ _ q655 q648 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q657 := Oom.fuse_cancel _ _ _ _ _ _ q656 (Oom.L (Nat.card B)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q658 := Oom.fuse_both _ _ _ _ _ _ q657 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q659 := Oom.fuse_cancel _ _ _ _ _ _ q630 q5 (Int.ofNat 10007) (Int.negSucc 10006) rfl
                                                      have q660 := Oom.fuse_cancel _ _ _ _ _ _ q659 q7 (Int.negSucc 9) (Int.ofNat 10) rfl
                                                      have q661 := Oom.fuse_cancel _ _ _ _ _ _ q660 q9 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q662 := Oom.fuse_cancel _ _ _ _ _ _ q661 q11 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q663 := Oom.fuse_cancel _ _ _ _ _ _ q662 q648 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q664 := Oom.fuse_both _ _ _ _ _ _ q663 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                                      let q666 := Oom.L (strip c)
                                                      let q667 := Oom.L (Scale.pageCount c)
                                                      have q671 := fun (q665 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q648 (Oom.dot (Int.negSucc 0) q666 (Oom.dot (Int.negSucc 0) q667 Oom.dotZ)))))
                                                        (q668 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q667 Oom.dotZ))) (q669 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                                        (Int.negSucc 0) q666 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q648 _ _ _ (@Oom.Order.step _ _ q667 q666 _ _ rfl) rfl) q665) q668 q669
                                                      have q672 := Oom.fuse_left _ _ _ _ _ _ q655 q667 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q673 := Oom.fuse_left _ _ _ _ _ _ q672 q666 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                      have q674 := Oom.fuse_cancel _ _ _ _ _ _ q673 q648 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q675 := Oom.fuse_both _ _ _ _ _ _ q674 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                      have q676 := Oom.fuse_left _ _ _ _ _ _ q17 q3 (Int.negSucc 3) (Int.negSucc 3) rfl
                                                      have q677 := Oom.fuse_both _ _ _ _ _ _ q676 q5 (Int.ofNat 10007) (Int.ofNat 13) (Int.ofNat 10020) rfl
                                                      have q678 := Oom.fuse_left _ _ _ _ _ _ q677 q7 (Int.negSucc 9) (Int.negSucc 9) rfl
                                                      have q679 := Oom.fuse_both _ _ _ _ _ _ q678 q9 (Int.ofNat 1) (Int.negSucc 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                      have q680 := Oom.fuse_left _ _ _ _ _ _ q679 q11 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q681 := Oom.fuse_left _ _ _ _ _ _ q680 q667 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q682 := Oom.fuse_cancel _ _ _ _ _ _ q681 q666 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q683 := Oom.fuse_both _ _ _ _ _ _ q682 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                                                      have q684 := Oom.fuse_cancel _ _ _ _ _ _ q630 q5 (Int.ofNat 10020) (Int.negSucc 10019) rfl
                                                      have q685 := Oom.fuse_cancel _ _ _ _ _ _ q684 q7 (Int.negSucc 9) (Int.ofNat 10) rfl
                                                      have q686 := Oom.fuse_cancel _ _ _ _ _ _ q685 q9 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q687 := Oom.fuse_cancel _ _ _ _ _ _ q686 q11 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q688 := Oom.fuse_cancel _ _ _ _ _ _ q687 q667 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q689 := Oom.fuse_both _ _ _ _ _ _ q688 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                                      let q691 := Oom.L (2 * c.k * (c.P / c.q / c.T))
                                                      have q693 := fun (q690 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q667 (Oom.dot (Int.negSucc 0) q691 Oom.dotZ)))) => Oom.Laws.L_leRow _ _
                                                        (@Oom.eq_le _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q691 q667 _ _ rfl) q690)
                                                      have q694 := Oom.fuse_right _ _ _ _ _ _ q651 q5 (Int.negSucc 10019) (Int.ofNat 10020) rfl
                                                      have q695 := Oom.fuse_right _ _ _ _ _ _ q694 q7 (Int.ofNat 10) (Int.negSucc 9) rfl
                                                      have q696 := Oom.fuse_right _ _ _ _ _ _ q695 q9 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                      have q697 := Oom.fuse_right _ _ _ _ _ _ q696 q11 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                      have q698 := Oom.fuse_left _ _ _ _ _ _ q697 q691 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q699 := Oom.fuse_cancel _ _ _ _ _ _ q698 q667 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q700 := Oom.fuse_both _ _ _ _ _ _ q699 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      let q702 := Oom.L (c.P / c.q / c.T)
                                                      let q703 := Oom.L (2 * c.k)
                                                      let q704 := Oom.dot (Int.negSucc 0) q703 Oom.dotZ
                                                      have q708 := fun (q701 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q691 (Oom.dot (Int.negSucc 0) q702 q704)))) (q705 : Oom.Miss false (Oom.dot
                                                        (Int.negSucc 0) Oom.dotU q704)) (q706 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q702 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl
                                                        (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q691 _ _ _ (@Oom.Order.step _ _ q703 q702 _ q704 rfl) rfl) q701) q705 q706
                                                      have q709 := Oom.fuse_left _ _ _ _ _ _ q697 q703 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q710 := Oom.fuse_left _ _ _ _ _ _ q709 q702 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                      have q711 := Oom.fuse_cancel _ _ _ _ _ _ q710 q691 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q712 := Oom.fuse_both _ _ _ _ _ _ q711 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                      let q714 := Oom.L c.k
                                                      have q718 := fun (q713 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q703 (Oom.dot (Int.negSucc 0) q714 (Oom.dot (Int.negSucc 0) (Oom.L 2) Oom.dotZ)))))
                                                        (q715 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 2) Oom.dotZ))) (q716 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                                        (Int.negSucc 0) q714 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q703 _ _ _ (@Oom.Order.step _ _ _ q714 _ _ rfl) rfl) q713) q715 q716
                                                      have q719 := Oom.fuse_left _ _ _ _ _ _ q2 (Oom.L 2) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q720 := Oom.fuse_left _ _ _ _ _ _ q719 q714 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q721 := Oom.fuse_cancel _ _ _ _ _ _ q720 q703 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q722 := Oom.fuse_both _ _ _ _ _ _ q721 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                      have q725 := fun (q723 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q714 (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)))) => Oom.Laws.L_leRow _ _
                                                        (Scale.k_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q714 _ _ rfl) q723)
                                                      have q726 := Oom.fuse_left _ _ _ _ _ _ q2 (Oom.L 1) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q727 := Oom.fuse_cancel _ _ _ _ _ _ q726 q714 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q728 := Oom.fuse_both _ _ _ _ _ _ q727 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q729 := Oom.fuse_cancel _ _ _ _ _ _ q17 (Oom.L 1) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q730 := Oom.fuse_both _ _ _ _ _ _ q729 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q731 := Oom.fuse_pos _ _ _ _ _ _ q730 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 1 rfl 0 (@Eq.refl Bool true)))
                                                      have q732 := Oom.fuse_neg _ _ _ _ _ _ q728 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q731
                                                      have q733 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q725 q732)
                                                      have q734 := Oom.fuse_left _ _ _ _ _ _ q17 (Oom.L 2) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q735 := Oom.fuse_cancel _ _ _ _ _ _ q734 q714 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q736 := Oom.fuse_both _ _ _ _ _ _ q735 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                                                      have q737 := Oom.fuse_cancel _ _ _ _ _ _ q17 (Oom.L 2) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q738 := Oom.fuse_both _ _ _ _ _ _ q737 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                                      have q739 := Oom.fuse_pos _ _ _ _ _ _ q738 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 2 rfl 1 (@Eq.refl Bool true)))
                                                      have q740 := Oom.fuse_pos _ _ _ _ _ _ q736 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q739 q733
                                                      have q741 := Oom.fuse_neg _ _ _ _ _ _ q722 rfl rfl rfl false false q740
                                                      have q742 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2)
                                                      have q743 := Oom.fuse_cancel _ _ _ _ _ _ q742 (Oom.L 2) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q744 := Oom.fuse_both _ _ _ _ _ _ q743 Oom.dotU (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q745 := Oom.fuse_pos _ _ _ _ _ _ q744 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 2 rfl 1 (@Eq.refl Bool true)))
                                                      let q746 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 1) q703 Oom.dotZ)
                                                      have q747 := Oom.FM.Forward.constImp (Oom.Miss false q746) _ q745
                                                      have q748 := Oom.fuse_cancel _ _ _ _ _ _ q17 q714 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q749 := Oom.fuse_both _ _ _ _ _ _ q748 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                      have q750 := Oom.fuse_pos _ _ _ _ _ _ q749 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q733
                                                      have q751 := Oom.FM.Forward.constImp (Oom.Miss false q746) _ q750
                                                      have q752 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q718 q741 q747 q751)
                                                      have q753 := Oom.fuse_cancel _ _ _ _ _ _ q17 q703 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q754 := Oom.fuse_both _ _ _ _ _ _ q753 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                                      have q755 := Oom.fuse_pos _ _ _ _ _ _ q754 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q752
                                                      have q756 := Oom.binary_num _ _ (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true)
                                                      have q757 := Oom.binary_eq _ _ (Scale.p_eq c) (Binary.pow c.dp q756)
                                                      have q758 := Oom.binary_eq _ _ (Scale.h_eq c) (Binary.pow (shield 10000) q757)
                                                      have q759 := Oom.binary_eq _ _ (Scale.s_eq c) (Binary.pow c.S q756)
                                                      have q760 := Binary.div (Binary.mul (Binary.pow c.h q756) q758) (Binary.pow 4 q759)
                                                      have q761 := Oom.binary_eq _ _ (Scale.H_eq c) (Binary.pow c.dH q756)
                                                      have q762 := Oom.binary_eq _ _ (Scale.q_eq c) (Binary.div q761 (Binary.pow 20 q757))
                                                      have q763 := Binary.div (Oom.binary_eq _ _ (Scale.P_eq c) q760) q762
                                                      have q764 := Oom.binary_eq _ _ (Scale.T_eq c) (Binary.pow c.dT q756)
                                                      have q765 := Oom.fuse_left _ _ _ _ _ _ q696 q118 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q766 := Oom.fuse_right _ _ _ _ _ _ q765 q11 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                      let q767 := Oom.L (c.P / c.q)
                                                      have q768 := Oom.fuse_left _ _ _ _ _ _ q766 q767 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                      have q769 := Oom.fuse_cancel _ _ _ _ _ _ q768 q702 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q770 := Oom.fuse_both _ _ _ _ _ _ q769 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q771 := Oom.fuse_left _ _ _ _ _ _ q685 q9 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q772 := Oom.fuse_left _ _ _ _ _ _ q771 q118 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                      have q773 := Oom.fuse_cancel _ _ _ _ _ _ q772 q11 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q774 := Oom.fuse_cancel _ _ _ _ _ _ q773 q767 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q775 := Oom.fuse_both _ _ _ _ _ _ q774 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      let q777 := Oom.L c.q
                                                      have q780 := fun (q776 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q767 (Oom.dot (Int.ofNat 1) q777 (Oom.dot (Int.negSucc 0) q117 Oom.dotZ)))))
                                                        (q778 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q777 Oom.dotZ))) => Oom.Laws.L_div_exact _ _ _ rfl (Oom.binary_eq _ _ (Scale.P_eq c) q760) q762
                                                        (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q767 _ _ _ (@Oom.Order.step _ _ q117 q777 _ _ rfl) rfl) q776) q778
                                                      have q781 := Oom.fuse_right _ _ _ _ _ _ q695 q11 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q782 := Oom.fuse_left _ _ _ _ _ _ q781 q117 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                      have q783 := Oom.fuse_left _ _ _ _ _ _ q782 q777 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                      have q784 := Oom.fuse_cancel _ _ _ _ _ _ q783 q767 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q785 := Oom.fuse_both _ _ _ _ _ _ q784 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q786 := Oom.fuse_both _ _ _ _ _ _ q676 q5 (Int.ofNat 10020) (Int.negSucc 19) (Int.ofNat 10000) rfl
                                                      have q787 := Oom.fuse_cancel _ _ _ _ _ _ q786 q7 (Int.negSucc 9) (Int.ofNat 10) rfl
                                                      have q788 := Oom.fuse_left _ _ _ _ _ _ q787 q11 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                      have q789 := Oom.fuse_left _ _ _ _ _ _ q788 q117 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                      have q790 := Oom.fuse_cancel _ _ _ _ _ _ q789 q777 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      have q791 := Oom.fuse_both _ _ _ _ _ _ q790 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q792 := Oom.fuse_cancel _ _ _ _ _ _ q630 q5 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                                                      have q793 := Oom.fuse_cancel _ _ _ _ _ _ q792 q11 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      have q794 := Oom.fuse_cancel _ _ _ _ _ _ q793 q117 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q795 := Oom.fuse_both _ _ _ _ _ _ q794 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q798 := fun (q796 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q117 q160))) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@Oom.eq_bwd _ _ (Scale.P_eq c)))
                                                        (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q152 q117 _ q160 rfl) q796)
                                                      have q799 := Oom.fuse_right _ _ _ _ _ _ q651 q5 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                                                      have q800 := Oom.fuse_right _ _ _ _ _ _ q799 q11 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q801 := Oom.fuse_left _ _ _ _ _ _ q800 q152 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                      have q802 := Oom.fuse_cancel _ _ _ _ _ _ q801 q117 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q803 := Oom.fuse_both _ _ _ _ _ _ q802 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      let q806 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q157 Oom.dotZ)
                                                      have q808 := fun (q804 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q152 (Oom.dot (Int.ofNat 1) q157 q180)))) (q805 : Oom.Miss false q806) =>
                                                        Oom.Laws.L_div_exact _ _ _ rfl (Binary.mul (Binary.pow c.h q756) q758) (Binary.pow 4 q759) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q152 _ _ _
                                                        (@Oom.Order.step _ _ q158 q157 _ q180 rfl) rfl) q804) q805
                                                      have q809 := Oom.fuse_left _ _ _ _ _ _ q800 q158 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q810 := Oom.fuse_left _ _ _ _ _ _ q809 q157 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                      have q811 := Oom.fuse_cancel _ _ _ _ _ _ q810 q152 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q812 := Oom.fuse_both _ _ _ _ _ _ q811 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q813 := Oom.fuse_left _ _ _ _ _ _ q630 q5 (Int.ofNat 10000) (Int.ofNat 10000) rfl
                                                      have q814 := Oom.fuse_left _ _ _ _ _ _ q813 q11 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q815 := Oom.fuse_left _ _ _ _ _ _ q814 q158 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                      have q816 := Oom.fuse_cancel _ _ _ _ _ _ q815 q157 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q817 := Oom.fuse_both _ _ _ _ _ _ q816 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q818 := Oom.fuse_cancel _ _ _ _ _ _ q17 q5 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                                                      have q819 := Oom.fuse_cancel _ _ _ _ _ _ q818 q11 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      have q820 := Oom.fuse_cancel _ _ _ _ _ _ q819 q158 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q821 := Oom.fuse_both _ _ _ _ _ _ q820 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      let q823 := Oom.dot (Int.negSucc 0) q178 Oom.dotZ
                                                      have q827 := fun (q822 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q158 (Oom.dot (Int.negSucc 0) q177 q823)))) (q824 : Oom.Miss false (Oom.dot
                                                        (Int.negSucc 0) Oom.dotU q823)) (q825 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q177 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl
                                                        (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q158 _ _ _ (@Oom.Order.step _ _ q178 q177 _ q823 rfl) rfl) q822) q824 q825
                                                      have q828 := Oom.fuse_right _ _ _ _ _ _ q2 q5 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                                                      have q829 := Oom.fuse_right _ _ _ _ _ _ q828 q11 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q830 := Oom.fuse_left _ _ _ _ _ _ q829 q178 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q831 := Oom.fuse_left _ _ _ _ _ _ q830 q177 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                      have q832 := Oom.fuse_cancel _ _ _ _ _ _ q831 q158 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q833 := Oom.fuse_both _ _ _ _ _ _ q832 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q834 := Oom.fuse_left _ _ _ _ _ _ q818 q11 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q835 := Oom.fuse_left _ _ _ _ _ _ q834 q178 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q836 := Oom.fuse_cancel _ _ _ _ _ _ q835 q177 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q837 := Oom.fuse_both _ _ _ _ _ _ q836 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q838 := Oom.fuse_cancel _ _ _ _ _ _ q17 q11 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      have q839 := Oom.fuse_cancel _ _ _ _ _ _ q838 q178 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q840 := Oom.fuse_both _ _ _ _ _ _ q839 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q841 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q178 (Oom.dot (Int.negSucc 0) q11 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ q150))
                                                      have q842 := Oom.fuse_pos _ _ _ _ _ _ q840 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q841
                                                      have q845 := fun (q843 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q177 q350))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.h_eq c)))
                                                        (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q204 q177 _ q350 rfl) q843)
                                                      have q846 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.p ^ shield 10000)) _ (shield_eq 10000) (@Eq.refl Bool true)
                                                      have q847 := Oom.fuse_right _ _ _ _ _ _ q200 q5 (Int.negSucc 9999) (Int.ofNat 1) rfl
                                                      have q848 := Oom.fuse_left _ _ _ _ _ _ q847 q202 (Int.negSucc 9999) (Int.negSucc 0) rfl
                                                      have q849 := Oom.fuse_cancel _ _ _ _ _ _ q848 q204 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q850 := Oom.fuse_both _ _ _ _ _ _ q849 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q853 := fun (q851 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q202 (Oom.dot (Int.negSucc 0) q209 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                                                        (Oom.eq_bwd _ _ (Scale.p_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q209 q202 _ _ rfl) q851)
                                                      have q854 := Oom.fuse_right _ _ _ _ _ _ q2 q5 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q855 := Oom.fuse_left _ _ _ _ _ _ q854 q209 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q856 := Oom.fuse_cancel _ _ _ _ _ _ q855 q202 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q857 := Oom.fuse_both _ _ _ _ _ _ q856 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q858 := Oom.fuse_cancel _ _ _ _ _ _ q17 q5 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      have q859 := Oom.fuse_cancel _ _ _ _ _ _ q858 q209 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q860 := Oom.fuse_both _ _ _ _ _ _ q859 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q861 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q209 (Oom.dot (Int.negSucc 0) q5 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ
                                                        (2 ^ c.dp)))
                                                      have q862 := Oom.fuse_pos _ _ _ _ _ _ q860 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q861
                                                      have q863 := Oom.fuse_neg _ _ _ _ _ _ q857 rfl rfl rfl false false q862
                                                      have q864 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q853 q863)
                                                      have q865 := Oom.fuse_cancel _ _ _ _ _ _ q858 q202 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q866 := Oom.fuse_both _ _ _ _ _ _ q865 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q867 := Oom.fuse_pos _ _ _ _ _ _ q866 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q864
                                                      have q868 := Oom.fuse_neg _ _ _ _ _ _ q850 rfl rfl rfl false false q867
                                                      have q869 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q204 (Oom.dot (Int.negSucc 9999) q202 Oom.dotZ)))) _ q846 q868
                                                      have q870 := Oom.fuse_cancel _ _ _ _ _ _ q818 q204 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q871 := Oom.fuse_both _ _ _ _ _ _ q870 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q872 := Oom.fuse_pos _ _ _ _ _ _ q871 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q869)
                                                      have q873 := Oom.fuse_left _ _ _ _ _ _ q828 q204 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q874 := Oom.fuse_cancel _ _ _ _ _ _ q873 q177 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q875 := Oom.fuse_both _ _ _ _ _ _ q874 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q876 := Oom.fuse_neg _ _ _ _ _ _ q875 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q872
                                                      have q877 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q845 q876)
                                                      have q878 := Oom.fuse_pos _ _ _ _ _ _ q837 rfl rfl rfl true _ q842 q877
                                                      have q879 := Oom.fuse_neg _ _ _ _ _ _ q833 rfl rfl rfl false false q878
                                                      have q880 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                                                      have q881 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                      have q882 := Oom.fuse_right _ _ _ _ _ _ q880 q3 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) q881
                                                      have q883 := Oom.fuse_cancel _ _ _ _ _ _ q882 q5 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q884 := Oom.fuse_both _ _ _ _ _ _ q883 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                      have q885 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                                        (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                      have q886 := Oom.fuse_cancel _ _ _ _ _ _ q885 q3 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q887 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                      have q888 := Oom.fuse_both _ _ _ _ _ _ q886 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                        (Int.negSucc 0) q887
                                                      have q889 := Oom.fuse_pos _ _ _ _ _ _ q888 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q325
                                                      have q890 := Oom.fuse_pos _ _ _ _ _ _ q884 rfl rfl rfl false _ q889 q345
                                                      have q891 := Oom.fuse_right _ _ _ _ _ _ q371 q5 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                                                      have q892 := Oom.fuse_cancel _ _ _ _ _ _ q891 q7 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q893 := Oom.fuse_both _ _ _ _ _ _ q892 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                      have q894 := Oom.fuse_pos _ _ _ _ _ _ q893 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q890 q400
                                                      have q895 := Oom.fuse_right _ _ _ _ _ _ q366 q7 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
                                                      have q896 := Oom.fuse_cancel _ _ _ _ _ _ q895 q9 (Int.negSucc 999999999999999999) (Int.ofNat 1) rfl
                                                      have q897 := Oom.fuse_both _ _ _ _ _ _ q896 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                      have q898 := Oom.fuse_pos _ _ _ _ _ _ q897 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q894 q416
                                                      have q899 := Oom.fuse_right _ _ _ _ _ _ q17 q9 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                                                      have q900 := Oom.fuse_cancel _ _ _ _ _ _ q899 q11 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q901 := Oom.fuse_both _ _ _ _ _ _ q900 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                      have q902 := Oom.fuse_pos _ _ _ _ _ _ q901 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q898 q432
                                                      have q903 := Oom.fuse_right _ _ _ _ _ _ q17 q11 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q904 := Oom.fuse_cancel _ _ _ _ _ _ q903 q178 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q905 := Oom.fuse_both _ _ _ _ _ _ q904 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                      have q906 := Oom.fuse_pos _ _ _ _ _ _ q905 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q902 q841
                                                      let q907 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q158 (Oom.dot (Int.negSucc 0) q11 (Oom.dot (Int.negSucc 9999) q5 Oom.dotZ)))
                                                      have q908 := Oom.FM.Forward.constImp (Oom.Miss false q907) _ q906
                                                      have q909 := Oom.fuse_right _ _ _ _ _ _ q17 q5 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                                      have q910 := Oom.fuse_cancel _ _ _ _ _ _ q909 q177 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q911 := Oom.fuse_both _ _ _ _ _ _ q910 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                      have q912 := Oom.fuse_pos _ _ _ _ _ _ q329 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q325
                                                      have q913 := Oom.fuse_pos _ _ _ _ _ _ q227 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q912 q345
                                                      have q914 := Oom.fuse_pos _ _ _ _ _ _ q911 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q913 q877
                                                      have q915 := Oom.FM.Forward.constImp (Oom.Miss false q907) _ q914
                                                      have q916 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q827 q879 q908 q915)
                                                      have q917 := Oom.fuse_pos _ _ _ _ _ _ q821 rfl rfl rfl true _ Oom.miss_zero q916
                                                      have q918 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.s ^ 4)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
                                                      have q919 := Oom.fuse_right _ _ _ _ _ _ q440 q3 (Int.ofNat 4) (Int.negSucc 0) rfl
                                                      have q920 := Oom.fuse_left _ _ _ _ _ _ q919 q442 (Int.ofNat 4) (Int.ofNat 1) rfl
                                                      have q921 := Oom.fuse_cancel _ _ _ _ _ _ q920 q157 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q922 := Oom.fuse_both _ _ _ _ _ _ q921 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q923 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.s_eq c))
                                                      have q924 := Oom.fuse_right _ _ _ _ _ _ q2 q3 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      have q925 := Oom.fuse_left _ _ _ _ _ _ q924 q447 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q926 := Oom.fuse_cancel _ _ _ _ _ _ q925 q442 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q927 := Oom.fuse_both _ _ _ _ _ _ q926 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q928 := Oom.fuse_cancel _ _ _ _ _ _ q17 q3 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q929 := Oom.fuse_cancel _ _ _ _ _ _ q928 q447 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      have q930 := Oom.fuse_both _ _ _ _ _ _ q929 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q931 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q447 (Oom.dot (Int.ofNat 1) q3 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ
                                                        (2 ^ c.S)))
                                                      have q932 := Oom.fuse_pos _ _ _ _ _ _ q930 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q931
                                                      have q933 := Oom.fuse_neg _ _ _ _ _ _ q927 rfl rfl rfl false false q932
                                                      have q934 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q442 (Oom.dot (Int.ofNat 1) q447 Oom.dotZ)))) _ q923 q933
                                                      have q935 := Oom.fuse_cancel _ _ _ _ _ _ q928 q442 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      have q936 := Oom.fuse_both _ _ _ _ _ _ q935 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q937 := Oom.fuse_pos _ _ _ _ _ _ q936 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q934)
                                                      have q938 := Oom.fuse_neg _ _ _ _ _ _ q922 rfl rfl rfl false false q937
                                                      have q939 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                      have q940 := Oom.fuse_cancel _ _ _ _ _ _ q939 q3 (Int.negSucc 3) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q941 := @Eq.refl ℤ (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                      have q942 := Oom.fuse_both _ _ _ _ _ _ q940 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                        (Int.negSucc 0) q941
                                                      have q943 := Oom.fuse_pos _ _ _ _ _ _ q942 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q325
                                                      have q944 := Oom.fuse_cancel _ _ _ _ _ _ q651 q157 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q945 := Oom.fuse_both _ _ _ _ _ _ q944 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                      have q946 := Oom.fuse_neg _ _ _ _ _ _ q945 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q943
                                                      have q947 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q157 (Oom.dot (Int.ofNat 4) q442 Oom.dotZ))))
                                                        (Oom.Miss false q806) _ q918 q938 q946
                                                      have q948 := Oom.fuse_pos _ _ _ _ _ _ q817 rfl rfl rfl true _ q917 (Oom.FM.Forward.toHolds _ _ q947)
                                                      have q949 := Oom.fuse_neg _ _ _ _ _ _ q812 rfl rfl rfl false false q948
                                                      have q950 := Oom.fuse_right _ _ _ _ _ _ q17 q3 (Int.negSucc 3) (Int.negSucc 3) rfl
                                                      have q951 := Oom.fuse_cancel _ _ _ _ _ _ q950 q157 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q952 := Oom.fuse_both _ _ _ _ _ _ q951 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                      have q953 := Oom.fuse_pos _ _ _ _ _ _ q942 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q325
                                                      have q954 := Oom.fuse_pos _ _ _ _ _ _ q952 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q953 (Oom.FM.Forward.toHolds _ _ q465)
                                                      let q955 := Oom.dot (Int.ofNat 4) q3 Oom.dotZ
                                                      have q956 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q152 (Oom.dot (Int.negSucc 0) q11 (Oom.dot
                                                        (Int.negSucc 9999) q5 q955))))) _ q954
                                                      have q957 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q808 q949 q956)
                                                      have q958 := Oom.fuse_cancel _ _ _ _ _ _ q793 q152 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q959 := Oom.fuse_both _ _ _ _ _ _ q958 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q960 := Oom.fuse_pos _ _ _ _ _ _ q959 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q957
                                                      have q961 := Oom.fuse_neg _ _ _ _ _ _ q803 rfl rfl rfl false false q960
                                                      have q962 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q798 q961)
                                                      have q963 := Oom.fuse_pos _ _ _ _ _ _ q795 rfl rfl rfl true _ Oom.miss_zero q962
                                                      have q964 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.q_eq c))
                                                      have q965 := Oom.fuse_right _ _ _ _ _ _ q2 q5 (Int.negSucc 19) (Int.ofNat 20) rfl
                                                      have q966 := Oom.fuse_right _ _ _ _ _ _ q965 q7 (Int.ofNat 10) (Int.negSucc 9) rfl
                                                      let q967 := c.p ^ 20
                                                      let q968 := Oom.L (c.H / q967)
                                                      have q969 := Oom.fuse_left _ _ _ _ _ _ q966 q968 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q970 := Oom.fuse_cancel _ _ _ _ _ _ q969 q777 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q971 := Oom.fuse_both _ _ _ _ _ _ q970 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q972 := Oom.fuse_cancel _ _ _ _ _ _ q17 q5 (Int.ofNat 20) (Int.negSucc 19) rfl
                                                      have q973 := Oom.fuse_cancel _ _ _ _ _ _ q972 q7 (Int.negSucc 9) (Int.ofNat 10) rfl
                                                      have q974 := Oom.fuse_cancel _ _ _ _ _ _ q973 q968 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      have q975 := Oom.fuse_both _ _ _ _ _ _ q974 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      let q977 := Oom.L q967
                                                      let q979 := Oom.dot (Int.negSucc 0) q968 Oom.dotZ
                                                      have q980 := Oom.Laws.L_div_up _ _ _ (@Eq.refl ℕ (c.H / q967))
                                                      have q982 := fun (q976 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q968 (Oom.dot (Int.negSucc 0) q977 (Oom.dot (Int.ofNat 1) q52 Oom.dotZ)))))
                                                        (q978 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q979)) => And.left q980 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q968 _ _ _
                                                        (@Oom.Order.step _ _ q52 q977 _ _ rfl) rfl) q976) q978
                                                      have q983 := Oom.fuse_left _ _ _ _ _ _ q966 q52 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q984 := Oom.fuse_left _ _ _ _ _ _ q983 q977 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                      have q985 := Oom.fuse_cancel _ _ _ _ _ _ q984 q968 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q986 := Oom.fuse_both _ _ _ _ _ _ q985 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q987 := Oom.fuse_left _ _ _ _ _ _ q972 q7 (Int.negSucc 9) (Int.negSucc 9) rfl
                                                      have q988 := Oom.fuse_left _ _ _ _ _ _ q987 q52 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q989 := Oom.fuse_cancel _ _ _ _ _ _ q988 q977 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q990 := Oom.fuse_both _ _ _ _ _ _ q989 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q991 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.H_eq c))
                                                      have q992 := Oom.fuse_right _ _ _ _ _ _ q2 q7 (Int.ofNat 10) (Int.negSucc 9) rfl
                                                      have q993 := Oom.fuse_left _ _ _ _ _ _ q992 q66 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q994 := Oom.fuse_cancel _ _ _ _ _ _ q993 q52 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q995 := Oom.fuse_both _ _ _ _ _ _ q994 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q996 := Oom.Laws.V_le _ _ (Oom.eq_le _ _ (Scale.dH_eq c))
                                                      have q997 := Oom.fuse_cancel _ _ _ _ _ _ q17 q7 (Int.negSucc 9) (Int.ofNat 10) rfl
                                                      have q998 := Oom.fuse_cancel _ _ _ _ _ _ q997 q75 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      have q999 := Oom.fuse_both _ _ _ _ _ _ q998 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q1000 := Oom.Laws.V_mul_l_up _ _ _ (@Eq.refl ℕ (10 * c.dJ)) _ (@Eq.refl ℕ 10)
                                                      have q1001 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q75 (Oom.dot (Int.ofNat 10) q7 Oom.dotZ))) q1000
                                                      have q1002 := Oom.fuse_pos _ _ _ _ _ _ q999 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1001
                                                      have q1003 := Oom.fuse_left _ _ _ _ _ _ q992 q75 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q1004 := Oom.fuse_cancel _ _ _ _ _ _ q1003 q74 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q1005 := Oom.fuse_both _ _ _ _ _ _ q1004 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q1006 := Oom.fuse_neg _ _ _ _ _ _ q1005 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1002
                                                      have q1007 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q74 (Oom.dot (Int.ofNat 1) q75 Oom.dotZ)))) _ q996 q1006
                                                      have q1008 := Oom.fuse_cancel _ _ _ _ _ _ q997 q74 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      have q1009 := Oom.fuse_both _ _ _ _ _ _ q1008 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q1010 := Oom.fuse_pos _ _ _ _ _ _ q1009 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1007)
                                                      have q1011 := Oom.fuse_left _ _ _ _ _ _ q992 q74 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q1012 := Oom.fuse_cancel _ _ _ _ _ _ q1011 q66 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q1013 := Oom.fuse_both _ _ _ _ _ _ q1012 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q1014 := Oom.fuse_neg _ _ _ _ _ _ q1013 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1010
                                                      have q1015 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q66 (Oom.dot (Int.ofNat 1) q74 Oom.dotZ)))) _ (Oom.Laws.L_powTwo_up _ _
                                                        (@Eq.refl ℕ (2 ^ c.dH))) q1014
                                                      have q1016 := Oom.fuse_cancel _ _ _ _ _ _ q997 q66 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      have q1017 := Oom.fuse_both _ _ _ _ _ _ q1016 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q1018 := Oom.fuse_pos _ _ _ _ _ _ q1017 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1015)
                                                      have q1019 := Oom.fuse_neg _ _ _ _ _ _ q995 rfl rfl rfl false false q1018
                                                      have q1020 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q52 (Oom.dot (Int.ofNat 1) q66 Oom.dotZ)))) _ q991 q1019
                                                      have q1021 := Oom.fuse_cancel _ _ _ _ _ _ q997 q52 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      have q1022 := Oom.fuse_both _ _ _ _ _ _ q1021 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q1023 := Oom.fuse_pos _ _ _ _ _ _ q1022 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1020)
                                                      have q1024 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ q967) _ (@Eq.refl ℕ 20) (@Eq.refl Bool true)
                                                      have q1025 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 20)
                                                      have q1026 := Oom.fuse_right _ _ _ _ _ _ q1025 q5 (Int.negSucc 19) (Int.ofNat 1) rfl
                                                      have q1027 := Oom.fuse_left _ _ _ _ _ _ q1026 q202 (Int.negSucc 19) (Int.negSucc 0) rfl
                                                      have q1028 := Oom.fuse_cancel _ _ _ _ _ _ q1027 q977 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q1029 := Oom.fuse_both _ _ _ _ _ _ q1028 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q1030 := Oom.fuse_neg _ _ _ _ _ _ q1029 rfl rfl rfl false false q867
                                                      have q1031 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q977 (Oom.dot (Int.negSucc 19) q202 Oom.dotZ)))) _ q1024 q1030
                                                      have q1032 := Oom.fuse_pos _ _ _ _ _ _ q990 rfl rfl rfl true _ q1023 (Oom.FM.Forward.toHolds _ _ q1031)
                                                      have q1033 := Oom.fuse_neg _ _ _ _ _ _ q986 rfl rfl rfl false false q1032
                                                      have q1034 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10) (Int.ofNat 1)
                                                      have q1035 := Oom.fuse_both _ _ _ _ _ _ q1034 q5 (Int.ofNat 20) (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999979) rfl
                                                      have q1036 := Oom.fuse_cancel _ _ _ _ _ _ q1035 q7 (Int.negSucc 9) (Int.ofNat 1) rfl
                                                      have q1037 := Oom.fuse_both _ _ _ _ _ _ q1036 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                      have q1038 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9999999999999999980) (Int.ofNat 1)
                                                      have q1039 := Oom.fuse_right _ _ _ _ _ _ q1038 q3 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999979999999999999999999) rfl
                                                      have q1040 := Oom.fuse_cancel _ _ _ _ _ _ q1039 q5 (Int.negSucc 9999999999999999979) (Int.ofNat 1) rfl
                                                      have q1041 := Oom.fuse_both _ _ _ _ _ _ q1040 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                      have q1042 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9999999999999999980000000000000000000)
                                                        (Int.ofNat 9999999999999999980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                      have q1043 := Oom.fuse_cancel _ _ _ _ _ _ q1042 q3 (Int.negSucc 9999999999999999979999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q1044 := @Eq.refl ℤ (Int.negSucc 9999999999999999980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                      have q1045 := Oom.fuse_both _ _ _ _ _ _ q1043 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                        (Int.negSucc 0) q1044
                                                      have q1046 := Oom.fuse_pos _ _ _ _ _ _ q1045 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q325
                                                      have q1047 := Oom.fuse_pos _ _ _ _ _ _ q1041 rfl rfl rfl true _ q1046 q345
                                                      have q1048 := Oom.fuse_pos _ _ _ _ _ _ q1037 rfl rfl rfl true _ q1047 q400
                                                      have q1049 := Oom.fuse_cancel _ _ _ _ _ _ q966 q968 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q1050 := Oom.fuse_both _ _ _ _ _ _ q1049 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                      have q1051 := Oom.fuse_neg _ _ _ _ _ _ q1050 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1048
                                                      have q1052 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q982 q1033 q1051)
                                                      have q1053 := Oom.fuse_pos _ _ _ _ _ _ q975 rfl rfl rfl true _ Oom.miss_zero q1052
                                                      have q1054 := Oom.fuse_neg _ _ _ _ _ _ q971 rfl rfl rfl false false q1053
                                                      have q1055 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q777 (Oom.dot (Int.ofNat 1) q968 Oom.dotZ)))) _ q964 q1054
                                                      have q1056 := Oom.fuse_pos _ _ _ _ _ _ q791 rfl rfl rfl true _ q963 (Oom.FM.Forward.toHolds _ _ q1055)
                                                      have q1057 := Oom.fuse_neg _ _ _ _ _ _ q785 rfl rfl rfl false false q1056
                                                      have q1058 := Oom.fuse_right _ _ _ _ _ _ q17 q5 (Int.ofNat 20) (Int.ofNat 20) rfl
                                                      have q1059 := Oom.fuse_right _ _ _ _ _ _ q1058 q7 (Int.negSucc 9) (Int.negSucc 9) rfl
                                                      have q1060 := Oom.fuse_cancel _ _ _ _ _ _ q1059 q777 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q1061 := Oom.fuse_both _ _ _ _ _ _ q1060 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                      have q1064 := fun (q1062 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q777 q979))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.q_eq c)))
                                                        (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q968 q777 _ q979 rfl) q1062)
                                                      have q1065 := Oom.fuse_right _ _ _ _ _ _ q2 q5 (Int.ofNat 20) (Int.negSucc 19) rfl
                                                      have q1066 := Oom.fuse_right _ _ _ _ _ _ q1065 q7 (Int.negSucc 9) (Int.ofNat 10) rfl
                                                      have q1067 := Oom.fuse_left _ _ _ _ _ _ q1066 q968 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q1068 := Oom.fuse_cancel _ _ _ _ _ _ q1067 q777 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q1069 := Oom.fuse_both _ _ _ _ _ _ q1068 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q1070 := Oom.fuse_cancel _ _ _ _ _ _ q17 q5 (Int.negSucc 19) (Int.ofNat 20) rfl
                                                      have q1071 := Oom.fuse_cancel _ _ _ _ _ _ q1070 q7 (Int.ofNat 10) (Int.negSucc 9) rfl
                                                      have q1072 := Oom.fuse_cancel _ _ _ _ _ _ q1071 q968 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q1073 := Oom.fuse_both _ _ _ _ _ _ q1072 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      let q1076 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q977 Oom.dotZ)
                                                      have q1078 := fun (q1074 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q968 (Oom.dot (Int.ofNat 1) q977 (Oom.dot (Int.negSucc 0) q52 Oom.dotZ)))))
                                                        (q1075 : Oom.Miss false q1076) => Oom.Laws.L_div_exact _ _ _ rfl q761 (Binary.pow 20 q757) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q968 _ _ _
                                                        (@Oom.Order.step _ _ q52 q977 _ _ rfl) rfl) q1074) q1075
                                                      have q1079 := Oom.fuse_left _ _ _ _ _ _ q1066 q52 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q1080 := Oom.fuse_left _ _ _ _ _ _ q1079 q977 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                      have q1081 := Oom.fuse_cancel _ _ _ _ _ _ q1080 q968 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q1082 := Oom.fuse_both _ _ _ _ _ _ q1081 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q1083 := Oom.fuse_left _ _ _ _ _ _ q1070 q7 (Int.ofNat 10) (Int.ofNat 10) rfl
                                                      have q1084 := Oom.fuse_left _ _ _ _ _ _ q1083 q52 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q1085 := Oom.fuse_cancel _ _ _ _ _ _ q1084 q977 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q1086 := Oom.fuse_both _ _ _ _ _ _ q1085 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q1087 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ q967) _ (@Eq.refl ℕ 20) (@Eq.refl Bool true)
                                                      have q1088 := Oom.fuse_right _ _ _ _ _ _ q1025 q5 (Int.ofNat 20) (Int.negSucc 0) rfl
                                                      have q1089 := Oom.fuse_left _ _ _ _ _ _ q1088 q202 (Int.ofNat 20) (Int.ofNat 1) rfl
                                                      have q1090 := Oom.fuse_cancel _ _ _ _ _ _ q1089 q977 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q1091 := Oom.fuse_both _ _ _ _ _ _ q1090 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q1092 := Oom.fuse_neg _ _ _ _ _ _ q1091 rfl rfl rfl false false q222
                                                      have q1093 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 20) (Int.ofNat 1)
                                                      have q1094 := Oom.fuse_right _ _ _ _ _ _ q1093 q3 (Int.negSucc 999999999999999999) (Int.negSucc 19999999999999999999) rfl
                                                      have q1095 := Oom.fuse_cancel _ _ _ _ _ _ q1094 q5 (Int.negSucc 19) (Int.ofNat 1) rfl
                                                      have q1096 := Oom.fuse_both _ _ _ _ _ _ q1095 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                      have q1097 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 20000000000000000000)
                                                        (Int.ofNat 20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                      have q1098 := Oom.fuse_cancel _ _ _ _ _ _ q1097 q3 (Int.negSucc 19999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q1099 := @Eq.refl ℤ (Int.negSucc 20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                      have q1100 := Oom.fuse_both _ _ _ _ _ _ q1098 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                        (Int.negSucc 0) q1099
                                                      have q1101 := Oom.fuse_pos _ _ _ _ _ _ q1100 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q325
                                                      have q1102 := Oom.fuse_pos _ _ _ _ _ _ q1096 rfl rfl rfl true _ q1101 q345
                                                      have q1103 := Oom.fuse_cancel _ _ _ _ _ _ q1065 q977 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q1104 := Oom.fuse_both _ _ _ _ _ _ q1103 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                      have q1105 := Oom.fuse_neg _ _ _ _ _ _ q1104 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1102
                                                      have q1106 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q977 (Oom.dot (Int.ofNat 20) q202 Oom.dotZ))))
                                                        (Oom.Miss false q1076) _ q1087 q1092 q1105
                                                      have q1107 := Oom.fuse_pos _ _ _ _ _ _ q1086 rfl rfl rfl true _ q104 (Oom.FM.Forward.toHolds _ _ q1106)
                                                      have q1108 := Oom.fuse_neg _ _ _ _ _ _ q1082 rfl rfl rfl false false q1107
                                                      have q1109 := Oom.fuse_right _ _ _ _ _ _ q17 q5 (Int.negSucc 19) (Int.negSucc 19) rfl
                                                      have q1110 := Oom.fuse_cancel _ _ _ _ _ _ q1109 q977 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q1111 := Oom.fuse_both _ _ _ _ _ _ q1110 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                      have q1112 := Oom.fuse_pos _ _ _ _ _ _ q1100 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q325
                                                      have q1113 := Oom.fuse_pos _ _ _ _ _ _ q1096 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1112 q345
                                                      have q1114 := Oom.fuse_pos _ _ _ _ _ _ q1111 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1113 (Oom.FM.Forward.toHolds _ _ q1031)
                                                      have q1115 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q968 (Oom.dot (Int.negSucc 9) q7 (Oom.dot
                                                        (Int.ofNat 20) q5 Oom.dotZ))))) _ q1114
                                                      have q1116 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1078 q1108 q1115)
                                                      have q1117 := Oom.fuse_pos _ _ _ _ _ _ q1073 rfl rfl rfl true _ Oom.miss_zero q1116
                                                      have q1118 := Oom.fuse_neg _ _ _ _ _ _ q1069 rfl rfl rfl false false q1117
                                                      have q1119 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1064 q1118)
                                                      have q1120 := Oom.fuse_pos _ _ _ _ _ _ q1045 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q325
                                                      have q1121 := Oom.fuse_pos _ _ _ _ _ _ q1041 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1120 q345
                                                      have q1122 := Oom.fuse_pos _ _ _ _ _ _ q1037 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1121 q400
                                                      have q1123 := Oom.fuse_pos _ _ _ _ _ _ q1061 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1122 q1119
                                                      let q1124 := Oom.dot (Int.ofNat 10) q7 (Oom.dot (Int.negSucc 10019) q5 q955)
                                                      have q1125 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q767 (Oom.dot (Int.negSucc 0) q11 q1124)))) _ q1123
                                                      have q1126 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q780 q1057 q1125)
                                                      have q1127 := Oom.fuse_pos _ _ _ _ _ _ q775 rfl rfl rfl true _ q148 q1126
                                                      have q1128 := Oom.fuse_neg _ _ _ _ _ _ q770 rfl rfl rfl false false q1127
                                                      have q1129 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                        (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                      have q1130 := Oom.fuse_cancel _ _ _ _ _ _ q1129 q3 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q1131 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                      have q1132 := Oom.fuse_both _ _ _ _ _ _ q1130 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                        (Int.negSucc 0) q1131
                                                      have q1133 := Oom.fuse_pos _ _ _ _ _ _ q1132 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q325
                                                      have q1134 := Oom.fuse_right _ _ _ _ _ _ q371 q3 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                                                      have q1135 := Oom.fuse_cancel _ _ _ _ _ _ q1134 q5 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q1136 := Oom.fuse_both _ _ _ _ _ _ q1135 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                      have q1137 := Oom.fuse_pos _ _ _ _ _ _ q1136 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1133 q345
                                                      have q1138 := Oom.fuse_right _ _ _ _ _ _ q366 q5 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
                                                      have q1139 := Oom.fuse_cancel _ _ _ _ _ _ q1138 q7 (Int.negSucc 999999999999999999) (Int.ofNat 1) rfl
                                                      have q1140 := Oom.fuse_both _ _ _ _ _ _ q1139 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                      have q1141 := Oom.fuse_pos _ _ _ _ _ _ q1140 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1137 q400
                                                      have q1142 := Oom.fuse_right _ _ _ _ _ _ q17 q7 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                                                      have q1143 := Oom.fuse_cancel _ _ _ _ _ _ q1142 q9 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q1144 := Oom.fuse_both _ _ _ _ _ _ q1143 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                      have q1145 := Oom.fuse_pos _ _ _ _ _ _ q1144 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1141 q416
                                                      have q1148 := fun (q1146 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q118 (Oom.dot (Int.negSucc 0) q135 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                                                        (Oom.eq_bwd _ _ (Scale.T_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q135 q118 _ _ rfl) q1146)
                                                      have q1149 := Oom.fuse_right _ _ _ _ _ _ q2 q9 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q1150 := Oom.fuse_left _ _ _ _ _ _ q1149 q135 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q1151 := Oom.fuse_cancel _ _ _ _ _ _ q1150 q118 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q1152 := Oom.fuse_both _ _ _ _ _ _ q1151 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q1153 := Oom.fuse_cancel _ _ _ _ _ _ q17 q9 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      have q1154 := Oom.fuse_cancel _ _ _ _ _ _ q1153 q135 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q1155 := Oom.fuse_both _ _ _ _ _ _ q1154 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q1156 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q135 (Oom.dot (Int.negSucc 0) q9 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ
                                                        (2 ^ c.dT)))
                                                      have q1157 := Oom.fuse_pos _ _ _ _ _ _ q1155 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1156
                                                      have q1158 := Oom.fuse_neg _ _ _ _ _ _ q1152 rfl rfl rfl false false q1157
                                                      have q1159 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1148 q1158)
                                                      have q1160 := Oom.fuse_right _ _ _ _ _ _ q17 q9 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q1161 := Oom.fuse_cancel _ _ _ _ _ _ q1160 q118 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q1162 := Oom.fuse_both _ _ _ _ _ _ q1161 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                      have q1163 := Oom.fuse_pos _ _ _ _ _ _ q1162 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1145 q1159
                                                      let q1164 := Oom.dot (Int.negSucc 0) q11 (Oom.dot (Int.ofNat 1) q9 q1124)
                                                      have q1165 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q702 q1164))) _ q1163
                                                      have q1166 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q702 (Oom.dot (Int.negSucc 0) q767 (Oom.dot (Int.ofNat 1) q118 Oom.dotZ)))))
                                                        (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q118 Oom.dotZ))) _ (Oom.Laws.L_div_exact _ _ _ rfl q763 q764) q1128 q1165
                                                      have q1167 := Oom.fuse_left _ _ _ _ _ _ q687 q703 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q1168 := Oom.fuse_cancel _ _ _ _ _ _ q1167 q702 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q1169 := Oom.fuse_both _ _ _ _ _ _ q1168 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                      have q1170 := Oom.fuse_pos _ _ _ _ _ _ q1169 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q755 (Oom.FM.Forward.toHolds _ _ q1166)
                                                      have q1171 := Oom.fuse_neg _ _ _ _ _ _ q712 rfl rfl rfl false false q1170
                                                      have q1172 := Oom.fuse_cancel _ _ _ _ _ _ q742 q703 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q1173 := Oom.fuse_both _ _ _ _ _ _ q1172 Oom.dotU (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q1174 := Oom.fuse_pos _ _ _ _ _ _ q1173 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q752
                                                      let q1175 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 1) q691 q1164)
                                                      have q1176 := Oom.FM.Forward.constImp (Oom.Miss false q1175) _ q1174
                                                      have q1177 := Oom.fuse_right _ _ _ _ _ _ q17 q3 (Int.ofNat 4) (Int.ofNat 4) rfl
                                                      have q1178 := Oom.fuse_right _ _ _ _ _ _ q1177 q5 (Int.negSucc 10019) (Int.negSucc 10019) rfl
                                                      have q1179 := Oom.fuse_right _ _ _ _ _ _ q1178 q7 (Int.ofNat 10) (Int.ofNat 10) rfl
                                                      have q1180 := Oom.fuse_right _ _ _ _ _ _ q1179 q9 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                      have q1181 := Oom.fuse_right _ _ _ _ _ _ q1180 q11 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q1182 := Oom.fuse_cancel _ _ _ _ _ _ q1181 q702 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q1183 := Oom.fuse_both _ _ _ _ _ _ q1182 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                      have q1184 := Oom.fuse_left _ _ _ _ _ _ q35 q5 (Int.negSucc 10019) (Int.negSucc 10019) rfl
                                                      have q1185 := Oom.fuse_left _ _ _ _ _ _ q1184 q7 (Int.ofNat 10) (Int.ofNat 10) rfl
                                                      have q1186 := Oom.fuse_both _ _ _ _ _ _ q1185 q9 (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999998) (@Eq.refl ℤ (Int.negSucc 999999999999999998))
                                                      have q1187 := Oom.fuse_cancel _ _ _ _ _ _ q1186 q11 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q1188 := Oom.fuse_both _ _ _ _ _ _ q1187 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                      have q1189 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 999999999999999999) (Int.ofNat 1)
                                                      have q1190 := Oom.fuse_left _ _ _ _ _ _ q1189 q3 (Int.ofNat 4) (Int.ofNat 4) rfl
                                                      have q1191 := Oom.fuse_left _ _ _ _ _ _ q1190 q5 (Int.negSucc 10019) (Int.negSucc 10019) rfl
                                                      have q1192 := Oom.fuse_both _ _ _ _ _ _ q1191 q7 (Int.ofNat 10) (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999998999999999999999989) rfl
                                                      have q1193 := Oom.fuse_cancel _ _ _ _ _ _ q1192 q9 (Int.negSucc 999999999999999998) (Int.ofNat 1) rfl
                                                      have q1194 := Oom.fuse_both _ _ _ _ _ _ q1193 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                      have q1195 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 999999999999999998999999999999999990) (Int.ofNat 1)
                                                      have q1196 := Oom.fuse_left _ _ _ _ _ _ q1195 q3 (Int.ofNat 4) (Int.ofNat 4) rfl
                                                      have q1197 := Oom.fuse_both _ _ _ _ _ _ q1196 q5 (Int.negSucc 10019) (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999998999999999999999990000000000000010019) rfl
                                                      have q1198 := Oom.fuse_cancel _ _ _ _ _ _ q1197 q7 (Int.negSucc 999999999999999998999999999999999989) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q1199 := Oom.fuse_both _ _ _ _ _ _ q1198 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                      have q1200 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 999999999999999998999999999999999990000000000000010020) (Int.ofNat 1)
                                                      have q1201 := @Eq.refl ℤ (Int.negSucc 999999999999999998999999999999999990000000000000010019999999999999999995)
                                                      have q1202 := Oom.fuse_both _ _ _ _ _ _ q1200 q3 (Int.ofNat 4) (Int.negSucc 999999999999999999)
                                                        (Int.negSucc 999999999999999998999999999999999990000000000000010019999999999999999995) q1201
                                                      have q1203 := Oom.fuse_cancel _ _ _ _ _ _ q1202 q5 (Int.negSucc 999999999999999998999999999999999990000000000000010019) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q1204 := Oom.fuse_both _ _ _ _ _ _ q1203 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                      have q1205 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 999999999999999998999999999999999990000000000000010019999999999999999996)
                                                        (Int.ofNat 999999999999999998999999999999999990000000000000010019999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                      have q1206 := Oom.fuse_cancel _ _ _ _ _ _ q1205 q3 (Int.negSucc 999999999999999998999999999999999990000000000000010019999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q1207 := @Eq.refl ℤ (Int.negSucc 999999999999999998999999999999999990000000000000010019999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                      have q1208 := Oom.fuse_both _ _ _ _ _ _ q1206 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                        (Int.negSucc 0) q1207
                                                      have q1209 := Oom.fuse_pos _ _ _ _ _ _ q1208 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q325
                                                      have q1210 := Oom.fuse_pos _ _ _ _ _ _ q1204 rfl rfl rfl false _ q1209 q345
                                                      have q1211 := Oom.fuse_pos _ _ _ _ _ _ q1199 rfl rfl rfl false _ q1210 q400
                                                      have q1212 := Oom.fuse_pos _ _ _ _ _ _ q1194 rfl rfl rfl false _ q1211 q416
                                                      have q1213 := Oom.fuse_pos _ _ _ _ _ _ q1188 rfl rfl rfl false _ q1212 q432
                                                      have q1214 := Oom.fuse_pos _ _ _ _ _ _ q1183 rfl rfl rfl false _ q1213 (Oom.FM.Forward.toHolds _ _ q1166)
                                                      have q1215 := Oom.FM.Forward.constImp (Oom.Miss false q1175) _ q1214
                                                      have q1216 := Oom.FM.Forward.lift3 _ _ _ _ q708 q1171 q1176 q1215
                                                      have q1217 := Oom.fuse_cancel _ _ _ _ _ _ q687 q691 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q1218 := Oom.fuse_both _ _ _ _ _ _ q1217 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q1219 := Oom.fuse_pos _ _ _ _ _ _ q1218 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1216)
                                                      have q1220 := Oom.fuse_neg _ _ _ _ _ _ q700 rfl rfl rfl false false q1219
                                                      have q1221 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q693 q1220)
                                                      have q1222 := Oom.fuse_pos _ _ _ _ _ _ q689 rfl rfl rfl true _ Oom.miss_zero q1221
                                                      let q1224 := Oom.L (c.T ^ 2 / c.p ^ 13)
                                                      have q1226 := fun (q1223 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q666 (Oom.dot (Int.negSucc 0) q1224 Oom.dotZ)))) => Oom.Laws.L_leRow _ _
                                                        (@Oom.eq_le _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q1224 q666 _ _ rfl) q1223)
                                                      have q1227 := Oom.fuse_right _ _ _ _ _ _ q2 q5 (Int.ofNat 13) (Int.negSucc 12) rfl
                                                      have q1228 := Oom.fuse_right _ _ _ _ _ _ q1227 q9 (Int.negSucc 1) (Int.ofNat 2) rfl
                                                      have q1229 := Oom.fuse_left _ _ _ _ _ _ q1228 q1224 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q1230 := Oom.fuse_cancel _ _ _ _ _ _ q1229 q666 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q1231 := Oom.fuse_both _ _ _ _ _ _ q1230 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q1232 := Oom.fuse_cancel _ _ _ _ _ _ q17 q5 (Int.negSucc 12) (Int.ofNat 13) rfl
                                                      have q1233 := Oom.fuse_cancel _ _ _ _ _ _ q1232 q9 (Int.ofNat 2) (Int.negSucc 1) rfl
                                                      have q1234 := Oom.fuse_cancel _ _ _ _ _ _ q1233 q1224 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q1235 := Oom.fuse_both _ _ _ _ _ _ q1234 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      let q1236 := Oom.L (c.p ^ 13)
                                                      have q1237 := Oom.fuse_left _ _ _ _ _ _ q1227 q1236 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q1238 := Oom.fuse_right _ _ _ _ _ _ q1237 q9 (Int.negSucc 1) (Int.ofNat 2) rfl
                                                      let q1239 := Oom.L (c.T ^ 2)
                                                      have q1240 := Oom.fuse_left _ _ _ _ _ _ q1238 q1239 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                      have q1241 := Oom.fuse_cancel _ _ _ _ _ _ q1240 q1224 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q1242 := Oom.fuse_both _ _ _ _ _ _ q1241 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q1243 := Oom.fuse_left _ _ _ _ _ _ q17 q5 (Int.negSucc 12) (Int.negSucc 12) rfl
                                                      have q1244 := Oom.fuse_left _ _ _ _ _ _ q1243 q1236 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q1245 := Oom.fuse_cancel _ _ _ _ _ _ q1244 q9 (Int.ofNat 2) (Int.negSucc 1) rfl
                                                      have q1246 := Oom.fuse_cancel _ _ _ _ _ _ q1245 q1239 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q1247 := Oom.fuse_both _ _ _ _ _ _ q1246 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q1248 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.p ^ 13)) _ (@Eq.refl ℕ 13) (@Eq.refl Bool true)
                                                      have q1249 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 13)
                                                      have q1250 := Oom.fuse_right _ _ _ _ _ _ q1249 q5 (Int.ofNat 13) (Int.negSucc 0) rfl
                                                      have q1251 := Oom.fuse_left _ _ _ _ _ _ q1250 q202 (Int.ofNat 13) (Int.ofNat 1) rfl
                                                      have q1252 := Oom.fuse_cancel _ _ _ _ _ _ q1251 q1236 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q1253 := Oom.fuse_both _ _ _ _ _ _ q1252 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q1254 := Oom.fuse_neg _ _ _ _ _ _ q1253 rfl rfl rfl false false q222
                                                      have q1255 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 13) (Int.ofNat 1)
                                                      have q1256 := Oom.fuse_right _ _ _ _ _ _ q1255 q3 (Int.negSucc 999999999999999999) (Int.negSucc 12999999999999999999) rfl
                                                      have q1257 := Oom.fuse_cancel _ _ _ _ _ _ q1256 q5 (Int.negSucc 12) (Int.ofNat 1) rfl
                                                      have q1258 := Oom.fuse_both _ _ _ _ _ _ q1257 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                      have q1259 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 13000000000000000000)
                                                        (Int.ofNat 13000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                      have q1260 := Oom.fuse_cancel _ _ _ _ _ _ q1259 q3 (Int.negSucc 12999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q1261 := @Eq.refl ℤ (Int.negSucc 13000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                      have q1262 := Oom.fuse_both _ _ _ _ _ _ q1260 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                        (Int.negSucc 0) q1261
                                                      have q1263 := Oom.fuse_pos _ _ _ _ _ _ q1262 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q325
                                                      have q1264 := Oom.fuse_pos _ _ _ _ _ _ q1258 rfl rfl rfl true _ q1263 q345
                                                      have q1265 := Oom.fuse_cancel _ _ _ _ _ _ q1227 q1236 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q1266 := Oom.fuse_both _ _ _ _ _ _ q1265 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                      have q1267 := Oom.fuse_neg _ _ _ _ _ _ q1266 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1264
                                                      let q1268 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1236 Oom.dotZ)
                                                      have q1269 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1236 (Oom.dot (Int.ofNat 13) q202 Oom.dotZ))))
                                                        (Oom.Miss false q1268) _ q1248 q1254 q1267
                                                      have q1270 := Oom.fuse_cancel _ _ _ _ _ _ q1232 q1236 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      have q1271 := Oom.fuse_both _ _ _ _ _ _ q1270 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q1272 := Oom.fuse_pos _ _ _ _ _ _ q1271 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1269)
                                                      have q1273 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.T ^ 2)) _ (@Eq.refl ℕ 2) (@Eq.refl Bool true)
                                                      have q1274 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2)
                                                      have q1275 := Oom.fuse_right _ _ _ _ _ _ q1274 q9 (Int.negSucc 1) (Int.ofNat 1) rfl
                                                      have q1276 := Oom.fuse_left _ _ _ _ _ _ q1275 q118 (Int.negSucc 1) (Int.negSucc 0) rfl
                                                      have q1277 := Oom.fuse_cancel _ _ _ _ _ _ q1276 q1239 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q1278 := Oom.fuse_both _ _ _ _ _ _ q1277 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q1279 := Oom.fuse_neg _ _ _ _ _ _ q1278 rfl rfl rfl false false (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q1153 q118 _ _ (@Eq.refl ℤ
                                                        (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero q1159)
                                                      have q1280 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1239 (Oom.dot (Int.negSucc 1) q118 Oom.dotZ)))) _ q1273 q1279
                                                      have q1281 := Oom.fuse_pos _ _ _ _ _ _ q1247 rfl rfl rfl true _ q1272 (Oom.FM.Forward.toHolds _ _ q1280)
                                                      have q1282 := Oom.fuse_neg _ _ _ _ _ _ q1242 rfl rfl rfl false false q1281
                                                      have q1283 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.p ^ 13)) _ (@Eq.refl ℕ 13) (@Eq.refl Bool true)
                                                      have q1284 := Oom.fuse_right _ _ _ _ _ _ q1249 q5 (Int.negSucc 12) (Int.ofNat 1) rfl
                                                      have q1285 := Oom.fuse_left _ _ _ _ _ _ q1284 q202 (Int.negSucc 12) (Int.negSucc 0) rfl
                                                      have q1286 := Oom.fuse_cancel _ _ _ _ _ _ q1285 q1236 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q1287 := Oom.fuse_both _ _ _ _ _ _ q1286 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q1288 := Oom.fuse_neg _ _ _ _ _ _ q1287 rfl rfl rfl false false q867
                                                      have q1289 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1236 (Oom.dot (Int.negSucc 12) q202 Oom.dotZ)))) _ q1283 q1288
                                                      have q1290 := Oom.fuse_right _ _ _ _ _ _ q17 q5 (Int.negSucc 12) (Int.negSucc 12) rfl
                                                      have q1291 := Oom.fuse_cancel _ _ _ _ _ _ q1290 q1236 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q1292 := Oom.fuse_both _ _ _ _ _ _ q1291 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                      have q1293 := Oom.fuse_pos _ _ _ _ _ _ q1262 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q325
                                                      have q1294 := Oom.fuse_pos _ _ _ _ _ _ q1258 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1293 q345
                                                      have q1295 := Oom.fuse_pos _ _ _ _ _ _ q1292 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1294 (Oom.FM.Forward.toHolds _ _ q1289)
                                                      have q1296 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1224 (Oom.dot (Int.negSucc 1) q9 (Oom.dot
                                                        (Int.ofNat 13) q5 Oom.dotZ))))) _ q1295
                                                      have q1297 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1224 (Oom.dot (Int.negSucc 0) q1239 (Oom.dot (Int.ofNat 1) q1236 Oom.dotZ)))))
                                                        (Oom.Miss false q1268) _ (@Oom.Laws.L_div_exact _ _ _ rfl (@Binary.pow _ _ q764) (@Binary.pow _ _ q757)) q1282 q1296
                                                      have q1298 := Oom.fuse_pos _ _ _ _ _ _ q1235 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1297)
                                                      have q1299 := Oom.fuse_neg _ _ _ _ _ _ q1231 rfl rfl rfl false false q1298
                                                      have q1300 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1226 q1299)
                                                      have q1301 := Oom.fuse_pos _ _ _ _ _ _ q683 rfl rfl rfl true _ q1222 q1300
                                                      have q1302 := Oom.fuse_neg _ _ _ _ _ _ q675 rfl rfl rfl false false q1301
                                                      have q1303 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 999999999999999999) (Int.ofNat 2)
                                                      have q1304 := Oom.fuse_left _ _ _ _ _ _ q1303 q3 (Int.ofNat 4) (Int.ofNat 2) rfl
                                                      have q1305 := Oom.fuse_left _ _ _ _ _ _ q1304 q5 (Int.negSucc 10019) (Int.negSucc 5009) rfl
                                                      have q1306 := Oom.fuse_both _ _ _ _ _ _ q1305 q7 (Int.ofNat 10) (Int.negSucc 999999999999999999) (Int.negSucc 499999999999999999499999999999999994) rfl
                                                      have q1307 := Oom.fuse_cancel _ _ _ _ _ _ q1306 q9 (Int.negSucc 999999999999999998) (Int.ofNat 1) rfl
                                                      have q1308 := Oom.fuse_both _ _ _ _ _ _ q1307 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                      have q1309 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 499999999999999999499999999999999995) (Int.ofNat 1)
                                                      have q1310 := Oom.fuse_left _ _ _ _ _ _ q1309 q3 (Int.ofNat 2) (Int.ofNat 2) rfl
                                                      have q1311 := Oom.fuse_both _ _ _ _ _ _ q1310 q5 (Int.negSucc 5009) (Int.negSucc 999999999999999999) (Int.negSucc 499999999999999999499999999999999995000000000000005009) rfl
                                                      have q1312 := Oom.fuse_cancel _ _ _ _ _ _ q1311 q7 (Int.negSucc 499999999999999999499999999999999994) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q1313 := Oom.fuse_both _ _ _ _ _ _ q1312 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                      have q1314 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 499999999999999999499999999999999995000000000000005010) (Int.ofNat 1)
                                                      have q1315 := @Eq.refl ℤ (Int.negSucc 499999999999999999499999999999999995000000000000005009999999999999999997)
                                                      have q1316 := Oom.fuse_both _ _ _ _ _ _ q1314 q3 (Int.ofNat 2) (Int.negSucc 999999999999999999)
                                                        (Int.negSucc 499999999999999999499999999999999995000000000000005009999999999999999997) q1315
                                                      have q1317 := Oom.fuse_cancel _ _ _ _ _ _ q1316 q5 (Int.negSucc 499999999999999999499999999999999995000000000000005009) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q1318 := Oom.fuse_both _ _ _ _ _ _ q1317 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                      have q1319 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 499999999999999999499999999999999995000000000000005009999999999999999998)
                                                        (Int.ofNat 499999999999999999499999999999999995000000000000005009999999999999999998000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                      have q1320 := Oom.fuse_cancel _ _ _ _ _ _ q1319 q3 (Int.negSucc 499999999999999999499999999999999995000000000000005009999999999999999997) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q1321 := @Eq.refl ℤ (Int.negSucc 499999999999999999499999999999999995000000000000005009999999999999999998000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                      have q1322 := Oom.fuse_both _ _ _ _ _ _ q1320 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                        (Int.negSucc 0) q1321
                                                      have q1323 := Oom.fuse_pos _ _ _ _ _ _ q1322 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q325
                                                      have q1324 := Oom.fuse_pos _ _ _ _ _ _ q1318 rfl rfl rfl false _ q1323 q345
                                                      have q1325 := Oom.fuse_pos _ _ _ _ _ _ q1313 rfl rfl rfl false _ q1324 q400
                                                      have q1326 := Oom.fuse_pos _ _ _ _ _ _ q1308 rfl rfl rfl false _ q1325 q416
                                                      have q1327 := Oom.fuse_both _ _ _ _ _ _ q1187 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 1) rfl
                                                      have q1328 := Oom.fuse_pos _ _ _ _ _ _ q1327 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1326 q432
                                                      have q1329 := Oom.fuse_cancel _ _ _ _ _ _ q1181 q667 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q1330 := Oom.fuse_both _ _ _ _ _ _ q1329 Oom.dotU (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 1) rfl
                                                      have q1331 := Oom.fuse_pos _ _ _ _ _ _ q1330 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1328 q1221
                                                      let q1332 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 1) q648 (Oom.dot (Int.negSucc 0) q11 (Oom.dot (Int.negSucc 0) q9 (Oom.dot (Int.ofNat 10) q7 (Oom.dot
                                                        (Int.negSucc 10006) q5 q955)))))
                                                      have q1333 := Oom.FM.Forward.constImp (Oom.Miss false q1332) _ q1331
                                                      have q1334 := Oom.fuse_right _ _ _ _ _ _ q17 q5 (Int.ofNat 13) (Int.ofNat 13) rfl
                                                      have q1335 := Oom.fuse_right _ _ _ _ _ _ q1334 q9 (Int.negSucc 1) (Int.negSucc 1) rfl
                                                      have q1336 := Oom.fuse_cancel _ _ _ _ _ _ q1335 q666 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q1337 := Oom.fuse_both _ _ _ _ _ _ q1336 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                      have q1338 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 1)
                                                      have q1339 := Oom.fuse_left _ _ _ _ _ _ q1338 q5 (Int.ofNat 13) (Int.ofNat 13) rfl
                                                      have q1340 := Oom.fuse_right _ _ _ _ _ _ q1339 q7 (Int.negSucc 999999999999999999) (Int.negSucc 1999999999999999999) rfl
                                                      have q1341 := Oom.fuse_cancel _ _ _ _ _ _ q1340 q9 (Int.negSucc 1) (Int.ofNat 1) rfl
                                                      have q1342 := Oom.fuse_both _ _ _ _ _ _ q1341 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                      have q1343 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2000000000000000000) (Int.ofNat 1)
                                                      have q1344 := Oom.fuse_both _ _ _ _ _ _ q1343 q5 (Int.ofNat 13) (Int.negSucc 999999999999999999) (Int.negSucc 1999999999999999999999999999999999986) rfl
                                                      have q1345 := Oom.fuse_cancel _ _ _ _ _ _ q1344 q7 (Int.negSucc 1999999999999999999) (Int.ofNat 1) rfl
                                                      have q1346 := Oom.fuse_both _ _ _ _ _ _ q1345 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                      have q1347 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1999999999999999999999999999999999987) (Int.ofNat 1)
                                                      have q1348 := Oom.fuse_right _ _ _ _ _ _ q1347 q3 (Int.negSucc 999999999999999999) (Int.negSucc 1999999999999999999999999999999999986999999999999999999) rfl
                                                      have q1349 := Oom.fuse_cancel _ _ _ _ _ _ q1348 q5 (Int.negSucc 1999999999999999999999999999999999986) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q1350 := Oom.fuse_both _ _ _ _ _ _ q1349 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                      have q1351 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1999999999999999999999999999999999987000000000000000000)
                                                        (Int.ofNat 1999999999999999999999999999999999987000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                      have q1352 := Oom.fuse_cancel _ _ _ _ _ _ q1351 q3 (Int.negSucc 1999999999999999999999999999999999986999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q1353 := @Eq.refl ℤ (Int.negSucc 1999999999999999999999999999999999987000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                      have q1354 := Oom.fuse_both _ _ _ _ _ _ q1352 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                        (Int.negSucc 0) q1353
                                                      have q1355 := Oom.fuse_pos _ _ _ _ _ _ q1354 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q325
                                                      have q1356 := Oom.fuse_pos _ _ _ _ _ _ q1350 rfl rfl rfl false _ q1355 q345
                                                      have q1357 := Oom.fuse_pos _ _ _ _ _ _ q1346 rfl rfl rfl false _ q1356 q400
                                                      have q1358 := Oom.fuse_pos _ _ _ _ _ _ q1342 rfl rfl rfl false _ q1357 q416
                                                      have q1359 := Oom.fuse_pos _ _ _ _ _ _ q1337 rfl rfl rfl false _ q1358 q1300
                                                      have q1360 := Oom.FM.Forward.constImp (Oom.Miss false q1332) _ q1359
                                                      have q1361 := Oom.FM.Forward.lift3 _ _ _ _ q671 q1302 q1333 q1360
                                                      have q1362 := Oom.fuse_pos _ _ _ _ _ _ q664 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1361)
                                                      have q1363 := Oom.fuse_neg _ _ _ _ _ _ q658 rfl rfl rfl true true q1362
                                                      have q1367 := fun (q1 : Nat.lt (Scale.pageCount c * strip c) (Nat.card B)) => have q650 := (fun (q647 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L
                                                        (Nat.card B)) (Oom.dot (Int.negSucc 0) q648 Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q648 _ _ _ rfl) q647) :);
                                                        have q1364 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q650 q1363) :); have q1365 := (Oom.fuse_pos _ _ _ _ _ _ q636 rfl rfl rfl false _ q646 q1364 :);
                                                        (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card B)) (Oom.dot (Int.ofNat 1) q13 Oom.dotZ)))) _
                                                           (@Oom.Laws.L_leRow _ _ small) q629 q1365 :)
                                                      exact Nat.le_of_not_gt q1367))

set_option maxHeartbeats 4000000 in
/-- Install a given gate description type as long as it fits the code budget. File placed in
a given slot. -/
lemma Stock.create (f : Format c) (n : ℕ) (room : n < c.p) {A : Type} [Finite A]
    (read : A → Gate f.D f.J) (small : Nat.clog 2 (Nat.card A) ≤ f.codeBits) :
    ∃ (s : Stock f) (write : A ↪ Word c),
      s.p.start = floorAt c n ∧ ∀ a, s.gate (write a) = read a := by
  let := Fintype.ofFinite A
  obtain ⟨p, hp⟩ := place (B := f.B) n room (by (set_option backward.isDefEq.respectTransparency false in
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
                                                 let q14 := Scale.graphSize c
                                                 let q15 := Oom.L (f.progress * q14)
                                                 have q16 := Oom.fuse_left _ _ _ _ _ _ q13 q15 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 let q17 := Oom.L (Nat.card f.B)
                                                 have q18 := Oom.fuse_cancel _ _ _ _ _ _ q16 q17 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q19 := Oom.fuse_both _ _ _ _ _ _ q18 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                 have q20 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                 have q21 := Oom.fuse_cancel _ _ _ _ _ _ q20 q4 (Int.negSucc 395) (Int.ofNat 396) rfl
                                                 have q22 := Oom.fuse_cancel _ _ _ _ _ _ q21 q6 (Int.negSucc 10000) (Int.ofNat 10001) rfl
                                                 have q23 := Oom.fuse_cancel _ _ _ _ _ _ q22 q8 (Int.ofNat 10) (Int.negSucc 9) rfl
                                                 have q24 := Oom.fuse_cancel _ _ _ _ _ _ q23 q10 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q25 := Oom.fuse_cancel _ _ _ _ _ _ q24 q12 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q26 := Oom.fuse_cancel _ _ _ _ _ _ q25 q15 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                 have q27 := Oom.fuse_both _ _ _ _ _ _ q26 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                 let q29 := Oom.L q14
                                                 let q30 := Oom.L f.progress
                                                 have q32 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (f.progress * q14))
                                                 have q34 := fun (q28 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q15 (Oom.dot (Int.ofNat 1) q29 (Oom.dot (Int.ofNat 1) q30 Oom.dotZ))))) (q31 : Oom.Miss false
                                                   (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q15 Oom.dotZ))) => And.left q32 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q15 _ _ _
                                                   (@Oom.Order.step _ _ q30 q29 _ _ rfl) rfl) q28) q31
                                                 have q35 := Oom.fuse_left _ _ _ _ _ _ q13 q30 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q36 := Oom.fuse_left _ _ _ _ _ _ q35 q29 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                 have q37 := Oom.fuse_cancel _ _ _ _ _ _ q36 q15 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q38 := Oom.fuse_both _ _ _ _ _ _ q37 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q39 := Oom.fuse_both _ _ _ _ _ _ q21 q6 (Int.negSucc 10000) (Int.ofNat 10000) (Int.negSucc 0) rfl
                                                 have q40 := Oom.fuse_cancel _ _ _ _ _ _ q39 q8 (Int.ofNat 10) (Int.negSucc 9) rfl
                                                 have q41 := Oom.fuse_cancel _ _ _ _ _ _ q40 q10 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q42 := Oom.fuse_cancel _ _ _ _ _ _ q41 q12 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q43 := Oom.fuse_left _ _ _ _ _ _ q42 q30 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q44 := Oom.fuse_cancel _ _ _ _ _ _ q43 q29 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                 have q45 := Oom.fuse_both _ _ _ _ _ _ q44 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                 have q46 := Oom.fuse_right _ _ _ _ _ _ q3 q6 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                 let q47 := Oom.L c.p
                                                 have q48 := Oom.fuse_left _ _ _ _ _ _ q46 q47 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q49 := Oom.fuse_cancel _ _ _ _ _ _ q48 q30 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q50 := Oom.fuse_both _ _ _ _ _ _ q49 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q51 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.p_eq c))
                                                 have q52 := Oom.fuse_cancel _ _ _ _ _ _ q20 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 let q53 := Oom.L (2 ^ c.dp)
                                                 have q54 := Oom.fuse_cancel _ _ _ _ _ _ q52 q53 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                 have q55 := Oom.fuse_both _ _ _ _ _ _ q54 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                 have q56 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q53 (Oom.dot (Int.ofNat 1) q6 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dp)))
                                                 have q57 := Oom.fuse_pos _ _ _ _ _ _ q55 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q56
                                                 have q58 := Oom.fuse_left _ _ _ _ _ _ q46 q53 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q59 := Oom.fuse_cancel _ _ _ _ _ _ q58 q47 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q60 := Oom.fuse_both _ _ _ _ _ _ q59 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q61 := Oom.fuse_neg _ _ _ _ _ _ q60 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q57
                                                 have q62 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q47 (Oom.dot (Int.ofNat 1) q53 Oom.dotZ)))) _ q51 q61
                                                 have q63 := Oom.fuse_cancel _ _ _ _ _ _ q52 q47 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                 have q64 := Oom.fuse_both _ _ _ _ _ _ q63 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                 have q65 := Oom.fuse_pos _ _ _ _ _ _ q64 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q62)
                                                 have q66 := Oom.fuse_neg _ _ _ _ _ _ q50 rfl rfl rfl false false q65
                                                 have q67 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q30 (Oom.dot (Int.ofNat 1) q47 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
                                                   (@Format.early c f)) q66
                                                 have q68 := Oom.fuse_cancel _ _ _ _ _ _ q52 q30 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                 have q69 := Oom.fuse_both _ _ _ _ _ _ q68 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                 have q70 := Oom.fuse_pos _ _ _ _ _ _ q69 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q67)
                                                 have q71 := Oom.eq_le q14 _ (@Eq.refl ℕ (Scale.graphExp c / c.H))
                                                 have q72 := Oom.fuse_right _ _ _ _ _ _ q5 q6 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                                                 have q73 := Oom.fuse_right _ _ _ _ _ _ q72 q8 (Int.negSucc 9) (Int.ofNat 10) rfl
                                                 have q74 := Oom.fuse_right _ _ _ _ _ _ q73 q10 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                 have q75 := Oom.fuse_right _ _ _ _ _ _ q74 q12 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                 let q76 := Oom.L (Scale.graphExp c / c.H)
                                                 have q77 := Oom.fuse_left _ _ _ _ _ _ q75 q76 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q78 := Oom.fuse_cancel _ _ _ _ _ _ q77 q29 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q79 := Oom.fuse_both _ _ _ _ _ _ q78 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                 have q80 := Oom.fuse_cancel _ _ _ _ _ _ q21 q6 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                                                 have q81 := Oom.fuse_cancel _ _ _ _ _ _ q80 q8 (Int.ofNat 10) (Int.negSucc 9) rfl
                                                 have q82 := Oom.fuse_cancel _ _ _ _ _ _ q81 q10 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q83 := Oom.fuse_cancel _ _ _ _ _ _ q82 q12 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q84 := Oom.fuse_cancel _ _ _ _ _ _ q83 q76 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                 have q85 := Oom.fuse_both _ _ _ _ _ _ q84 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                 have q86 := Oom.Laws.L_div_up _ _ _ (@Eq.refl ℕ (Scale.graphExp c / c.H))
                                                 let q87 := Oom.L c.H
                                                 have q88 := Oom.fuse_left _ _ _ _ _ _ q75 q87 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 let q89 := Oom.L (Scale.graphExp c)
                                                 have q90 := Oom.fuse_left _ _ _ _ _ _ q88 q89 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                 have q91 := Oom.fuse_cancel _ _ _ _ _ _ q90 q76 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q92 := Oom.fuse_both _ _ _ _ _ _ q91 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q93 := Oom.fuse_left _ _ _ _ _ _ q80 q8 (Int.ofNat 10) (Int.ofNat 10) rfl
                                                 have q94 := Oom.fuse_cancel _ _ _ _ _ _ q93 q10 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q95 := Oom.fuse_cancel _ _ _ _ _ _ q94 q12 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q96 := Oom.fuse_left _ _ _ _ _ _ q95 q87 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                 have q97 := Oom.fuse_cancel _ _ _ _ _ _ q96 q89 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                 have q98 := Oom.fuse_both _ _ _ _ _ _ q97 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                 let q100 := Oom.L (2 ^ c.dH)
                                                 have q102 := fun (q99 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q87 (Oom.dot (Int.negSucc 0) q100 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                                                   (Oom.eq_bwd _ _ (Scale.H_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q100 q87 _ _ rfl) q99)
                                                 have q103 := Oom.fuse_right _ _ _ _ _ _ q3 q8 (Int.negSucc 9) (Int.ofNat 10) rfl
                                                 have q104 := Oom.fuse_left _ _ _ _ _ _ q103 q100 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q105 := Oom.fuse_cancel _ _ _ _ _ _ q104 q87 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q106 := Oom.fuse_both _ _ _ _ _ _ q105 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 let q108 := Oom.V c.dH
                                                 let q109 := Oom.V (10 * c.dJ)
                                                 have q111 := fun (q107 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q108 (Oom.dot (Int.negSucc 0) q109 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Oom.eq_le _ _
                                                   (Oom.eq_bwd _ _ (Scale.dH_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q109 q108 _ _ rfl) q107)
                                                 have q112 := Oom.fuse_cancel _ _ _ _ _ _ q20 q8 (Int.ofNat 10) (Int.negSucc 9) rfl
                                                 have q113 := Oom.fuse_cancel _ _ _ _ _ _ q112 q109 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q114 := Oom.fuse_both _ _ _ _ _ _ q113 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                 have q115 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ (10 * c.dJ)) _ (@Eq.refl ℕ 10)
                                                 have q116 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q109 (Oom.dot (Int.negSucc 9) q8 Oom.dotZ))) q115
                                                 have q117 := Oom.fuse_pos _ _ _ _ _ _ q114 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q116
                                                 have q118 := Oom.fuse_left _ _ _ _ _ _ q103 q109 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q119 := Oom.fuse_cancel _ _ _ _ _ _ q118 q108 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q120 := Oom.fuse_both _ _ _ _ _ _ q119 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q121 := Oom.fuse_neg _ _ _ _ _ _ q120 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q117
                                                 have q122 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q111 q121)
                                                 have q123 := Oom.fuse_cancel _ _ _ _ _ _ q112 q108 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q124 := Oom.fuse_both _ _ _ _ _ _ q123 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                 have q125 := Oom.fuse_pos _ _ _ _ _ _ q124 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q122
                                                 have q126 := Oom.fuse_left _ _ _ _ _ _ q103 q108 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q127 := Oom.fuse_cancel _ _ _ _ _ _ q126 q100 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q128 := Oom.fuse_both _ _ _ _ _ _ q127 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q129 := Oom.fuse_neg _ _ _ _ _ _ q128 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q125
                                                 have q130 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q100 (Oom.dot (Int.negSucc 0) q108 Oom.dotZ)))) _ (Oom.Laws.L_powTwo_lo _ _
                                                   (@Eq.refl ℕ (2 ^ c.dH))) q129
                                                 have q131 := Oom.fuse_cancel _ _ _ _ _ _ q112 q100 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q132 := Oom.fuse_both _ _ _ _ _ _ q131 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                 have q133 := Oom.fuse_pos _ _ _ _ _ _ q132 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q130)
                                                 have q134 := Oom.fuse_neg _ _ _ _ _ _ q106 rfl rfl rfl false false q133
                                                 have q135 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q102 q134)
                                                 have q136 := Oom.fuse_cancel _ _ _ _ _ _ q112 q87 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q137 := Oom.fuse_both _ _ _ _ _ _ q136 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                 have q138 := Oom.fuse_pos _ _ _ _ _ _ q137 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q135
                                                 have q139 := Oom.fuse_right _ _ _ _ _ _ q72 q10 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                 have q140 := Oom.fuse_right _ _ _ _ _ _ q139 q12 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                 let q141 := c.s ^ shield 400
                                                 let q142 := Oom.L (c.E * q141)
                                                 have q143 := Oom.fuse_left _ _ _ _ _ _ q140 q142 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                 have q144 := Oom.fuse_cancel _ _ _ _ _ _ q143 q89 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q145 := Oom.fuse_both _ _ _ _ _ _ q144 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                 have q146 := Oom.fuse_cancel _ _ _ _ _ _ q80 q10 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q147 := Oom.fuse_cancel _ _ _ _ _ _ q146 q12 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q148 := Oom.fuse_cancel _ _ _ _ _ _ q147 q142 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q149 := Oom.fuse_both _ _ _ _ _ _ q148 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 let q151 := Oom.L q141
                                                 let q152 := Oom.L c.E
                                                 have q155 := fun (q150 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q142 (Oom.dot (Int.ofNat 1) q151 (Oom.dot (Int.ofNat 1) q152 Oom.dotZ)))))
                                                   (q153 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q142 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ q141 _ rfl) (@Oom.Order.restore _ _ _ _
                                                   (@Oom.Order.ins _ q142 _ _ _ (@Oom.Order.step _ _ q152 q151 _ _ rfl) rfl) q150) q153
                                                 have q156 := Oom.fuse_left _ _ _ _ _ _ q140 q152 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q157 := Oom.fuse_left _ _ _ _ _ _ q156 q151 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                 have q158 := Oom.fuse_cancel _ _ _ _ _ _ q157 q142 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q159 := Oom.fuse_both _ _ _ _ _ _ q158 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q160 := Oom.fuse_both _ _ _ _ _ _ q20 q4 (Int.negSucc 395) (Int.ofNat 400) (Int.ofNat 4) rfl
                                                 have q161 := Oom.fuse_left _ _ _ _ _ _ q160 q6 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                                 have q162 := Oom.fuse_left _ _ _ _ _ _ q161 q10 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q163 := Oom.fuse_left _ _ _ _ _ _ q162 q12 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                 have q164 := Oom.fuse_left _ _ _ _ _ _ q163 q152 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q165 := Oom.fuse_cancel _ _ _ _ _ _ q164 q151 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                 have q166 := Oom.fuse_both _ _ _ _ _ _ q165 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                 have q167 := Oom.fuse_cancel _ _ _ _ _ _ q20 q4 (Int.ofNat 4) (Int.negSucc 3) rfl
                                                 have q168 := Oom.fuse_cancel _ _ _ _ _ _ q167 q6 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                                                 have q169 := Oom.fuse_cancel _ _ _ _ _ _ q168 q10 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q170 := Oom.fuse_cancel _ _ _ _ _ _ q169 q12 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q171 := Oom.fuse_cancel _ _ _ _ _ _ q170 q152 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                 have q172 := Oom.fuse_both _ _ _ _ _ _ q171 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                 have q173 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.E_eq c))
                                                 have q174 := Oom.fuse_right _ _ _ _ _ _ q3 q4 (Int.negSucc 3) (Int.ofNat 4) rfl
                                                 have q175 := Oom.fuse_right _ _ _ _ _ _ q174 q6 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                                                 have q176 := Oom.fuse_right _ _ _ _ _ _ q175 q10 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                 have q177 := Oom.fuse_right _ _ _ _ _ _ q176 q12 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                 let q178 := Oom.L (c.T * c.P)
                                                 have q179 := Oom.fuse_left _ _ _ _ _ _ q177 q178 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q180 := Oom.fuse_cancel _ _ _ _ _ _ q179 q152 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q181 := Oom.fuse_both _ _ _ _ _ _ q180 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                 let q183 := Oom.L c.P
                                                 let q184 := Oom.L c.T
                                                 let q186 := Oom.dot (Int.negSucc 0) q178 Oom.dotZ
                                                 have q187 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (c.T * c.P))
                                                 have q189 := fun (q182 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q178 (Oom.dot (Int.ofNat 1) q183 (Oom.dot (Int.ofNat 1) q184 Oom.dotZ)))))
                                                   (q185 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q186)) => And.left q187 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q178 _ _ _
                                                   (@Oom.Order.step _ _ q184 q183 _ _ rfl) rfl) q182) q185
                                                 have q190 := Oom.fuse_left _ _ _ _ _ _ q176 q184 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q191 := Oom.fuse_right _ _ _ _ _ _ q190 q12 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                 have q192 := Oom.fuse_left _ _ _ _ _ _ q191 q183 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                 have q193 := Oom.fuse_cancel _ _ _ _ _ _ q192 q178 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q194 := Oom.fuse_both _ _ _ _ _ _ q193 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                 have q195 := Oom.fuse_left _ _ _ _ _ _ q168 q10 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q196 := Oom.fuse_left _ _ _ _ _ _ q195 q184 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                 have q197 := Oom.fuse_cancel _ _ _ _ _ _ q196 q12 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q198 := Oom.fuse_cancel _ _ _ _ _ _ q197 q183 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q199 := Oom.fuse_both _ _ _ _ _ _ q198 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                 have q200 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.T_eq c))
                                                 have q201 := Oom.fuse_right _ _ _ _ _ _ q3 q10 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                 let q202 := Oom.L (2 ^ c.dT)
                                                 have q203 := Oom.fuse_left _ _ _ _ _ _ q201 q202 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q204 := Oom.fuse_cancel _ _ _ _ _ _ q203 q184 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q205 := Oom.fuse_both _ _ _ _ _ _ q204 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q206 := Oom.fuse_cancel _ _ _ _ _ _ q20 q10 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q207 := Oom.fuse_cancel _ _ _ _ _ _ q206 q202 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                 have q208 := Oom.fuse_both _ _ _ _ _ _ q207 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                 have q209 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q202 (Oom.dot (Int.ofNat 1) q10 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dT)))
                                                 have q210 := Oom.fuse_pos _ _ _ _ _ _ q208 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q209
                                                 have q211 := Oom.fuse_neg _ _ _ _ _ _ q205 rfl rfl rfl false false q210
                                                 have q212 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q184 (Oom.dot (Int.ofNat 1) q202 Oom.dotZ)))) _ q200 q211
                                                 have q213 := Oom.fuse_cancel _ _ _ _ _ _ q206 q184 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                 have q214 := Oom.fuse_both _ _ _ _ _ _ q213 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                 have q215 := Oom.fuse_pos _ _ _ _ _ _ q214 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q212)
                                                 have q216 := Oom.fuse_right _ _ _ _ _ _ q175 q12 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                 let q217 := 2 ^ c.h
                                                 let q218 := q217 * c.h
                                                 let q219 := Oom.L (q218 / c.s ^ 4)
                                                 have q220 := Oom.fuse_left _ _ _ _ _ _ q216 q219 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                 have q221 := Oom.fuse_cancel _ _ _ _ _ _ q220 q183 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q222 := Oom.fuse_both _ _ _ _ _ _ q221 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 let q224 := Oom.L (c.s ^ 4)
                                                 let q225 := Oom.L q218
                                                 let q227 := Oom.dot (Int.negSucc 0) q219 Oom.dotZ
                                                 have q229 := fun (q223 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q219 (Oom.dot (Int.negSucc 0) q224 (Oom.dot (Int.ofNat 1) q225 Oom.dotZ)))))
                                                   (q226 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q227)) => And.left (@Oom.Laws.L_div_up q218 _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q219 _ _ _
                                                   (@Oom.Order.step _ _ q225 q224 _ _ rfl) rfl) q223) q226
                                                 have q230 := Oom.fuse_left _ _ _ _ _ _ q216 q225 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q231 := Oom.fuse_left _ _ _ _ _ _ q230 q224 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                 have q232 := Oom.fuse_cancel _ _ _ _ _ _ q231 q219 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q233 := Oom.fuse_both _ _ _ _ _ _ q232 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q234 := Oom.fuse_left _ _ _ _ _ _ q167 q6 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                                 have q235 := Oom.fuse_left _ _ _ _ _ _ q234 q12 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q236 := Oom.fuse_left _ _ _ _ _ _ q235 q225 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                 have q237 := Oom.fuse_cancel _ _ _ _ _ _ q236 q224 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q238 := Oom.fuse_both _ _ _ _ _ _ q237 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                 have q239 := Oom.fuse_cancel _ _ _ _ _ _ q20 q6 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                                                 have q240 := Oom.fuse_cancel _ _ _ _ _ _ q239 q12 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q241 := Oom.fuse_cancel _ _ _ _ _ _ q240 q225 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                 have q242 := Oom.fuse_both _ _ _ _ _ _ q241 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 let q244 := Oom.L c.h
                                                 let q245 := Oom.L q217
                                                 let q247 := Oom.dot (Int.negSucc 0) q225 Oom.dotZ
                                                 have q249 := fun (q243 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q225 (Oom.dot (Int.ofNat 1) q244 (Oom.dot (Int.ofNat 1) q245 Oom.dotZ)))))
                                                   (q246 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q247)) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q218)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q225 _ _ _
                                                   (@Oom.Order.step _ _ q245 q244 _ _ rfl) rfl) q243) q246
                                                 have q250 := Oom.fuse_right _ _ _ _ _ _ q3 q6 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                                                 have q251 := Oom.fuse_right _ _ _ _ _ _ q250 q12 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                 have q252 := Oom.fuse_left _ _ _ _ _ _ q251 q245 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q253 := Oom.fuse_left _ _ _ _ _ _ q252 q244 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                 have q254 := Oom.fuse_cancel _ _ _ _ _ _ q253 q225 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q255 := Oom.fuse_both _ _ _ _ _ _ q254 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                 have q256 := Oom.fuse_left _ _ _ _ _ _ q239 q12 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q257 := Oom.fuse_left _ _ _ _ _ _ q256 q245 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q258 := Oom.fuse_cancel _ _ _ _ _ _ q257 q244 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q259 := Oom.fuse_both _ _ _ _ _ _ q258 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q260 := Oom.fuse_cancel _ _ _ _ _ _ q20 q12 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q261 := Oom.fuse_cancel _ _ _ _ _ _ q260 q245 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                 have q262 := Oom.fuse_both _ _ _ _ _ _ q261 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                 have q263 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q245 (Oom.dot (Int.ofNat 1) q12 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ q217))
                                                 have q264 := Oom.fuse_pos _ _ _ _ _ _ q262 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q263
                                                 have q265 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.h_eq c))
                                                 have q266 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.p ^ shield 10000)) _ (shield_eq 10000) (@Eq.refl Bool true)
                                                 have q267 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 10000)
                                                 have q268 := Oom.fuse_right _ _ _ _ _ _ q267 q6 (Int.ofNat 10000) (Int.negSucc 0) rfl
                                                 have q269 := Oom.fuse_left _ _ _ _ _ _ q268 q47 (Int.ofNat 10000) (Int.ofNat 1) rfl
                                                 let q270 := Oom.L (c.p ^ shield 10000)
                                                 have q271 := Oom.fuse_cancel _ _ _ _ _ _ q269 q270 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q272 := Oom.fuse_both _ _ _ _ _ _ q271 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                 have q273 := Oom.fuse_neg _ _ _ _ _ _ q272 rfl rfl rfl false false q65
                                                 have q274 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000) (Int.ofNat 1)
                                                 have q275 := Oom.fuse_right _ _ _ _ _ _ q274 q4 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999) rfl
                                                 have q276 := Oom.fuse_cancel _ _ _ _ _ _ q275 q6 (Int.negSucc 9999) (Int.ofNat 1) rfl
                                                 have q277 := Oom.fuse_both _ _ _ _ _ _ q276 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                 let q279 := Oom.V (shield 1000000000000000000 * c.dS)
                                                 have q281 := fun (q278 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q4 (Oom.dot (Int.negSucc 0) q279 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.S_lower c)
                                                   (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q279 q4 _ _ rfl) q278)
                                                 have q282 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                                                 have q283 := Oom.fuse_left _ _ _ _ _ _ q282 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                 have q284 := Oom.fuse_cancel _ _ _ _ _ _ q283 q279 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q285 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                 have q286 := Oom.fuse_both _ _ _ _ _ _ q284 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                   (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q285
                                                 let q288 := Oom.V (shield 1000000000000000000 * c.R)
                                                 have q290 := fun (q287 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) q288 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dS_lower c)
                                                   (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q288 _ _ _ rfl) q287)
                                                 let q292 := Oom.V (shield 1000000000000000000 * c.R0)
                                                 have q294 := fun (q291 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) q292 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R_lower c)
                                                   (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q292 _ _ _ rfl) q291)
                                                 have q295 := Oom.fuse_cancel _ _ _ _ _ _ q20 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q296 := Oom.fuse_both _ _ _ _ _ _ q295 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                 let q298 := Oom.V (shield 1000000000000000000 * c.M)
                                                 have q300 := fun (q297 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) q298 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R0_lower c)
                                                   (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q298 _ _ _ rfl) q297)
                                                 have q301 := Oom.fuse_cancel _ _ _ _ _ _ q20 (Oom.V c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q302 := Oom.fuse_both _ _ _ _ _ _ q301 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                                 have q305 := fun (q303 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.M) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) =>
                                                   Oom.Laws.V_le _ _ (Scale.M_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q303)
                                                 have q306 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                                                 have q307 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q306)
                                                 have q308 := Oom.fuse_cancel _ _ _ _ _ _ q20 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q309 := Oom.fuse_both _ _ _ _ _ _ q308 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                                 have q310 := Oom.fuse_pos _ _ _ _ _ _ q309 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q307
                                                 have q311 := Oom.fuse_left _ _ _ _ _ _ q3 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q312 := Oom.fuse_cancel _ _ _ _ _ _ q311 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q313 := Oom.fuse_both _ _ _ _ _ _ q312 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
                                                 have q314 := Oom.fuse_neg _ _ _ _ _ _ q313 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q310
                                                 have q315 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q305 q314)
                                                 have q316 := Oom.fuse_pos _ _ _ _ _ _ q302 rfl rfl rfl true _ Oom.miss_zero q315
                                                 have q317 := Oom.fuse_left _ _ _ _ _ _ q282 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                 have q318 := Oom.fuse_cancel _ _ _ _ _ _ q317 q298 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q319 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000)
                                                 have q320 := Oom.fuse_both _ _ _ _ _ _ q318 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) q319
                                                 have q321 := Oom.fuse_neg _ _ _ _ _ _ q320 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q316
                                                 have q322 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q298 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.M) Oom.dotZ)))) _
                                                   (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q321
                                                 have q323 := Oom.fuse_cancel _ _ _ _ _ _ q20 q298 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q324 := Oom.fuse_both _ _ _ _ _ _ q323 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                 have q325 := Oom.fuse_pos _ _ _ _ _ _ q324 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q322)
                                                 have q326 := Oom.fuse_left _ _ _ _ _ _ q3 q298 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q327 := Oom.fuse_cancel _ _ _ _ _ _ q326 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q328 := Oom.fuse_both _ _ _ _ _ _ q327 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q319
                                                 have q329 := Oom.fuse_neg _ _ _ _ _ _ q328 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q325
                                                 have q330 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q300 q329)
                                                 have q331 := Oom.fuse_pos _ _ _ _ _ _ q296 rfl rfl rfl true _ Oom.miss_zero q330
                                                 have q332 := Oom.fuse_left _ _ _ _ _ _ q282 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                 have q333 := Oom.fuse_cancel _ _ _ _ _ _ q332 q292 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q334 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                 have q335 := Oom.fuse_both _ _ _ _ _ _ q333 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q334
                                                 have q336 := Oom.fuse_neg _ _ _ _ _ _ q335 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q331
                                                 have q337 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q292 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R0) Oom.dotZ)))) _
                                                   (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q336
                                                 have q338 := Oom.fuse_cancel _ _ _ _ _ _ q20 q292 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q339 := Oom.fuse_both _ _ _ _ _ _ q338 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                   (Int.ofNat 0) rfl
                                                 have q340 := Oom.fuse_pos _ _ _ _ _ _ q339 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q337)
                                                 have q341 := Oom.fuse_left _ _ _ _ _ _ q3 q292 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q342 := Oom.fuse_cancel _ _ _ _ _ _ q341 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q343 := Oom.fuse_both _ _ _ _ _ _ q342 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                   (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q334
                                                 have q344 := Oom.fuse_neg _ _ _ _ _ _ q343 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q340
                                                 have q345 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q294 q344)
                                                 have q346 := Oom.fuse_cancel _ _ _ _ _ _ q20 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q347 := Oom.fuse_both _ _ _ _ _ _ q346 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                   (Int.ofNat 0) rfl
                                                 have q348 := Oom.fuse_pos _ _ _ _ _ _ q347 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q345
                                                 have q349 := Oom.fuse_left _ _ _ _ _ _ q282 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                 have q350 := Oom.fuse_cancel _ _ _ _ _ _ q349 q288 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q351 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                                 have q352 := Oom.fuse_both _ _ _ _ _ _ q350 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                   (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q351
                                                 have q353 := Oom.fuse_neg _ _ _ _ _ _ q352 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q348
                                                 have q354 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q288 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R) Oom.dotZ)))) _
                                                   (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q353
                                                 have q355 := Oom.fuse_cancel _ _ _ _ _ _ q20 q288 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q356 := Oom.fuse_both _ _ _ _ _ _ q355 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                                   (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                 have q357 := Oom.fuse_pos _ _ _ _ _ _ q356 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q354)
                                                 have q358 := Oom.fuse_left _ _ _ _ _ _ q3 q288 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q359 := Oom.fuse_cancel _ _ _ _ _ _ q358 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q360 := Oom.fuse_both _ _ _ _ _ _ q359 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                   (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q351
                                                 have q361 := Oom.fuse_neg _ _ _ _ _ _ q360 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q357
                                                 have q362 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q290 q361)
                                                 have q363 := Oom.fuse_cancel _ _ _ _ _ _ q20 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q364 := Oom.fuse_both _ _ _ _ _ _ q363 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                                   (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                 have q365 := Oom.fuse_pos _ _ _ _ _ _ q364 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q362
                                                 have q366 := Oom.fuse_neg _ _ _ _ _ _ q286 rfl rfl rfl false false q365
                                                 have q367 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q279 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dS) Oom.dotZ)))) _
                                                   (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q366
                                                 have q368 := Oom.fuse_cancel _ _ _ _ _ _ q20 q279 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q369 := Oom.fuse_both _ _ _ _ _ _ q368 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                   (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                 have q370 := Oom.fuse_pos _ _ _ _ _ _ q369 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q367)
                                                 have q371 := Oom.fuse_left _ _ _ _ _ _ q3 q279 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q372 := Oom.fuse_cancel _ _ _ _ _ _ q371 q4 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q373 := Oom.fuse_both _ _ _ _ _ _ q372 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                   (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q285
                                                 have q374 := Oom.fuse_neg _ _ _ _ _ _ q373 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q370
                                                 have q375 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q281 q374)
                                                 have q376 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000)
                                                   (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                 have q377 := Oom.fuse_cancel _ _ _ _ _ _ q376 q4 (Int.negSucc 9999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q378 := @Eq.refl ℤ (Int.negSucc 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                 have q379 := Oom.fuse_both _ _ _ _ _ _ q377 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                   (Int.negSucc 0) q378
                                                 have q380 := Oom.fuse_pos _ _ _ _ _ _ q379 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q375
                                                 let q382 := Oom.V (shield 1000000000000000000 * c.S)
                                                 have q384 := fun (q381 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q6 (Oom.dot (Int.negSucc 0) q382 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dp_lower c)
                                                   (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q382 q6 _ _ rfl) q381)
                                                 have q385 := Oom.fuse_right _ _ _ _ _ _ q3 q4 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                 have q386 := Oom.fuse_left _ _ _ _ _ _ q385 q382 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q387 := Oom.fuse_cancel _ _ _ _ _ _ q386 q6 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q388 := Oom.fuse_both _ _ _ _ _ _ q387 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q389 := Oom.fuse_cancel _ _ _ _ _ _ q20 q4 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                                 have q390 := Oom.fuse_cancel _ _ _ _ _ _ q389 q382 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q391 := Oom.fuse_both _ _ _ _ _ _ q390 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q392 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q382 (Oom.dot (Int.negSucc 999999999999999999) q4 Oom.dotZ)))
                                                   (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                                 have q393 := Oom.fuse_pos _ _ _ _ _ _ q391 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q392
                                                 have q394 := Oom.fuse_neg _ _ _ _ _ _ q388 rfl rfl rfl false false q393
                                                 have q395 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q384 q394)
                                                 have q396 := Oom.fuse_pos _ _ _ _ _ _ q277 rfl rfl rfl true _ q380 q395
                                                 have q397 := Oom.fuse_cancel _ _ _ _ _ _ q250 q270 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q398 := Oom.fuse_both _ _ _ _ _ _ q397 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                 have q399 := Oom.fuse_neg _ _ _ _ _ _ q398 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q396
                                                 let q400 := Oom.dot (Int.negSucc 0) q270 Oom.dotZ
                                                 have q401 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q270 (Oom.dot (Int.ofNat 10000) q47 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                   (Int.negSucc 0) Oom.dotU q400)) _ q266 q273 q399
                                                 have q402 := Oom.fuse_cancel _ _ _ _ _ _ q239 q270 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                 have q403 := Oom.fuse_both _ _ _ _ _ _ q402 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                 have q404 := Oom.fuse_pos _ _ _ _ _ _ q403 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q401)
                                                 have q405 := Oom.fuse_left _ _ _ _ _ _ q250 q270 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q406 := Oom.fuse_cancel _ _ _ _ _ _ q405 q244 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q407 := Oom.fuse_both _ _ _ _ _ _ q406 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q408 := Oom.fuse_neg _ _ _ _ _ _ q407 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q404
                                                 have q409 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q244 (Oom.dot (Int.ofNat 1) q270 Oom.dotZ)))) _ q265 q408
                                                 have q410 := Oom.fuse_pos _ _ _ _ _ _ q259 rfl rfl rfl true _ q264 (Oom.FM.Forward.toHolds _ _ q409)
                                                 have q411 := Oom.fuse_neg _ _ _ _ _ _ q255 rfl rfl rfl false false q410
                                                 have q412 := Oom.fuse_left _ _ _ _ _ _ q20 q6 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                                 have q413 := Oom.fuse_right _ _ _ _ _ _ q412 q10 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                                                 have q414 := Oom.fuse_cancel _ _ _ _ _ _ q413 q12 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q415 := Oom.fuse_both _ _ _ _ _ _ q414 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                 have q416 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000) (Int.ofNat 1)
                                                 have q417 := Oom.fuse_left _ _ _ _ _ _ q416 q6 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                                 have q418 := Oom.fuse_right _ _ _ _ _ _ q417 q8 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
                                                 have q419 := Oom.fuse_cancel _ _ _ _ _ _ q418 q10 (Int.negSucc 999999999999999999) (Int.ofNat 1) rfl
                                                 have q420 := Oom.fuse_both _ _ _ _ _ _ q419 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                 have q421 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000) (Int.ofNat 1)
                                                 have q422 := Oom.fuse_both _ _ _ _ _ _ q421 q6 (Int.negSucc 9999) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999) rfl
                                                 have q423 := Oom.fuse_cancel _ _ _ _ _ _ q422 q8 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q424 := Oom.fuse_both _ _ _ _ _ _ q423 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                 have q425 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000010000) (Int.ofNat 1)
                                                 have q426 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999)
                                                 have q427 := Oom.fuse_right _ _ _ _ _ _ q425 q4 (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999) q426
                                                 have q428 := Oom.fuse_cancel _ _ _ _ _ _ q427 q6 (Int.negSucc 1000000000000000000000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q429 := Oom.fuse_both _ _ _ _ _ _ q428 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                 have q430 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000010000000000000000000000)
                                                   (Int.ofNat 1000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                 have q431 := Oom.fuse_cancel _ _ _ _ _ _ q430 q4 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q432 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                 have q433 := Oom.fuse_both _ _ _ _ _ _ q431 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                   (Int.negSucc 0) q432
                                                 have q434 := Oom.fuse_pos _ _ _ _ _ _ q433 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q375
                                                 have q435 := Oom.fuse_pos _ _ _ _ _ _ q429 rfl rfl rfl true _ q434 q395
                                                 let q437 := Oom.V (shield 1000000000000000000 * c.dp)
                                                 have q439 := fun (q436 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q8 (Oom.dot (Int.negSucc 0) q437 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dJ_lower c)
                                                   (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q437 q8 _ _ rfl) q436)
                                                 have q440 := Oom.fuse_right _ _ _ _ _ _ q3 q6 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                 have q441 := Oom.fuse_left _ _ _ _ _ _ q440 q437 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q442 := Oom.fuse_cancel _ _ _ _ _ _ q441 q8 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q443 := Oom.fuse_both _ _ _ _ _ _ q442 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q444 := Oom.fuse_cancel _ _ _ _ _ _ q20 q6 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                                 have q445 := Oom.fuse_cancel _ _ _ _ _ _ q444 q437 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q446 := Oom.fuse_both _ _ _ _ _ _ q445 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q447 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q437 (Oom.dot (Int.negSucc 999999999999999999) q6 Oom.dotZ)))
                                                   (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                                 have q448 := Oom.fuse_pos _ _ _ _ _ _ q446 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q447
                                                 have q449 := Oom.fuse_neg _ _ _ _ _ _ q443 rfl rfl rfl false false q448
                                                 have q450 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q439 q449)
                                                 have q451 := Oom.fuse_pos _ _ _ _ _ _ q424 rfl rfl rfl true _ q435 q450
                                                 let q453 := Oom.V (shield 1000000000000000000 * c.dJ)
                                                 have q455 := fun (q452 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q10 (Oom.dot (Int.negSucc 0) q453 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dT_lower c)
                                                   (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q453 q10 _ _ rfl) q452)
                                                 have q456 := Oom.fuse_right _ _ _ _ _ _ q3 q8 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                 have q457 := Oom.fuse_left _ _ _ _ _ _ q456 q453 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q458 := Oom.fuse_cancel _ _ _ _ _ _ q457 q10 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q459 := Oom.fuse_both _ _ _ _ _ _ q458 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q460 := Oom.fuse_cancel _ _ _ _ _ _ q20 q8 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                                 have q461 := Oom.fuse_cancel _ _ _ _ _ _ q460 q453 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q462 := Oom.fuse_both _ _ _ _ _ _ q461 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q463 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q453 (Oom.dot (Int.negSucc 999999999999999999) q8 Oom.dotZ)))
                                                   (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                                 have q464 := Oom.fuse_pos _ _ _ _ _ _ q462 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q463
                                                 have q465 := Oom.fuse_neg _ _ _ _ _ _ q459 rfl rfl rfl false false q464
                                                 have q466 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q455 q465)
                                                 have q467 := Oom.fuse_pos _ _ _ _ _ _ q420 rfl rfl rfl true _ q451 q466
                                                 let q469 := Oom.V (shield 1000000000000000000 * c.dT)
                                                 have q471 := fun (q468 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q12 (Oom.dot (Int.negSucc 0) q469 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.h_lower c)
                                                   (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q469 q12 _ _ rfl) q468)
                                                 have q472 := Oom.fuse_right _ _ _ _ _ _ q3 q10 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                 have q473 := Oom.fuse_left _ _ _ _ _ _ q472 q469 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q474 := Oom.fuse_cancel _ _ _ _ _ _ q473 q12 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q475 := Oom.fuse_both _ _ _ _ _ _ q474 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q476 := Oom.fuse_cancel _ _ _ _ _ _ q20 q10 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                                 have q477 := Oom.fuse_cancel _ _ _ _ _ _ q476 q469 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q478 := Oom.fuse_both _ _ _ _ _ _ q477 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q479 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q469 (Oom.dot (Int.negSucc 999999999999999999) q10 Oom.dotZ)))
                                                   (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                                 have q480 := Oom.fuse_pos _ _ _ _ _ _ q478 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q479
                                                 have q481 := Oom.fuse_neg _ _ _ _ _ _ q475 rfl rfl rfl false false q480
                                                 have q482 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q471 q481)
                                                 have q483 := Oom.fuse_pos _ _ _ _ _ _ q415 rfl rfl rfl true _ q467 q482
                                                 have q484 := Oom.fuse_cancel _ _ _ _ _ _ q251 q225 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q485 := Oom.fuse_both _ _ _ _ _ _ q484 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                 have q486 := Oom.fuse_neg _ _ _ _ _ _ q485 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q483
                                                 have q487 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q249 q411 q486)
                                                 have q488 := Oom.fuse_pos _ _ _ _ _ _ q242 rfl rfl rfl true _ Oom.miss_zero q487
                                                 have q489 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.s ^ 4)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
                                                 have q490 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 4)
                                                 have q491 := Oom.fuse_right _ _ _ _ _ _ q490 q4 (Int.negSucc 3) (Int.ofNat 1) rfl
                                                 let q492 := Oom.L c.s
                                                 have q493 := Oom.fuse_left _ _ _ _ _ _ q491 q492 (Int.negSucc 3) (Int.negSucc 0) rfl
                                                 have q494 := Oom.fuse_cancel _ _ _ _ _ _ q493 q224 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q495 := Oom.fuse_both _ _ _ _ _ _ q494 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                 let q497 := Oom.L (2 ^ c.S)
                                                 have q499 := fun (q496 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q492 (Oom.dot (Int.negSucc 0) q497 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                                                   (Oom.eq_bwd _ _ (Scale.s_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q497 q492 _ _ rfl) q496)
                                                 have q500 := Oom.fuse_right _ _ _ _ _ _ q3 q4 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q501 := Oom.fuse_left _ _ _ _ _ _ q500 q497 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q502 := Oom.fuse_cancel _ _ _ _ _ _ q501 q492 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q503 := Oom.fuse_both _ _ _ _ _ _ q502 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q504 := Oom.fuse_cancel _ _ _ _ _ _ q20 q4 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                 have q505 := Oom.fuse_cancel _ _ _ _ _ _ q504 q497 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q506 := Oom.fuse_both _ _ _ _ _ _ q505 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                 have q507 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q497 (Oom.dot (Int.negSucc 0) q4 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.S)))
                                                 have q508 := Oom.fuse_pos _ _ _ _ _ _ q506 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q507
                                                 have q509 := Oom.fuse_neg _ _ _ _ _ _ q503 rfl rfl rfl false false q508
                                                 have q510 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q499 q509)
                                                 have q511 := Oom.fuse_cancel _ _ _ _ _ _ q504 q492 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q512 := Oom.fuse_both _ _ _ _ _ _ q511 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                 have q513 := Oom.fuse_pos _ _ _ _ _ _ q512 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q510
                                                 have q514 := Oom.fuse_neg _ _ _ _ _ _ q495 rfl rfl rfl false false q513
                                                 have q515 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q224 (Oom.dot (Int.negSucc 3) q492 Oom.dotZ)))) _ q489 q514
                                                 have q516 := Oom.fuse_pos _ _ _ _ _ _ q238 rfl rfl rfl true _ q488 (Oom.FM.Forward.toHolds _ _ q515)
                                                 have q517 := Oom.fuse_neg _ _ _ _ _ _ q233 rfl rfl rfl false false q516
                                                 have q518 := Oom.fuse_left _ _ _ _ _ _ q20 q4 (Int.ofNat 4) (Int.ofNat 4) rfl
                                                 have q519 := Oom.fuse_left _ _ _ _ _ _ q518 q6 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                                 have q520 := Oom.fuse_right _ _ _ _ _ _ q519 q10 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                                                 have q521 := Oom.fuse_cancel _ _ _ _ _ _ q520 q12 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q522 := Oom.fuse_both _ _ _ _ _ _ q521 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                 have q523 := Oom.fuse_left _ _ _ _ _ _ q416 q4 (Int.ofNat 4) (Int.ofNat 4) rfl
                                                 have q524 := Oom.fuse_left _ _ _ _ _ _ q523 q6 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                                 have q525 := Oom.fuse_right _ _ _ _ _ _ q524 q8 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
                                                 have q526 := Oom.fuse_cancel _ _ _ _ _ _ q525 q10 (Int.negSucc 999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q527 := Oom.fuse_both _ _ _ _ _ _ q526 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                 have q528 := Oom.fuse_left _ _ _ _ _ _ q421 q4 (Int.ofNat 4) (Int.ofNat 4) rfl
                                                 have q529 := Oom.fuse_both _ _ _ _ _ _ q528 q6 (Int.negSucc 9999) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999) rfl
                                                 have q530 := Oom.fuse_cancel _ _ _ _ _ _ q529 q8 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q531 := Oom.fuse_both _ _ _ _ _ _ q530 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                 have q532 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996)
                                                   (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                 have q533 := Oom.fuse_cancel _ _ _ _ _ _ q532 q4 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q534 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                 have q535 := Oom.fuse_both _ _ _ _ _ _ q533 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                   (Int.negSucc 0) q534
                                                 have q536 := Oom.fuse_pos _ _ _ _ _ _ q535 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q375
                                                 have q537 := Oom.fuse_both _ _ _ _ _ _ q425 q4 (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995) rfl
                                                 have q538 := Oom.fuse_cancel _ _ _ _ _ _ q537 q6 (Int.negSucc 1000000000000000000000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q539 := Oom.fuse_both _ _ _ _ _ _ q538 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                 have q540 := Oom.fuse_pos _ _ _ _ _ _ q539 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q536 q395
                                                 have q541 := Oom.fuse_pos _ _ _ _ _ _ q531 rfl rfl rfl true _ q540 q450
                                                 have q542 := Oom.fuse_pos _ _ _ _ _ _ q527 rfl rfl rfl true _ q541 q466
                                                 have q543 := Oom.fuse_pos _ _ _ _ _ _ q522 rfl rfl rfl true _ q542 q482
                                                 have q544 := Oom.fuse_cancel _ _ _ _ _ _ q216 q219 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q545 := Oom.fuse_both _ _ _ _ _ _ q544 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                 have q546 := Oom.fuse_neg _ _ _ _ _ _ q545 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q543
                                                 have q547 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q229 q517 q546)
                                                 have q548 := Oom.fuse_cancel _ _ _ _ _ _ q168 q12 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q549 := Oom.fuse_cancel _ _ _ _ _ _ q548 q219 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q550 := Oom.fuse_both _ _ _ _ _ _ q549 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q551 := Oom.fuse_pos _ _ _ _ _ _ q550 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q547
                                                 have q552 := Oom.fuse_neg _ _ _ _ _ _ q222 rfl rfl rfl false false q551
                                                 have q553 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q183 (Oom.dot (Int.ofNat 1) q219 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _
                                                   (@Oom.eq_le _ _ (@Scale.P_eq c))) q552
                                                 have q554 := Oom.fuse_pos _ _ _ _ _ _ q199 rfl rfl rfl true _ q215 (Oom.FM.Forward.toHolds _ _ q553)
                                                 have q555 := Oom.fuse_neg _ _ _ _ _ _ q194 rfl rfl rfl false false q554
                                                 have q556 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001) (Int.ofNat 1)
                                                 have q557 := Oom.fuse_left _ _ _ _ _ _ q556 q4 (Int.ofNat 4) (Int.ofNat 4) rfl
                                                 have q558 := Oom.fuse_left _ _ _ _ _ _ q557 q6 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                                 have q559 := Oom.fuse_right _ _ _ _ _ _ q558 q8 (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999999) rfl
                                                 have q560 := Oom.fuse_cancel _ _ _ _ _ _ q559 q10 (Int.negSucc 1000000000000000000) (Int.ofNat 1) rfl
                                                 have q561 := Oom.fuse_both _ _ _ _ _ _ q560 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                 have q562 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000) (Int.ofNat 1)
                                                 have q563 := Oom.fuse_left _ _ _ _ _ _ q562 q4 (Int.ofNat 4) (Int.ofNat 4) rfl
                                                 have q564 := Oom.fuse_both _ _ _ _ _ _ q563 q6 (Int.negSucc 9999) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000001000000000000000000000000000000009999) rfl
                                                 have q565 := Oom.fuse_cancel _ _ _ _ _ _ q564 q8 (Int.negSucc 1000000000000000000999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q566 := Oom.fuse_both _ _ _ _ _ _ q565 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                 have q567 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000010000) (Int.ofNat 1)
                                                 have q568 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995)
                                                 have q569 := Oom.fuse_both _ _ _ _ _ _ q567 q4 (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) q568
                                                 have q570 := Oom.fuse_cancel _ _ _ _ _ _ q569 q6 (Int.negSucc 1000000000000000001000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q571 := Oom.fuse_both _ _ _ _ _ _ q570 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                 have q572 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996)
                                                   (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                 have q573 := Oom.fuse_cancel _ _ _ _ _ _ q572 q4 (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q574 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                 have q575 := Oom.fuse_both _ _ _ _ _ _ q573 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                   (Int.negSucc 0) q574
                                                 have q576 := Oom.fuse_pos _ _ _ _ _ _ q575 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q375
                                                 have q577 := Oom.fuse_pos _ _ _ _ _ _ q571 rfl rfl rfl true _ q576 q395
                                                 have q578 := Oom.fuse_pos _ _ _ _ _ _ q566 rfl rfl rfl true _ q577 q450
                                                 have q579 := Oom.fuse_pos _ _ _ _ _ _ q561 rfl rfl rfl true _ q578 q466
                                                 have q580 := Oom.fuse_both _ _ _ _ _ _ q519 q10 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000) rfl
                                                 have q581 := Oom.fuse_cancel _ _ _ _ _ _ q580 q12 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q582 := Oom.fuse_both _ _ _ _ _ _ q581 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                 have q583 := Oom.fuse_pos _ _ _ _ _ _ q582 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q579 q482
                                                 have q584 := Oom.fuse_cancel _ _ _ _ _ _ q177 q178 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q585 := Oom.fuse_both _ _ _ _ _ _ q584 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                 have q586 := Oom.fuse_neg _ _ _ _ _ _ q585 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q583
                                                 have q587 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q189 q555 q586)
                                                 have q588 := Oom.fuse_cancel _ _ _ _ _ _ q170 q178 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                 have q589 := Oom.fuse_both _ _ _ _ _ _ q588 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q590 := Oom.fuse_pos _ _ _ _ _ _ q589 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q587
                                                 have q591 := Oom.fuse_neg _ _ _ _ _ _ q181 rfl rfl rfl false false q590
                                                 have q592 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q152 (Oom.dot (Int.ofNat 1) q178 Oom.dotZ)))) _ q173 q591
                                                 have q593 := Oom.fuse_pos _ _ _ _ _ _ q172 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q592)
                                                 have q594 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ q141) _ (shield_eq 400) (@Eq.refl Bool true)
                                                 have q595 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 400)
                                                 have q596 := Oom.fuse_right _ _ _ _ _ _ q595 q4 (Int.ofNat 400) (Int.negSucc 0) rfl
                                                 have q597 := Oom.fuse_left _ _ _ _ _ _ q596 q492 (Int.ofNat 400) (Int.ofNat 1) rfl
                                                 have q598 := Oom.fuse_cancel _ _ _ _ _ _ q597 q151 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q599 := Oom.fuse_both _ _ _ _ _ _ q598 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                 have q600 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.s_eq c))
                                                 have q601 := Oom.fuse_right _ _ _ _ _ _ q3 q4 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                 have q602 := Oom.fuse_left _ _ _ _ _ _ q601 q497 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q603 := Oom.fuse_cancel _ _ _ _ _ _ q602 q492 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q604 := Oom.fuse_both _ _ _ _ _ _ q603 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q605 := Oom.fuse_cancel _ _ _ _ _ _ q20 q4 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q606 := Oom.fuse_cancel _ _ _ _ _ _ q605 q497 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                 have q607 := Oom.fuse_both _ _ _ _ _ _ q606 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                 have q608 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q497 (Oom.dot (Int.ofNat 1) q4 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.S)))
                                                 have q609 := Oom.fuse_pos _ _ _ _ _ _ q607 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q608
                                                 have q610 := Oom.fuse_neg _ _ _ _ _ _ q604 rfl rfl rfl false false q609
                                                 have q611 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q492 (Oom.dot (Int.ofNat 1) q497 Oom.dotZ)))) _ q600 q610
                                                 have q612 := Oom.fuse_cancel _ _ _ _ _ _ q605 q492 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                 have q613 := Oom.fuse_both _ _ _ _ _ _ q612 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                 have q614 := Oom.fuse_pos _ _ _ _ _ _ q613 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q611)
                                                 have q615 := Oom.fuse_neg _ _ _ _ _ _ q599 rfl rfl rfl false false q614
                                                 have q616 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 400) (Int.ofNat 400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                 have q617 := Oom.fuse_cancel _ _ _ _ _ _ q616 q4 (Int.negSucc 399) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q618 := @Eq.refl ℤ (Int.negSucc 400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                 have q619 := Oom.fuse_both _ _ _ _ _ _ q617 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                   (Int.negSucc 0) q618
                                                 have q620 := Oom.fuse_pos _ _ _ _ _ _ q619 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q375
                                                 have q621 := Oom.fuse_right _ _ _ _ _ _ q3 q4 (Int.ofNat 400) (Int.negSucc 399) rfl
                                                 have q622 := Oom.fuse_cancel _ _ _ _ _ _ q621 q151 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q623 := Oom.fuse_both _ _ _ _ _ _ q622 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                 have q624 := Oom.fuse_neg _ _ _ _ _ _ q623 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q620
                                                 have q625 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q151 (Oom.dot (Int.ofNat 400) q492 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                   (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q151 Oom.dotZ))) _ q594 q615 q624
                                                 have q626 := Oom.fuse_pos _ _ _ _ _ _ q166 rfl rfl rfl true _ q593 (Oom.FM.Forward.toHolds _ _ q625)
                                                 have q627 := Oom.fuse_neg _ _ _ _ _ _ q159 rfl rfl rfl false false q626
                                                 have q628 := Oom.fuse_left _ _ _ _ _ _ q20 q4 (Int.negSucc 395) (Int.negSucc 395) rfl
                                                 have q629 := Oom.fuse_left _ _ _ _ _ _ q628 q6 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                                 have q630 := Oom.fuse_both _ _ _ _ _ _ q629 q10 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000) rfl
                                                 have q631 := Oom.fuse_cancel _ _ _ _ _ _ q630 q12 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q632 := Oom.fuse_both _ _ _ _ _ _ q631 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                 have q633 := Oom.fuse_left _ _ _ _ _ _ q556 q4 (Int.negSucc 395) (Int.negSucc 395) rfl
                                                 have q634 := Oom.fuse_left _ _ _ _ _ _ q633 q6 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                                 have q635 := Oom.fuse_right _ _ _ _ _ _ q634 q8 (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999999) rfl
                                                 have q636 := Oom.fuse_cancel _ _ _ _ _ _ q635 q10 (Int.negSucc 1000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q637 := Oom.fuse_both _ _ _ _ _ _ q636 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                 have q638 := Oom.fuse_left _ _ _ _ _ _ q562 q4 (Int.negSucc 395) (Int.negSucc 395) rfl
                                                 have q639 := Oom.fuse_both _ _ _ _ _ _ q638 q6 (Int.negSucc 9999) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000001000000000000000000000000000000009999) rfl
                                                 have q640 := Oom.fuse_cancel _ _ _ _ _ _ q639 q8 (Int.negSucc 1000000000000000000999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q641 := Oom.fuse_both _ _ _ _ _ _ q640 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                 have q642 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000010000000000000000000396)
                                                   (Int.ofNat 1000000000000000001000000000000000000000000000000010000000000000000000396000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                 have q643 := Oom.fuse_cancel _ _ _ _ _ _ q642 q4 (Int.negSucc 1000000000000000001000000000000000000000000000000010000000000000000000395) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q644 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000010000000000000000000396000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                 have q645 := Oom.fuse_both _ _ _ _ _ _ q643 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                   (Int.negSucc 0) q644
                                                 have q646 := Oom.fuse_pos _ _ _ _ _ _ q645 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q375
                                                 have q647 := Oom.fuse_both _ _ _ _ _ _ q567 q4 (Int.negSucc 395) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000001000000000000000000000000000000010000000000000000000395) rfl
                                                 have q648 := Oom.fuse_cancel _ _ _ _ _ _ q647 q6 (Int.negSucc 1000000000000000001000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q649 := Oom.fuse_both _ _ _ _ _ _ q648 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                 have q650 := Oom.fuse_pos _ _ _ _ _ _ q649 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q646 q395
                                                 have q651 := Oom.fuse_pos _ _ _ _ _ _ q641 rfl rfl rfl true _ q650 q450
                                                 have q652 := Oom.fuse_pos _ _ _ _ _ _ q637 rfl rfl rfl true _ q651 q466
                                                 have q653 := Oom.fuse_pos _ _ _ _ _ _ q632 rfl rfl rfl true _ q652 q482
                                                 have q654 := Oom.fuse_cancel _ _ _ _ _ _ q140 q142 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q655 := Oom.fuse_both _ _ _ _ _ _ q654 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                 have q656 := Oom.fuse_neg _ _ _ _ _ _ q655 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q653
                                                 have q657 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q155 q627 q656)
                                                 have q658 := Oom.fuse_pos _ _ _ _ _ _ q149 rfl rfl rfl true _ Oom.miss_zero q657
                                                 have q659 := Oom.fuse_neg _ _ _ _ _ _ q145 rfl rfl rfl false false q658
                                                 have q660 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q89 (Oom.dot (Int.ofNat 1) q142 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _
                                                   (@Oom.eq_le _ _ rfl)) q659
                                                 have q661 := Oom.fuse_pos _ _ _ _ _ _ q98 rfl rfl rfl true _ q138 (Oom.FM.Forward.toHolds _ _ q660)
                                                 have q662 := Oom.fuse_neg _ _ _ _ _ _ q92 rfl rfl rfl false false q661
                                                 have q663 := Oom.fuse_left _ _ _ _ _ _ q629 q8 (Int.ofNat 10) (Int.ofNat 10) rfl
                                                 have q664 := Oom.fuse_both _ _ _ _ _ _ q663 q10 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000) (@Eq.refl ℤ (Int.negSucc 1000000000000000000))
                                                 have q665 := Oom.fuse_cancel _ _ _ _ _ _ q664 q12 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q666 := Oom.fuse_both _ _ _ _ _ _ q665 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                 have q667 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990) (Int.ofNat 1)
                                                 have q668 := Oom.fuse_left _ _ _ _ _ _ q667 q4 (Int.negSucc 395) (Int.negSucc 395) rfl
                                                 have q669 := Oom.fuse_both _ _ _ _ _ _ q668 q6 (Int.negSucc 9999) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999990000000000000009999) rfl
                                                 have q670 := Oom.fuse_cancel _ _ _ _ _ _ q669 q8 (Int.negSucc 1000000000000000000999999999999999989) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q671 := Oom.fuse_both _ _ _ _ _ _ q670 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                 have q672 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990000000000000010000) (Int.ofNat 1)
                                                 have q673 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999990000000000000010000000000000000000395)
                                                 have q674 := Oom.fuse_both _ _ _ _ _ _ q672 q4 (Int.negSucc 395) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999990000000000000010000000000000000000395) q673
                                                 have q675 := Oom.fuse_cancel _ _ _ _ _ _ q674 q6 (Int.negSucc 1000000000000000000999999999999999990000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q676 := Oom.fuse_both _ _ _ _ _ _ q675 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                 have q677 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990000000000000010000000000000000000396)
                                                   (Int.ofNat 1000000000000000000999999999999999990000000000000010000000000000000000396000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                 have q678 := Oom.fuse_cancel _ _ _ _ _ _ q677 q4 (Int.negSucc 1000000000000000000999999999999999990000000000000010000000000000000000395) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q679 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999990000000000000010000000000000000000396000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                 have q680 := Oom.fuse_both _ _ _ _ _ _ q678 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                   (Int.negSucc 0) q679
                                                 have q681 := Oom.fuse_pos _ _ _ _ _ _ q680 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q375
                                                 have q682 := Oom.fuse_pos _ _ _ _ _ _ q676 rfl rfl rfl true _ q681 q395
                                                 have q683 := Oom.fuse_pos _ _ _ _ _ _ q671 rfl rfl rfl true _ q682 q450
                                                 have q684 := Oom.fuse_both _ _ _ _ _ _ q634 q8 (Int.ofNat 10) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999989) rfl
                                                 have q685 := Oom.fuse_cancel _ _ _ _ _ _ q684 q10 (Int.negSucc 1000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q686 := Oom.fuse_both _ _ _ _ _ _ q685 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                 have q687 := Oom.fuse_pos _ _ _ _ _ _ q686 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q683 q466
                                                 have q688 := Oom.fuse_pos _ _ _ _ _ _ q666 rfl rfl rfl true _ q687 q482
                                                 have q689 := Oom.fuse_cancel _ _ _ _ _ _ q75 q76 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q690 := Oom.fuse_both _ _ _ _ _ _ q689 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                 have q691 := Oom.fuse_neg _ _ _ _ _ _ q690 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q688
                                                 have q692 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q76 (Oom.dot (Int.ofNat 1) q89 (Oom.dot (Int.negSucc 0) q87 Oom.dotZ)))))
                                                   (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q76 Oom.dotZ))) _ (And.left q86) q662 q691
                                                 have q693 := Oom.fuse_pos _ _ _ _ _ _ q85 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q692)
                                                 have q694 := Oom.fuse_neg _ _ _ _ _ _ q79 rfl rfl rfl false false q693
                                                 have q695 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q29 (Oom.dot (Int.ofNat 1) q76 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q71) q694
                                                 have q696 := Oom.fuse_pos _ _ _ _ _ _ q45 rfl rfl rfl true _ q70 (Oom.FM.Forward.toHolds _ _ q695)
                                                 have q697 := Oom.fuse_neg _ _ _ _ _ _ q38 rfl rfl rfl false false q696
                                                 have q698 := Oom.fuse_left _ _ _ _ _ _ q628 q6 (Int.negSucc 10000) (Int.negSucc 10000) rfl
                                                 have q699 := Oom.fuse_left _ _ _ _ _ _ q698 q8 (Int.ofNat 10) (Int.ofNat 10) rfl
                                                 have q700 := Oom.fuse_both _ _ _ _ _ _ q699 q10 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000) (@Eq.refl ℤ (Int.negSucc 1000000000000000000))
                                                 have q701 := Oom.fuse_cancel _ _ _ _ _ _ q700 q12 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q702 := Oom.fuse_both _ _ _ _ _ _ q701 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                 have q703 := Oom.fuse_left _ _ _ _ _ _ q633 q6 (Int.negSucc 10000) (Int.negSucc 10000) rfl
                                                 have q704 := Oom.fuse_both _ _ _ _ _ _ q703 q8 (Int.ofNat 10) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999989) rfl
                                                 have q705 := Oom.fuse_cancel _ _ _ _ _ _ q704 q10 (Int.negSucc 1000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q706 := Oom.fuse_both _ _ _ _ _ _ q705 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                 have q707 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990000000000000010001) (Int.ofNat 1)
                                                 have q708 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999990000000000000010001000000000000000395)
                                                 have q709 := Oom.fuse_both _ _ _ _ _ _ q707 q4 (Int.negSucc 395) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999990000000000000010001000000000000000395) q708
                                                 have q710 := Oom.fuse_cancel _ _ _ _ _ _ q709 q6 (Int.negSucc 1000000000000000000999999999999999990000000000000010000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q711 := Oom.fuse_both _ _ _ _ _ _ q710 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                 have q712 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990000000000000010001000000000000000396)
                                                   (Int.ofNat 1000000000000000000999999999999999990000000000000010001000000000000000396000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                 have q713 := Oom.fuse_cancel _ _ _ _ _ _ q712 q4 (Int.negSucc 1000000000000000000999999999999999990000000000000010001000000000000000395) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q714 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999990000000000000010001000000000000000396000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                 have q715 := Oom.fuse_both _ _ _ _ _ _ q713 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                   (Int.negSucc 0) q714
                                                 have q716 := Oom.fuse_pos _ _ _ _ _ _ q715 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q375
                                                 have q717 := Oom.fuse_pos _ _ _ _ _ _ q711 rfl rfl rfl true _ q716 q395
                                                 have q718 := Oom.fuse_both _ _ _ _ _ _ q668 q6 (Int.negSucc 10000) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999990000000000000010000) rfl
                                                 have q719 := Oom.fuse_cancel _ _ _ _ _ _ q718 q8 (Int.negSucc 1000000000000000000999999999999999989) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q720 := Oom.fuse_both _ _ _ _ _ _ q719 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                 have q721 := Oom.fuse_pos _ _ _ _ _ _ q720 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q717 q450
                                                 have q722 := Oom.fuse_pos _ _ _ _ _ _ q706 rfl rfl rfl true _ q721 q466
                                                 have q723 := Oom.fuse_pos _ _ _ _ _ _ q702 rfl rfl rfl true _ q722 q482
                                                 have q724 := Oom.fuse_cancel _ _ _ _ _ _ q13 q15 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q725 := Oom.fuse_both _ _ _ _ _ _ q724 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                 have q726 := Oom.fuse_neg _ _ _ _ _ _ q725 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q723
                                                 have q727 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q34 q697 q726)
                                                 have q728 := Oom.fuse_pos _ _ _ _ _ _ q27 rfl rfl rfl true _ Oom.miss_zero q727
                                                 have q729 := Oom.fuse_neg _ _ _ _ _ _ q19 rfl rfl rfl false false q728
                                                 have q730 := Oom.fuse_both _ _ _ _ _ _ q20 q4 (Int.ofNat 396) (Int.ofNat 4) (Int.ofNat 400) rfl
                                                 have q731 := Oom.fuse_both _ _ _ _ _ _ q730 q6 (Int.ofNat 10001) (Int.negSucc 10003) (Int.negSucc 2) rfl
                                                 have q732 := Oom.fuse_cancel _ _ _ _ _ _ q731 q8 (Int.negSucc 9) (Int.ofNat 10) rfl
                                                 have q733 := Oom.fuse_cancel _ _ _ _ _ _ q732 q10 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q734 := Oom.fuse_cancel _ _ _ _ _ _ q733 q12 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                 have q735 := Oom.fuse_cancel _ _ _ _ _ _ q734 q17 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q736 := Oom.fuse_both _ _ _ _ _ _ q735 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                 have q737 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 2999999999999999600)
                                                 have q738 := Oom.fuse_both _ _ _ _ _ _ q737 q4 (Int.ofNat 400) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                 have q739 := Oom.fuse_cancel _ _ _ _ _ _ q738 q6 (Int.negSucc 2) (Int.ofNat 1) rfl
                                                 have q740 := Oom.fuse_both _ _ _ _ _ _ q739 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q741 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                 have q742 := Oom.fuse_cancel _ _ _ _ _ _ q741 q4 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q743 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                 have q744 := Oom.fuse_both _ _ _ _ _ _ q742 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                   (Int.negSucc 0) q743
                                                 have q745 := Oom.fuse_pos _ _ _ _ _ _ q744 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q375
                                                 have q746 := Oom.fuse_pos _ _ _ _ _ _ q740 rfl rfl rfl true _ q745 q395
                                                 let q748 := Oom.L q2
                                                 have q751 := Oom.fuse_right _ _ _ _ _ _ q3 q4 (Int.ofNat 4) (Int.negSucc 3) rfl
                                                 have q752 := Oom.fuse_right _ _ _ _ _ _ q751 q6 (Int.negSucc 10003) (Int.ofNat 10004) rfl
                                                 have q753 := Oom.fuse_right _ _ _ _ _ _ q752 q8 (Int.ofNat 10) (Int.negSucc 9) rfl
                                                 have q754 := Oom.fuse_right _ _ _ _ _ _ q753 q10 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                 have q755 := Oom.fuse_right _ _ _ _ _ _ q754 q12 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q756 := Oom.fuse_left _ _ _ _ _ _ q755 q748 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q757 := Oom.fuse_cancel _ _ _ _ _ _ q756 q17 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q758 := Oom.fuse_both _ _ _ _ _ _ q757 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                 have q759 := Oom.fuse_cancel _ _ _ _ _ _ q20 q4 (Int.negSucc 3) (Int.ofNat 4) rfl
                                                 have q760 := Oom.fuse_cancel _ _ _ _ _ _ q759 q6 (Int.ofNat 10004) (Int.negSucc 10003) rfl
                                                 have q761 := Oom.fuse_cancel _ _ _ _ _ _ q760 q8 (Int.negSucc 9) (Int.ofNat 10) rfl
                                                 have q762 := Oom.fuse_cancel _ _ _ _ _ _ q761 q10 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q763 := Oom.fuse_cancel _ _ _ _ _ _ q762 q12 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                 have q764 := Oom.fuse_cancel _ _ _ _ _ _ q763 q748 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q765 := Oom.fuse_both _ _ _ _ _ _ q764 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                 let q767 := Oom.L (c.p ^ 4)
                                                 let q768 := Oom.L (c.E / c.H)
                                                 let q769 := Oom.dot (Int.negSucc 0) q768 Oom.dotZ
                                                 have q773 := fun (q766 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q748 (Oom.dot (Int.negSucc 0) q767 q769)))) (q770 : Oom.Miss false (Oom.dot
                                                   (Int.negSucc 0) Oom.dotU q769)) (q771 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q767 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl
                                                   (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q748 _ _ _ (@Oom.Order.step _ _ q768 q767 _ q769 rfl) rfl) q766) q770 q771
                                                 have q774 := Oom.fuse_left _ _ _ _ _ _ q755 q768 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q775 := Oom.fuse_left _ _ _ _ _ _ q774 q767 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                 have q776 := Oom.fuse_cancel _ _ _ _ _ _ q775 q748 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q777 := Oom.fuse_both _ _ _ _ _ _ q776 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q778 := Oom.fuse_left _ _ _ _ _ _ q20 q4 (Int.negSucc 3) (Int.negSucc 3) rfl
                                                 have q779 := Oom.fuse_both _ _ _ _ _ _ q778 q6 (Int.ofNat 10004) (Int.negSucc 3) (Int.ofNat 10000) rfl
                                                 have q780 := Oom.fuse_left _ _ _ _ _ _ q779 q8 (Int.negSucc 9) (Int.negSucc 9) rfl
                                                 have q781 := Oom.fuse_left _ _ _ _ _ _ q780 q10 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                 have q782 := Oom.fuse_left _ _ _ _ _ _ q781 q12 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q783 := Oom.fuse_left _ _ _ _ _ _ q782 q768 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q784 := Oom.fuse_cancel _ _ _ _ _ _ q783 q767 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q785 := Oom.fuse_both _ _ _ _ _ _ q784 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                 have q786 := Oom.fuse_cancel _ _ _ _ _ _ q759 q6 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                                                 have q787 := Oom.fuse_cancel _ _ _ _ _ _ q786 q8 (Int.negSucc 9) (Int.ofNat 10) rfl
                                                 have q788 := Oom.fuse_cancel _ _ _ _ _ _ q787 q10 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q789 := Oom.fuse_cancel _ _ _ _ _ _ q788 q12 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q790 := Oom.fuse_cancel _ _ _ _ _ _ q789 q768 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q791 := Oom.fuse_both _ _ _ _ _ _ q790 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                 have q794 := Oom.binary_num _ _ (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true)
                                                 have q795 := Oom.binary_eq _ _ (Scale.T_eq c) (Binary.pow c.dT q794)
                                                 have q796 := Oom.binary_eq _ _ (Scale.p_eq c) (Binary.pow c.dp q794)
                                                 have q797 := Oom.binary_eq _ _ (Scale.h_eq c) (Binary.pow (shield 10000) q796)
                                                 have q798 := Oom.binary_eq _ _ (Scale.s_eq c) (Binary.pow c.S q794)
                                                 have q799 := Binary.div (Binary.mul (Binary.pow c.h q794) q797) (Binary.pow 4 q798)
                                                 have q800 := Binary.mul q795 (Oom.binary_eq _ _ (Scale.P_eq c) q799)
                                                 have q801 := Oom.binary_eq _ _ (Scale.H_eq c) (Binary.pow c.dH q794)
                                                 have q803 := fun (q792 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q768 (Oom.dot (Int.ofNat 1) q87 (Oom.dot (Int.negSucc 0) q152 Oom.dotZ)))))
                                                   (q793 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q87 Oom.dotZ))) => Oom.Laws.L_div_exact _ _ _ rfl (Oom.binary_eq _ _ (Scale.E_eq c) q800) q801
                                                   (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q768 _ _ _ (@Oom.Order.step _ _ q152 q87 _ _ rfl) rfl) q792) q793
                                                 have q804 := Oom.fuse_right _ _ _ _ _ _ q751 q6 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                                                 have q805 := Oom.fuse_right _ _ _ _ _ _ q804 q8 (Int.ofNat 10) (Int.negSucc 9) rfl
                                                 have q806 := Oom.fuse_right _ _ _ _ _ _ q805 q10 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                 have q807 := Oom.fuse_right _ _ _ _ _ _ q806 q12 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                 have q808 := Oom.fuse_left _ _ _ _ _ _ q807 q152 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q809 := Oom.fuse_left _ _ _ _ _ _ q808 q87 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q810 := Oom.fuse_cancel _ _ _ _ _ _ q809 q768 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q811 := Oom.fuse_both _ _ _ _ _ _ q810 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                 have q812 := Oom.fuse_left _ _ _ _ _ _ q778 q6 (Int.ofNat 10000) (Int.ofNat 10000) rfl
                                                 have q813 := Oom.fuse_cancel _ _ _ _ _ _ q812 q8 (Int.negSucc 9) (Int.ofNat 10) rfl
                                                 have q814 := Oom.fuse_left _ _ _ _ _ _ q813 q10 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                 have q815 := Oom.fuse_left _ _ _ _ _ _ q814 q12 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                 have q816 := Oom.fuse_left _ _ _ _ _ _ q815 q152 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q817 := Oom.fuse_cancel _ _ _ _ _ _ q816 q87 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                 have q818 := Oom.fuse_both _ _ _ _ _ _ q817 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                 have q819 := Oom.fuse_cancel _ _ _ _ _ _ q786 q10 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                 have q820 := Oom.fuse_cancel _ _ _ _ _ _ q819 q12 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q821 := Oom.fuse_cancel _ _ _ _ _ _ q820 q152 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q822 := Oom.fuse_both _ _ _ _ _ _ q821 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q825 := fun (q823 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q152 q186))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.E_eq c)))
                                                   (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q178 q152 _ q186 rfl) q823)
                                                 have q826 := Oom.fuse_right _ _ _ _ _ _ q804 q10 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q827 := Oom.fuse_right _ _ _ _ _ _ q826 q12 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                 have q828 := Oom.fuse_left _ _ _ _ _ _ q827 q178 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                 have q829 := Oom.fuse_cancel _ _ _ _ _ _ q828 q152 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q830 := Oom.fuse_both _ _ _ _ _ _ q829 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                 have q835 := fun (q831 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q178 (Oom.dot (Int.negSucc 0) q183 (Oom.dot (Int.negSucc 0) q184 Oom.dotZ)))))
                                                   (q832 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q184 Oom.dotZ))) (q833 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                                   (Int.negSucc 0) q183 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q178 _ _ _ (@Oom.Order.step _ _ q184 q183 _ _ rfl) rfl) q831) q832 q833
                                                 have q836 := Oom.fuse_left _ _ _ _ _ _ q826 q184 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q837 := Oom.fuse_right _ _ _ _ _ _ q836 q12 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                 have q838 := Oom.fuse_left _ _ _ _ _ _ q837 q183 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                 have q839 := Oom.fuse_cancel _ _ _ _ _ _ q838 q178 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q840 := Oom.fuse_both _ _ _ _ _ _ q839 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                 have q841 := Oom.fuse_left _ _ _ _ _ _ q786 q10 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q842 := Oom.fuse_left _ _ _ _ _ _ q841 q184 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                 have q843 := Oom.fuse_cancel _ _ _ _ _ _ q842 q12 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q844 := Oom.fuse_cancel _ _ _ _ _ _ q843 q183 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q845 := Oom.fuse_both _ _ _ _ _ _ q844 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                 have q848 := fun (q846 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q184 (Oom.dot (Int.negSucc 0) q202 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                                                   (Oom.eq_bwd _ _ (Scale.T_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q202 q184 _ _ rfl) q846)
                                                 have q849 := Oom.fuse_right _ _ _ _ _ _ q3 q10 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q850 := Oom.fuse_left _ _ _ _ _ _ q849 q202 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q851 := Oom.fuse_cancel _ _ _ _ _ _ q850 q184 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q852 := Oom.fuse_both _ _ _ _ _ _ q851 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q853 := Oom.fuse_cancel _ _ _ _ _ _ q20 q10 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                 have q854 := Oom.fuse_cancel _ _ _ _ _ _ q853 q202 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q855 := Oom.fuse_both _ _ _ _ _ _ q854 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                 have q856 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q202 (Oom.dot (Int.negSucc 0) q10 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dT)))
                                                 have q857 := Oom.fuse_pos _ _ _ _ _ _ q855 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q856
                                                 have q858 := Oom.fuse_neg _ _ _ _ _ _ q852 rfl rfl rfl false false q857
                                                 have q859 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q848 q858)
                                                 have q860 := Oom.fuse_cancel _ _ _ _ _ _ q853 q184 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q861 := Oom.fuse_both _ _ _ _ _ _ q860 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                 have q862 := Oom.fuse_pos _ _ _ _ _ _ q861 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q859
                                                 have q865 := fun (q863 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q183 q227))) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@Oom.eq_bwd _ _ (Scale.P_eq c)))
                                                   (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q219 q183 _ q227 rfl) q863)
                                                 have q866 := Oom.fuse_right _ _ _ _ _ _ q804 q12 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q867 := Oom.fuse_left _ _ _ _ _ _ q866 q219 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                 have q868 := Oom.fuse_cancel _ _ _ _ _ _ q867 q183 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q869 := Oom.fuse_both _ _ _ _ _ _ q868 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 let q872 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q224 Oom.dotZ)
                                                 have q874 := fun (q870 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q219 (Oom.dot (Int.ofNat 1) q224 q247)))) (q871 : Oom.Miss false q872) =>
                                                   Oom.Laws.L_div_exact _ _ _ rfl (Binary.mul (Binary.pow c.h q794) q797) (Binary.pow 4 q798) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q219 _ _ _
                                                   (@Oom.Order.step _ _ q225 q224 _ q247 rfl) rfl) q870) q871
                                                 have q875 := Oom.fuse_left _ _ _ _ _ _ q866 q225 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q876 := Oom.fuse_left _ _ _ _ _ _ q875 q224 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                 have q877 := Oom.fuse_cancel _ _ _ _ _ _ q876 q219 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q878 := Oom.fuse_both _ _ _ _ _ _ q877 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q879 := Oom.fuse_left _ _ _ _ _ _ q759 q6 (Int.ofNat 10000) (Int.ofNat 10000) rfl
                                                 have q880 := Oom.fuse_left _ _ _ _ _ _ q879 q12 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q881 := Oom.fuse_left _ _ _ _ _ _ q880 q225 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                 have q882 := Oom.fuse_cancel _ _ _ _ _ _ q881 q224 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q883 := Oom.fuse_both _ _ _ _ _ _ q882 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                 have q884 := Oom.fuse_cancel _ _ _ _ _ _ q20 q6 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                                                 have q885 := Oom.fuse_cancel _ _ _ _ _ _ q884 q12 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                 have q886 := Oom.fuse_cancel _ _ _ _ _ _ q885 q225 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q887 := Oom.fuse_both _ _ _ _ _ _ q886 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 let q889 := Oom.dot (Int.negSucc 0) q245 Oom.dotZ
                                                 have q893 := fun (q888 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q225 (Oom.dot (Int.negSucc 0) q244 q889)))) (q890 : Oom.Miss false (Oom.dot
                                                   (Int.negSucc 0) Oom.dotU q889)) (q891 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q244 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl
                                                   (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q225 _ _ _ (@Oom.Order.step _ _ q245 q244 _ q889 rfl) rfl) q888) q890 q891
                                                 have q894 := Oom.fuse_right _ _ _ _ _ _ q3 q6 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                                                 have q895 := Oom.fuse_right _ _ _ _ _ _ q894 q12 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q896 := Oom.fuse_left _ _ _ _ _ _ q895 q245 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q897 := Oom.fuse_left _ _ _ _ _ _ q896 q244 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                 have q898 := Oom.fuse_cancel _ _ _ _ _ _ q897 q225 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q899 := Oom.fuse_both _ _ _ _ _ _ q898 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                 have q900 := Oom.fuse_left _ _ _ _ _ _ q884 q12 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q901 := Oom.fuse_left _ _ _ _ _ _ q900 q245 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q902 := Oom.fuse_cancel _ _ _ _ _ _ q901 q244 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q903 := Oom.fuse_both _ _ _ _ _ _ q902 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q904 := Oom.fuse_cancel _ _ _ _ _ _ q20 q12 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                 have q905 := Oom.fuse_cancel _ _ _ _ _ _ q904 q245 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q906 := Oom.fuse_both _ _ _ _ _ _ q905 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                 have q907 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q245 (Oom.dot (Int.negSucc 0) q12 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ q217))
                                                 have q908 := Oom.fuse_pos _ _ _ _ _ _ q906 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q907
                                                 have q911 := fun (q909 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q244 q400))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.h_eq c)))
                                                   (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q270 q244 _ q400 rfl) q909)
                                                 have q912 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.p ^ shield 10000)) _ (shield_eq 10000) (@Eq.refl Bool true)
                                                 have q913 := Oom.fuse_right _ _ _ _ _ _ q267 q6 (Int.negSucc 9999) (Int.ofNat 1) rfl
                                                 have q914 := Oom.fuse_left _ _ _ _ _ _ q913 q47 (Int.negSucc 9999) (Int.negSucc 0) rfl
                                                 have q915 := Oom.fuse_cancel _ _ _ _ _ _ q914 q270 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q916 := Oom.fuse_both _ _ _ _ _ _ q915 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q919 := fun (q917 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q47 (Oom.dot (Int.negSucc 0) q53 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                                                   (Oom.eq_bwd _ _ (Scale.p_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q53 q47 _ _ rfl) q917)
                                                 have q920 := Oom.fuse_right _ _ _ _ _ _ q3 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q921 := Oom.fuse_left _ _ _ _ _ _ q920 q53 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q922 := Oom.fuse_cancel _ _ _ _ _ _ q921 q47 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q923 := Oom.fuse_both _ _ _ _ _ _ q922 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q924 := Oom.fuse_cancel _ _ _ _ _ _ q20 q6 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                 have q925 := Oom.fuse_cancel _ _ _ _ _ _ q924 q53 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q926 := Oom.fuse_both _ _ _ _ _ _ q925 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                 have q927 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q53 (Oom.dot (Int.negSucc 0) q6 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dp)))
                                                 have q928 := Oom.fuse_pos _ _ _ _ _ _ q926 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q927
                                                 have q929 := Oom.fuse_neg _ _ _ _ _ _ q923 rfl rfl rfl false false q928
                                                 have q930 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q919 q929)
                                                 have q931 := Oom.fuse_cancel _ _ _ _ _ _ q924 q47 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q932 := Oom.fuse_both _ _ _ _ _ _ q931 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                 have q933 := Oom.fuse_pos _ _ _ _ _ _ q932 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q930
                                                 have q934 := Oom.fuse_neg _ _ _ _ _ _ q916 rfl rfl rfl false false q933
                                                 have q935 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q270 (Oom.dot (Int.negSucc 9999) q47 Oom.dotZ)))) _ q912 q934
                                                 have q936 := Oom.fuse_cancel _ _ _ _ _ _ q884 q270 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q937 := Oom.fuse_both _ _ _ _ _ _ q936 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                 have q938 := Oom.fuse_pos _ _ _ _ _ _ q937 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q935)
                                                 have q939 := Oom.fuse_left _ _ _ _ _ _ q894 q270 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q940 := Oom.fuse_cancel _ _ _ _ _ _ q939 q244 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q941 := Oom.fuse_both _ _ _ _ _ _ q940 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q942 := Oom.fuse_neg _ _ _ _ _ _ q941 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q938
                                                 have q943 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q911 q942)
                                                 have q944 := Oom.fuse_pos _ _ _ _ _ _ q903 rfl rfl rfl true _ q908 q943
                                                 have q945 := Oom.fuse_neg _ _ _ _ _ _ q899 rfl rfl rfl false false q944
                                                 have q946 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                                                 have q947 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                 have q948 := Oom.fuse_right _ _ _ _ _ _ q946 q4 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) q947
                                                 have q949 := Oom.fuse_cancel _ _ _ _ _ _ q948 q6 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q950 := Oom.fuse_both _ _ _ _ _ _ q949 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                 have q951 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                                   (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                 have q952 := Oom.fuse_cancel _ _ _ _ _ _ q951 q4 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q953 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                 have q954 := Oom.fuse_both _ _ _ _ _ _ q952 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                   (Int.negSucc 0) q953
                                                 have q955 := Oom.fuse_pos _ _ _ _ _ _ q954 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q375
                                                 have q956 := Oom.fuse_pos _ _ _ _ _ _ q950 rfl rfl rfl false _ q955 q395
                                                 have q957 := Oom.fuse_right _ _ _ _ _ _ q421 q6 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                                                 have q958 := Oom.fuse_cancel _ _ _ _ _ _ q957 q8 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q959 := Oom.fuse_both _ _ _ _ _ _ q958 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                 have q960 := Oom.fuse_pos _ _ _ _ _ _ q959 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q956 q450
                                                 have q961 := Oom.fuse_right _ _ _ _ _ _ q416 q8 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
                                                 have q962 := Oom.fuse_cancel _ _ _ _ _ _ q961 q10 (Int.negSucc 999999999999999999) (Int.ofNat 1) rfl
                                                 have q963 := Oom.fuse_both _ _ _ _ _ _ q962 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                 have q964 := Oom.fuse_pos _ _ _ _ _ _ q963 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q960 q466
                                                 have q965 := Oom.fuse_right _ _ _ _ _ _ q20 q10 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                                                 have q966 := Oom.fuse_cancel _ _ _ _ _ _ q965 q12 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q967 := Oom.fuse_both _ _ _ _ _ _ q966 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                 have q968 := Oom.fuse_pos _ _ _ _ _ _ q967 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q964 q482
                                                 have q969 := Oom.fuse_right _ _ _ _ _ _ q20 q12 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q970 := Oom.fuse_cancel _ _ _ _ _ _ q969 q245 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q971 := Oom.fuse_both _ _ _ _ _ _ q970 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                 have q972 := Oom.fuse_pos _ _ _ _ _ _ q971 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q968 q907
                                                 let q973 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q225 (Oom.dot (Int.negSucc 0) q12 (Oom.dot (Int.negSucc 9999) q6 Oom.dotZ)))
                                                 have q974 := Oom.FM.Forward.constImp (Oom.Miss false q973) _ q972
                                                 have q975 := Oom.fuse_right _ _ _ _ _ _ q20 q6 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                                 have q976 := Oom.fuse_cancel _ _ _ _ _ _ q975 q244 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q977 := Oom.fuse_both _ _ _ _ _ _ q976 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                 have q978 := Oom.fuse_pos _ _ _ _ _ _ q379 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q375
                                                 have q979 := Oom.fuse_pos _ _ _ _ _ _ q277 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q978 q395
                                                 have q980 := Oom.fuse_pos _ _ _ _ _ _ q977 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q979 q943
                                                 have q981 := Oom.FM.Forward.constImp (Oom.Miss false q973) _ q980
                                                 have q982 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q893 q945 q974 q981)
                                                 have q983 := Oom.fuse_pos _ _ _ _ _ _ q887 rfl rfl rfl true _ Oom.miss_zero q982
                                                 have q984 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.s ^ 4)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
                                                 have q985 := Oom.fuse_right _ _ _ _ _ _ q490 q4 (Int.ofNat 4) (Int.negSucc 0) rfl
                                                 have q986 := Oom.fuse_left _ _ _ _ _ _ q985 q492 (Int.ofNat 4) (Int.ofNat 1) rfl
                                                 have q987 := Oom.fuse_cancel _ _ _ _ _ _ q986 q224 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q988 := Oom.fuse_both _ _ _ _ _ _ q987 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q989 := Oom.fuse_neg _ _ _ _ _ _ q988 rfl rfl rfl false false q614
                                                 have q990 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                 have q991 := Oom.fuse_cancel _ _ _ _ _ _ q990 q4 (Int.negSucc 3) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q992 := @Eq.refl ℤ (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                 have q993 := Oom.fuse_both _ _ _ _ _ _ q991 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                   (Int.negSucc 0) q992
                                                 have q994 := Oom.fuse_pos _ _ _ _ _ _ q993 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q375
                                                 have q995 := Oom.fuse_cancel _ _ _ _ _ _ q751 q224 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q996 := Oom.fuse_both _ _ _ _ _ _ q995 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                 have q997 := Oom.fuse_neg _ _ _ _ _ _ q996 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q994
                                                 have q998 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q224 (Oom.dot (Int.ofNat 4) q492 Oom.dotZ)))) (Oom.Miss false q872) _ q984 q989 q997
                                                 have q999 := Oom.fuse_pos _ _ _ _ _ _ q883 rfl rfl rfl true _ q983 (Oom.FM.Forward.toHolds _ _ q998)
                                                 have q1000 := Oom.fuse_neg _ _ _ _ _ _ q878 rfl rfl rfl false false q999
                                                 have q1001 := Oom.fuse_right _ _ _ _ _ _ q20 q4 (Int.negSucc 3) (Int.negSucc 3) rfl
                                                 have q1002 := Oom.fuse_cancel _ _ _ _ _ _ q1001 q224 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q1003 := Oom.fuse_both _ _ _ _ _ _ q1002 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                 have q1004 := Oom.fuse_pos _ _ _ _ _ _ q993 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q375
                                                 have q1005 := Oom.fuse_pos _ _ _ _ _ _ q1003 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1004 (Oom.FM.Forward.toHolds _ _ q515)
                                                 let q1006 := Oom.dot (Int.negSucc 9999) q6 (Oom.dot (Int.ofNat 4) q4 Oom.dotZ)
                                                 have q1007 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q219 (Oom.dot (Int.negSucc 0) q12 q1006)))) _ q1005
                                                 have q1008 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q874 q1000 q1007)
                                                 have q1009 := Oom.fuse_cancel _ _ _ _ _ _ q786 q12 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                 have q1010 := Oom.fuse_cancel _ _ _ _ _ _ q1009 q219 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q1011 := Oom.fuse_both _ _ _ _ _ _ q1010 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q1012 := Oom.fuse_pos _ _ _ _ _ _ q1011 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1008
                                                 have q1013 := Oom.fuse_neg _ _ _ _ _ _ q869 rfl rfl rfl false false q1012
                                                 have q1014 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q865 q1013)
                                                 have q1015 := Oom.fuse_pos _ _ _ _ _ _ q845 rfl rfl rfl true _ q862 q1014
                                                 have q1016 := Oom.fuse_neg _ _ _ _ _ _ q840 rfl rfl rfl false false q1015
                                                 have q1017 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                   (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                 have q1018 := Oom.fuse_cancel _ _ _ _ _ _ q1017 q4 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q1019 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                 have q1020 := Oom.fuse_both _ _ _ _ _ _ q1018 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                   (Int.negSucc 0) q1019
                                                 have q1021 := Oom.fuse_pos _ _ _ _ _ _ q1020 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q375
                                                 have q1022 := Oom.fuse_right _ _ _ _ _ _ q421 q4 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                                                 have q1023 := Oom.fuse_cancel _ _ _ _ _ _ q1022 q6 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q1024 := Oom.fuse_both _ _ _ _ _ _ q1023 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                 have q1025 := Oom.fuse_pos _ _ _ _ _ _ q1024 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1021 q395
                                                 have q1026 := Oom.fuse_right _ _ _ _ _ _ q416 q6 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
                                                 have q1027 := Oom.fuse_cancel _ _ _ _ _ _ q1026 q8 (Int.negSucc 999999999999999999) (Int.ofNat 1) rfl
                                                 have q1028 := Oom.fuse_both _ _ _ _ _ _ q1027 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                 have q1029 := Oom.fuse_pos _ _ _ _ _ _ q1028 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1025 q450
                                                 have q1030 := Oom.fuse_right _ _ _ _ _ _ q20 q8 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                                                 have q1031 := Oom.fuse_cancel _ _ _ _ _ _ q1030 q10 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q1032 := Oom.fuse_both _ _ _ _ _ _ q1031 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                 have q1033 := Oom.fuse_pos _ _ _ _ _ _ q1032 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1029 q466
                                                 have q1034 := Oom.fuse_right _ _ _ _ _ _ q20 q10 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q1035 := Oom.fuse_cancel _ _ _ _ _ _ q1034 q184 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q1036 := Oom.fuse_both _ _ _ _ _ _ q1035 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                 have q1037 := Oom.fuse_pos _ _ _ _ _ _ q1036 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1033 q859
                                                 let q1038 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q178 (Oom.dot (Int.negSucc 0) q12 (Oom.dot (Int.negSucc 0) q10 q1006)))
                                                 have q1039 := Oom.FM.Forward.constImp (Oom.Miss false q1038) _ q1037
                                                 have q1040 := Oom.fuse_right _ _ _ _ _ _ q20 q4 (Int.ofNat 4) (Int.ofNat 4) rfl
                                                 have q1041 := Oom.fuse_right _ _ _ _ _ _ q1040 q6 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                                 have q1042 := Oom.fuse_right _ _ _ _ _ _ q1041 q12 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q1043 := Oom.fuse_cancel _ _ _ _ _ _ q1042 q183 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q1044 := Oom.fuse_both _ _ _ _ _ _ q1043 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                 have q1045 := Oom.fuse_pos _ _ _ _ _ _ q535 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q375
                                                 have q1046 := Oom.fuse_pos _ _ _ _ _ _ q539 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1045 q395
                                                 have q1047 := Oom.fuse_pos _ _ _ _ _ _ q531 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1046 q450
                                                 have q1048 := Oom.fuse_pos _ _ _ _ _ _ q527 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1047 q466
                                                 have q1049 := Oom.fuse_pos _ _ _ _ _ _ q522 rfl rfl rfl false _ q1048 q482
                                                 have q1050 := Oom.fuse_pos _ _ _ _ _ _ q1044 rfl rfl rfl false _ q1049 q1014
                                                 have q1051 := Oom.FM.Forward.constImp (Oom.Miss false q1038) _ q1050
                                                 have q1052 := Oom.FM.Forward.lift3 _ _ _ _ q835 q1016 q1039 q1051
                                                 have q1053 := Oom.fuse_cancel _ _ _ _ _ _ q820 q178 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q1054 := Oom.fuse_both _ _ _ _ _ _ q1053 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q1055 := Oom.fuse_pos _ _ _ _ _ _ q1054 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1052)
                                                 have q1056 := Oom.fuse_neg _ _ _ _ _ _ q830 rfl rfl rfl false false q1055
                                                 have q1057 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q825 q1056)
                                                 have q1058 := Oom.fuse_pos _ _ _ _ _ _ q822 rfl rfl rfl true _ Oom.miss_zero q1057
                                                 have q1059 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.H_eq c))
                                                 have q1060 := Oom.fuse_right _ _ _ _ _ _ q3 q8 (Int.ofNat 10) (Int.negSucc 9) rfl
                                                 have q1061 := Oom.fuse_left _ _ _ _ _ _ q1060 q100 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q1062 := Oom.fuse_cancel _ _ _ _ _ _ q1061 q87 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q1063 := Oom.fuse_both _ _ _ _ _ _ q1062 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q1064 := Oom.Laws.V_le _ _ (Oom.eq_le _ _ (Scale.dH_eq c))
                                                 have q1065 := Oom.fuse_cancel _ _ _ _ _ _ q20 q8 (Int.negSucc 9) (Int.ofNat 10) rfl
                                                 have q1066 := Oom.fuse_cancel _ _ _ _ _ _ q1065 q109 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                 have q1067 := Oom.fuse_both _ _ _ _ _ _ q1066 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                 have q1068 := Oom.Laws.V_mul_l_up _ _ _ (@Eq.refl ℕ (10 * c.dJ)) _ (@Eq.refl ℕ 10)
                                                 have q1069 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q109 (Oom.dot (Int.ofNat 10) q8 Oom.dotZ))) q1068
                                                 have q1070 := Oom.fuse_pos _ _ _ _ _ _ q1067 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1069
                                                 have q1071 := Oom.fuse_left _ _ _ _ _ _ q1060 q109 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q1072 := Oom.fuse_cancel _ _ _ _ _ _ q1071 q108 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q1073 := Oom.fuse_both _ _ _ _ _ _ q1072 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q1074 := Oom.fuse_neg _ _ _ _ _ _ q1073 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1070
                                                 have q1075 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q108 (Oom.dot (Int.ofNat 1) q109 Oom.dotZ)))) _ q1064 q1074
                                                 have q1076 := Oom.fuse_cancel _ _ _ _ _ _ q1065 q108 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                 have q1077 := Oom.fuse_both _ _ _ _ _ _ q1076 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                 have q1078 := Oom.fuse_pos _ _ _ _ _ _ q1077 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1075)
                                                 have q1079 := Oom.fuse_left _ _ _ _ _ _ q1060 q108 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q1080 := Oom.fuse_cancel _ _ _ _ _ _ q1079 q100 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q1081 := Oom.fuse_both _ _ _ _ _ _ q1080 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q1082 := Oom.fuse_neg _ _ _ _ _ _ q1081 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1078
                                                 have q1083 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q100 (Oom.dot (Int.ofNat 1) q108 Oom.dotZ)))) _ (Oom.Laws.L_powTwo_up _ _
                                                   (@Eq.refl ℕ (2 ^ c.dH))) q1082
                                                 have q1084 := Oom.fuse_cancel _ _ _ _ _ _ q1065 q100 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                 have q1085 := Oom.fuse_both _ _ _ _ _ _ q1084 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                 have q1086 := Oom.fuse_pos _ _ _ _ _ _ q1085 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1083)
                                                 have q1087 := Oom.fuse_neg _ _ _ _ _ _ q1063 rfl rfl rfl false false q1086
                                                 have q1088 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q87 (Oom.dot (Int.ofNat 1) q100 Oom.dotZ)))) _ q1059 q1087
                                                 have q1089 := Oom.fuse_pos _ _ _ _ _ _ q818 rfl rfl rfl true _ q1058 (Oom.FM.Forward.toHolds _ _ q1088)
                                                 have q1090 := Oom.fuse_neg _ _ _ _ _ _ q811 rfl rfl rfl false false q1089
                                                 have q1091 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10) (Int.ofNat 1)
                                                 have q1092 := Oom.fuse_right _ _ _ _ _ _ q1091 q6 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999) rfl
                                                 have q1093 := Oom.fuse_cancel _ _ _ _ _ _ q1092 q8 (Int.negSucc 9) (Int.ofNat 1) rfl
                                                 have q1094 := Oom.fuse_both _ _ _ _ _ _ q1093 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                 have q1095 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000) (Int.ofNat 1)
                                                 have q1096 := Oom.fuse_right _ _ _ _ _ _ q1095 q4 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999999999999999999) rfl
                                                 have q1097 := Oom.fuse_cancel _ _ _ _ _ _ q1096 q6 (Int.negSucc 9999999999999999999) (Int.ofNat 1) rfl
                                                 have q1098 := Oom.fuse_both _ _ _ _ _ _ q1097 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                 have q1099 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000000000000000000)
                                                   (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                 have q1100 := Oom.fuse_cancel _ _ _ _ _ _ q1099 q4 (Int.negSucc 9999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q1101 := @Eq.refl ℤ (Int.negSucc 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                 have q1102 := Oom.fuse_both _ _ _ _ _ _ q1100 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                   (Int.negSucc 0) q1101
                                                 have q1103 := Oom.fuse_pos _ _ _ _ _ _ q1102 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q375
                                                 have q1104 := Oom.fuse_pos _ _ _ _ _ _ q1098 rfl rfl rfl false _ q1103 q395
                                                 have q1105 := Oom.fuse_pos _ _ _ _ _ _ q1094 rfl rfl rfl false _ q1104 q450
                                                 have q1106 := Oom.fuse_right _ _ _ _ _ _ q20 q8 (Int.negSucc 9) (Int.negSucc 9) rfl
                                                 have q1107 := Oom.fuse_cancel _ _ _ _ _ _ q1106 q87 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q1108 := Oom.fuse_both _ _ _ _ _ _ q1107 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                 have q1109 := Oom.fuse_pos _ _ _ _ _ _ q1108 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1105 q135
                                                 have q1110 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q768 (Oom.dot (Int.negSucc 0) q12 (Oom.dot (Int.negSucc 0) q10 (Oom.dot
                                                   (Int.ofNat 10) q8 q1006)))))) _ q1109
                                                 have q1111 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q803 q1090 q1110)
                                                 have q1112 := Oom.fuse_pos _ _ _ _ _ _ q791 rfl rfl rfl true _ Oom.miss_zero q1111
                                                 have q1113 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.p ^ 4)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
                                                 have q1114 := Oom.fuse_right _ _ _ _ _ _ q490 q6 (Int.negSucc 3) (Int.ofNat 1) rfl
                                                 have q1115 := Oom.fuse_left _ _ _ _ _ _ q1114 q47 (Int.negSucc 3) (Int.negSucc 0) rfl
                                                 have q1116 := Oom.fuse_cancel _ _ _ _ _ _ q1115 q767 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 have q1117 := Oom.fuse_both _ _ _ _ _ _ q1116 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q1118 := Oom.fuse_neg _ _ _ _ _ _ q1117 rfl rfl rfl false false q933
                                                 have q1119 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q767 (Oom.dot (Int.negSucc 3) q47 Oom.dotZ)))) _ q1113 q1118
                                                 have q1120 := Oom.fuse_pos _ _ _ _ _ _ q785 rfl rfl rfl true _ q1112 (Oom.FM.Forward.toHolds _ _ q1119)
                                                 have q1121 := Oom.fuse_neg _ _ _ _ _ _ q777 rfl rfl rfl false false q1120
                                                 have q1122 := Oom.fuse_right _ _ _ _ _ _ q1041 q8 (Int.ofNat 10) (Int.ofNat 10) rfl
                                                 have q1123 := Oom.fuse_right _ _ _ _ _ _ q1122 q10 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q1124 := Oom.fuse_right _ _ _ _ _ _ q1123 q12 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                 have q1125 := Oom.fuse_cancel _ _ _ _ _ _ q1124 q768 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q1126 := Oom.fuse_both _ _ _ _ _ _ q1125 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                 have q1127 := Oom.fuse_left _ _ _ _ _ _ q519 q8 (Int.ofNat 10) (Int.ofNat 10) rfl
                                                 have q1128 := Oom.fuse_both _ _ _ _ _ _ q1127 q10 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000) rfl
                                                 have q1129 := Oom.fuse_cancel _ _ _ _ _ _ q1128 q12 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q1130 := Oom.fuse_both _ _ _ _ _ _ q1129 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                 have q1131 := Oom.fuse_left _ _ _ _ _ _ q667 q4 (Int.ofNat 4) (Int.ofNat 4) rfl
                                                 have q1132 := Oom.fuse_both _ _ _ _ _ _ q1131 q6 (Int.negSucc 9999) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999990000000000000009999) rfl
                                                 have q1133 := Oom.fuse_cancel _ _ _ _ _ _ q1132 q8 (Int.negSucc 1000000000000000000999999999999999989) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q1134 := Oom.fuse_both _ _ _ _ _ _ q1133 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                 have q1135 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990000000000000009999999999999999999996)
                                                   (Int.ofNat 1000000000000000000999999999999999990000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                 have q1136 := Oom.fuse_cancel _ _ _ _ _ _ q1135 q4 (Int.negSucc 1000000000000000000999999999999999990000000000000009999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q1137 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999990000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                 have q1138 := Oom.fuse_both _ _ _ _ _ _ q1136 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                   (Int.negSucc 0) q1137
                                                 have q1139 := Oom.fuse_pos _ _ _ _ _ _ q1138 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q375
                                                 have q1140 := Oom.fuse_both _ _ _ _ _ _ q672 q4 (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999990000000000000009999999999999999999995) rfl
                                                 have q1141 := Oom.fuse_cancel _ _ _ _ _ _ q1140 q6 (Int.negSucc 1000000000000000000999999999999999990000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q1142 := Oom.fuse_both _ _ _ _ _ _ q1141 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                 have q1143 := Oom.fuse_pos _ _ _ _ _ _ q1142 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1139 q395
                                                 have q1144 := Oom.fuse_pos _ _ _ _ _ _ q1134 rfl rfl rfl false _ q1143 q450
                                                 have q1145 := Oom.fuse_both _ _ _ _ _ _ q558 q8 (Int.ofNat 10) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999989) rfl
                                                 have q1146 := Oom.fuse_cancel _ _ _ _ _ _ q1145 q10 (Int.negSucc 1000000000000000000) (Int.ofNat 1) rfl
                                                 have q1147 := Oom.fuse_both _ _ _ _ _ _ q1146 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                 have q1148 := Oom.fuse_pos _ _ _ _ _ _ q1147 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1144 q466
                                                 have q1149 := Oom.fuse_pos _ _ _ _ _ _ q1130 rfl rfl rfl false _ q1148 q482
                                                 have q1150 := Oom.fuse_pos _ _ _ _ _ _ q1126 rfl rfl rfl false _ q1149 q1111
                                                 let q1151 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q748 (Oom.dot (Int.negSucc 0) q12 (Oom.dot (Int.negSucc 0) q10 (Oom.dot (Int.ofNat 10) q8 (Oom.dot (Int.negSucc 10003) q6
                                                   (Oom.dot (Int.ofNat 4) q4 Oom.dotZ))))))
                                                 have q1152 := Oom.FM.Forward.constImp (Oom.Miss false q1151) _ q1150
                                                 have q1153 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 1)
                                                 have q1154 := Oom.fuse_right _ _ _ _ _ _ q1153 q4 (Int.negSucc 999999999999999999) (Int.negSucc 3999999999999999999) rfl
                                                 have q1155 := Oom.fuse_cancel _ _ _ _ _ _ q1154 q6 (Int.negSucc 3) (Int.ofNat 1) rfl
                                                 have q1156 := Oom.fuse_both _ _ _ _ _ _ q1155 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                 have q1157 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4000000000000000000)
                                                   (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                 have q1158 := Oom.fuse_cancel _ _ _ _ _ _ q1157 q4 (Int.negSucc 3999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q1159 := @Eq.refl ℤ (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                 have q1160 := Oom.fuse_both _ _ _ _ _ _ q1158 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                   (Int.negSucc 0) q1159
                                                 have q1161 := Oom.fuse_pos _ _ _ _ _ _ q1160 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q375
                                                 have q1162 := Oom.fuse_pos _ _ _ _ _ _ q1156 rfl rfl rfl false _ q1161 q395
                                                 have q1163 := Oom.fuse_right _ _ _ _ _ _ q20 q6 (Int.negSucc 3) (Int.negSucc 3) rfl
                                                 have q1164 := Oom.fuse_cancel _ _ _ _ _ _ q1163 q767 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q1165 := Oom.fuse_both _ _ _ _ _ _ q1164 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                 have q1166 := Oom.fuse_pos _ _ _ _ _ _ q1165 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1162 (Oom.FM.Forward.toHolds _ _ q1119)
                                                 have q1167 := Oom.FM.Forward.constImp (Oom.Miss false q1151) _ q1166
                                                 have q1168 := Oom.FM.Forward.lift3 _ _ _ _ q773 q1121 q1152 q1167
                                                 have q1169 := Oom.fuse_pos _ _ _ _ _ _ q765 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1168)
                                                 have q1170 := Oom.fuse_neg _ _ _ _ _ _ q758 rfl rfl rfl true true q1169
                                                 have q1174 := fun (q1 : Nat.lt q2 (Nat.card f.B)) => have q750 := (fun (q747 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q17 (Oom.dot
                                                   (Int.negSucc 0) q748 Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q748 q17 _ _ rfl) q747) :);
                                                   have q1171 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q750 q1170) :); have q1172 := (Oom.fuse_pos _ _ _ _ _ _ q736 rfl rfl rfl false _ q746 q1171 :);
                                                   (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q17 (Oom.dot (Int.ofNat 1) q15 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
                                                      (@Format.bases c f)) q729 q1172 :)
                                                 exact Nat.le_of_not_gt q1174))
  obtain ⟨k⟩ : Nonempty (A ↪ f.Code) := Function.Embedding.nonempty_of_card_le (by (set_option backward.isDefEq.respectTransparency false in
                                                                                    have q2 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                                                    have q3 := Oom.fuse_cancel _ _ _ _ _ _ q2 (Oom.L (Nat.card A)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                    have q4 := Oom.fuse_cancel _ _ _ _ _ _ q3 (Oom.L (Fintype.card A)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                    have q5 := Oom.fuse_both _ _ _ _ _ _ q4 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                    let q7 := Oom.L (Fintype.card (Fin (Format.codeBits f) → Bool))
                                                                                    have q10 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                                                    have q11 := Oom.fuse_right _ _ _ _ _ _ q10 (Oom.L (Nat.card A)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                    have q12 := Oom.fuse_left _ _ _ _ _ _ q11 q7 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                    have q13 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.L (Fintype.card A)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                    have q14 := Oom.fuse_both _ _ _ _ _ _ q13 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                    let q16 := Oom.L (Nat.card (Fin (Format.codeBits f) → Bool))
                                                                                    have q17 := @Oom.fcard (Fin (Format.codeBits f) → Bool) Pi.instFintype
                                                                                    have q19 := fun (q15 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q7 (Oom.dot (Int.negSucc 0) q16 Oom.dotZ)))) =>
                                                                                      Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ q17)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q16 q7 _ _ rfl) q15)
                                                                                    let q21 := Oom.L (2 ^ Format.codeBits f)
                                                                                    have q22 := Oom.eq_le _ _ (Oom.eq_bwd _ _ (@card_bits (Format.codeBits f)))
                                                                                    have q24 := fun (q20 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q16 (Oom.dot (Int.negSucc 0) q21 Oom.dotZ)))) =>
                                                                                      Oom.Laws.L_leRow _ _ q22 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q21 q16 _ _ rfl) q20)
                                                                                    have q25 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ Format.codeBits f))
                                                                                    let q27 := Oom.V (Format.codeBits f)
                                                                                    let q28 := Oom.V (Nat.clog 2 (Nat.card A))
                                                                                    have q30 := fun (q26 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q27 (Oom.dot (Int.negSucc 0) q28 Oom.dotZ)))) =>
                                                                                      Oom.Laws.V_le _ _ small (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q28 q27 _ _ rfl) q26)
                                                                                    have q31 := Oom.fuse_left _ _ _ _ _ _ q11 q28 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                    have q32 := Oom.fuse_cancel _ _ _ _ _ _ q31 q27 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                    have q33 := Oom.fuse_both _ _ _ _ _ _ q32 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                    have q34 := Oom.fuse_cancel _ _ _ _ _ _ q3 q28 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                    have q35 := Oom.fuse_both _ _ _ _ _ _ q34 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                    have q36 := Oom.Laws.V_clog_lo _ _ (@Eq.refl ℕ (Nat.clog 2 (Nat.card A)))
                                                                                    have q37 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q28 (Oom.dot (Int.negSucc 0) (Oom.L
                                                                                      (Nat.card A)) Oom.dotZ))) q36
                                                                                    have q38 := Oom.fuse_pos _ _ _ _ _ _ q35 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q37
                                                                                    have q39 := Oom.fuse_neg _ _ _ _ _ _ q33 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q38
                                                                                    have q40 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q30 q39)
                                                                                    have q41 := Oom.fuse_cancel _ _ _ _ _ _ q3 q27 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                    have q42 := Oom.fuse_both _ _ _ _ _ _ q41 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                    have q43 := Oom.fuse_pos _ _ _ _ _ _ q42 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q40
                                                                                    have q44 := Oom.fuse_left _ _ _ _ _ _ q11 q27 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                    have q45 := Oom.fuse_cancel _ _ _ _ _ _ q44 q21 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                    have q46 := Oom.fuse_both _ _ _ _ _ _ q45 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                    have q47 := Oom.fuse_neg _ _ _ _ _ _ q46 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q43
                                                                                    have q48 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q21 (Oom.dot
                                                                                      (Int.negSucc 0) q27 Oom.dotZ)))) _ q25 q47
                                                                                    have q49 := Oom.fuse_cancel _ _ _ _ _ _ q3 q21 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                    have q50 := Oom.fuse_both _ _ _ _ _ _ q49 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                    have q51 := Oom.fuse_pos _ _ _ _ _ _ q50 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero
                                                                                      (Oom.FM.Forward.toHolds _ _ q48)
                                                                                    have q52 := Oom.fuse_left _ _ _ _ _ _ q11 q21 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                    have q53 := Oom.fuse_cancel _ _ _ _ _ _ q52 q16 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                    have q54 := Oom.fuse_both _ _ _ _ _ _ q53 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                    have q55 := Oom.fuse_neg _ _ _ _ _ _ q54 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q51
                                                                                    have q56 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q24 q55)
                                                                                    have q57 := Oom.fuse_cancel _ _ _ _ _ _ q3 q16 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                    have q58 := Oom.fuse_both _ _ _ _ _ _ q57 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                    have q59 := Oom.fuse_pos _ _ _ _ _ _ q58 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q56
                                                                                    have q60 := Oom.fuse_left _ _ _ _ _ _ q11 q16 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                    have q61 := Oom.fuse_cancel _ _ _ _ _ _ q60 q7 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                    have q62 := Oom.fuse_both _ _ _ _ _ _ q61 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                    have q63 := Oom.fuse_neg _ _ _ _ _ _ q62 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q59
                                                                                    have q64 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q19 q63)
                                                                                    have q65 := Oom.fuse_cancel _ _ _ _ _ _ q3 q7 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                    have q66 := Oom.fuse_both _ _ _ _ _ _ q65 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                    have q67 := Oom.fuse_pos _ _ _ _ _ _ q66 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q64
                                                                                    have q68 := Oom.fuse_neg _ _ _ _ _ _ q14 rfl rfl rfl true true q67
                                                                                    have q72 := fun (q1 : Nat.lt (Fintype.card (Fin (Format.codeBits f) → Bool)) (Fintype.card A)) => have q9 := (fun (q6 : Oom.Miss true (Oom.dot
                                                                                      (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (Fintype.card A)) (Oom.dot (Int.negSucc 0) q7 Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q1)
                                                                                      (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q7 _ _ _ rfl) q6) :); have q69 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q9 q68) :);
                                                                                      have q70 := (Oom.fuse_pos _ _ _ _ _ _ q5 rfl rfl rfl false _ Oom.miss_zero q69 :); (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@Oom.fcard A this)) q70 :)
                                                                                    exact Nat.le_of_not_gt q72))
  obtain ⟨w⟩ := file_encode (A := f.Code) (c := c) (by (set_option backward.isDefEq.respectTransparency false in
                                                        let q2 := Format.codeBits f
                                                        have q3 := @Nat.card_fun _ Bool (@Finite.of_fintype (Fin q2) (Fin.fintype q2))
                                                        have q4 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (Oom.eq_le _ _ q3))
                                                        have q5 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                        let q6 := Oom.V c.dp
                                                        have q7 := Oom.fuse_right _ _ _ _ _ _ q5 q6 (Int.ofNat 21) (Int.negSucc 20) rfl
                                                        let q8 := Oom.L (Nat.clog 2 (Nat.card Bool ^ Nat.card (Fin q2)))
                                                        have q9 := Oom.fuse_left _ _ _ _ _ _ q7 q8 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        let q10 := Oom.L (Nat.clog 2 (Nat.card (Fin q2 → Bool)))
                                                        have q11 := Oom.fuse_cancel _ _ _ _ _ _ q9 q10 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q12 := Oom.fuse_both _ _ _ _ _ _ q11 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have q13 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                        have q14 := Oom.fuse_cancel _ _ _ _ _ _ q13 q6 (Int.negSucc 20) (Int.ofNat 21) rfl
                                                        have q15 := Oom.fuse_cancel _ _ _ _ _ _ q14 q8 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                        have q16 := Oom.fuse_both _ _ _ _ _ _ q15 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        let q18 := Oom.L (Nat.clog 2 (Nat.card Bool) * Nat.card (Fin q2))
                                                        let q19 := Oom.L (Nat.card (Fin q2))
                                                        have q22 := fun (q17 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q18 (Oom.dot (Int.ofNat 1) q19 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2
                                                          (Nat.card Bool))) Oom.dotZ))))) (q20 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q18 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl)
                                                          (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q18 _ _ _ (@Oom.Order.step _ _ _ q19 _ _ rfl) rfl) q17) q20
                                                        have q23 := Oom.fuse_left _ _ _ _ _ _ q7 (Oom.L (Nat.clog 2 (Nat.card Bool))) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have q24 := Oom.fuse_left _ _ _ _ _ _ q23 q19 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have q25 := Oom.fuse_cancel _ _ _ _ _ _ q24 q18 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q26 := Oom.fuse_both _ _ _ _ _ _ q25 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q27 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (Oom.eq_le _ _ Oom.card_bool))
                                                        have q28 := Oom.C.num _ _ (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                        have q29 := Oom.fuse_left _ _ _ _ _ _ q5 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have q30 := Oom.fuse_cancel _ _ _ _ _ _ q29 (Oom.L (Nat.clog 2 2)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have q31 := Oom.fuse_both _ _ _ _ _ _ q30 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have q32 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                        have q33 := Oom.fuse_both _ _ _ _ _ _ q32 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have q34 := Oom.fuse_pos _ _ _ _ _ _ q33 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 1 rfl 0 (@Eq.refl Bool true)))
                                                        have q35 := Oom.fuse_neg _ _ _ _ _ _ q31 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q34
                                                        have q36 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 2)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _
                                                          (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q28)) q35
                                                        have q37 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.L (Nat.clog 2 2)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                        have q38 := Oom.fuse_both _ _ _ _ _ _ q37 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have q39 := Oom.fuse_pos _ _ _ _ _ _ q38 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q36)
                                                        have q40 := Oom.fuse_left _ _ _ _ _ _ q5 (Oom.L (Nat.clog 2 2)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have q41 := Oom.fuse_cancel _ _ _ _ _ _ q40 (Oom.L (Nat.clog 2 (Nat.card Bool))) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have q42 := Oom.fuse_both _ _ _ _ _ _ q41 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q43 := Oom.fuse_neg _ _ _ _ _ _ q42 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q39
                                                        have q44 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 (Nat.card Bool))) (Oom.dot (Int.ofNat 1) (Oom.L
                                                          (Nat.clog 2 2)) Oom.dotZ)))) _ q27 q43
                                                        have q45 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.L (Nat.clog 2 (Nat.card Bool))) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                        have q46 := Oom.fuse_both _ _ _ _ _ _ q45 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have q47 := Oom.fuse_pos _ _ _ _ _ _ q46 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q44)
                                                        have q48 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin q2))
                                                        let q50 := Oom.L (f.progress * c.p ^ 20)
                                                        let q51 := Oom.L (c.p ^ 20)
                                                        let q52 := Oom.L f.progress
                                                        have q55 := fun (q49 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q50 (Oom.dot (Int.ofNat 1) q51 (Oom.dot (Int.ofNat 1) q52 Oom.dotZ)))))
                                                          (q53 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q50 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _
                                                          (@Oom.Order.ins _ q50 _ _ _ (@Oom.Order.step _ _ q52 q51 _ _ rfl) rfl) q49) q53
                                                        have q56 := Oom.fuse_left _ _ _ _ _ _ q7 q52 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have q57 := Oom.fuse_left _ _ _ _ _ _ q56 q51 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have q58 := Oom.fuse_cancel _ _ _ _ _ _ q57 q50 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q59 := Oom.fuse_both _ _ _ _ _ _ q58 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q60 := Oom.fuse_both _ _ _ _ _ _ q13 q6 (Int.negSucc 20) (Int.ofNat 20) (Int.negSucc 0) rfl
                                                        have q61 := Oom.fuse_left _ _ _ _ _ _ q60 q52 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have q62 := Oom.fuse_cancel _ _ _ _ _ _ q61 q51 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                        have q63 := Oom.fuse_both _ _ _ _ _ _ q62 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q64 := Oom.fuse_right _ _ _ _ _ _ q5 q6 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                        let q65 := Oom.L c.p
                                                        have q66 := Oom.fuse_left _ _ _ _ _ _ q64 q65 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have q67 := Oom.fuse_cancel _ _ _ _ _ _ q66 q52 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have q68 := Oom.fuse_both _ _ _ _ _ _ q67 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q69 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.p_eq c))
                                                        have q70 := Oom.fuse_cancel _ _ _ _ _ _ q13 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        let q71 := Oom.L (2 ^ c.dp)
                                                        have q72 := Oom.fuse_cancel _ _ _ _ _ _ q70 q71 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                        have q73 := Oom.fuse_both _ _ _ _ _ _ q72 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have q74 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q71 (Oom.dot (Int.ofNat 1) q6 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ
                                                          (2 ^ c.dp)))
                                                        have q75 := Oom.fuse_pos _ _ _ _ _ _ q73 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q74
                                                        have q76 := Oom.fuse_left _ _ _ _ _ _ q64 q71 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have q77 := Oom.fuse_cancel _ _ _ _ _ _ q76 q65 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have q78 := Oom.fuse_both _ _ _ _ _ _ q77 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q79 := Oom.fuse_neg _ _ _ _ _ _ q78 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q75
                                                        have q80 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q65 (Oom.dot (Int.ofNat 1) q71 Oom.dotZ)))) _ q69 q79
                                                        have q81 := Oom.fuse_cancel _ _ _ _ _ _ q70 q65 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                        have q82 := Oom.fuse_both _ _ _ _ _ _ q81 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have q83 := Oom.fuse_pos _ _ _ _ _ _ q82 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q80)
                                                        have q84 := Oom.fuse_neg _ _ _ _ _ _ q68 rfl rfl rfl false false q83
                                                        have q85 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q52 (Oom.dot (Int.ofNat 1) q65 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
                                                          (@Format.early c f)) q84
                                                        have q86 := Oom.fuse_cancel _ _ _ _ _ _ q70 q52 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                        have q87 := Oom.fuse_both _ _ _ _ _ _ q86 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have q88 := Oom.fuse_pos _ _ _ _ _ _ q87 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q85)
                                                        have q89 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.p ^ 20)) _ (@Eq.refl ℕ 20) (@Eq.refl Bool true)
                                                        have q90 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 20)
                                                        have q91 := Oom.fuse_right _ _ _ _ _ _ q90 q6 (Int.ofNat 20) (Int.negSucc 0) rfl
                                                        have q92 := Oom.fuse_left _ _ _ _ _ _ q91 q65 (Int.ofNat 20) (Int.ofNat 1) rfl
                                                        have q93 := Oom.fuse_cancel _ _ _ _ _ _ q92 q51 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have q94 := Oom.fuse_both _ _ _ _ _ _ q93 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have q95 := Oom.fuse_neg _ _ _ _ _ _ q94 rfl rfl rfl false false q83
                                                        let q97 := Oom.V (shield 1000000000000000000 * c.S)
                                                        have q99 := fun (q96 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q6 (Oom.dot (Int.negSucc 0) q97 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dp_lower c)
                                                          (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q97 q6 _ _ rfl) q96)
                                                        have q100 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                                                        have q101 := Oom.fuse_left _ _ _ _ _ _ q100 (Oom.V c.S) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                        have q102 := Oom.fuse_cancel _ _ _ _ _ _ q101 q97 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have q103 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                        have q104 := Oom.fuse_both _ _ _ _ _ _ q102 Oom.dotU (Int.ofNat 0)
                                                          (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                          (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q103
                                                        let q106 := Oom.V (shield 1000000000000000000 * c.dS)
                                                        have q108 := fun (q105 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.S) (Oom.dot (Int.negSucc 0) q106 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                          (Scale.S_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q106 _ _ _ rfl) q105)
                                                        let q110 := Oom.V (shield 1000000000000000000 * c.R)
                                                        have q112 := fun (q109 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) q110 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                          (Scale.dS_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q110 _ _ _ rfl) q109)
                                                        let q114 := Oom.V (shield 1000000000000000000 * c.R0)
                                                        have q116 := fun (q113 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) q114 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                          (Scale.R_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q114 _ _ _ rfl) q113)
                                                        have q117 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have q118 := Oom.fuse_both _ _ _ _ _ _ q117 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                        let q120 := Oom.V (shield 1000000000000000000 * c.M)
                                                        have q122 := fun (q119 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) q120 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                          (Scale.R0_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q120 _ _ _ rfl) q119)
                                                        have q123 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.V c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have q124 := Oom.fuse_both _ _ _ _ _ _ q123 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                                        have q127 := fun (q125 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.M) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) =>
                                                          Oom.Laws.V_le _ _ (Scale.M_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q125)
                                                        have q128 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                                                        have q129 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q128)
                                                        have q130 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have q131 := Oom.fuse_both _ _ _ _ _ _ q130 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                                        have q132 := Oom.fuse_pos _ _ _ _ _ _ q131 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q129
                                                        have q133 := Oom.fuse_left _ _ _ _ _ _ q5 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have q134 := Oom.fuse_cancel _ _ _ _ _ _ q133 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have q135 := Oom.fuse_both _ _ _ _ _ _ q134 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
                                                        have q136 := Oom.fuse_neg _ _ _ _ _ _ q135 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q132
                                                        have q137 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q127 q136)
                                                        have q138 := Oom.fuse_pos _ _ _ _ _ _ q124 rfl rfl rfl true _ Oom.miss_zero q137
                                                        have q139 := Oom.fuse_left _ _ _ _ _ _ q100 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                        have q140 := Oom.fuse_cancel _ _ _ _ _ _ q139 q120 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have q141 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000)
                                                        have q142 := Oom.fuse_both _ _ _ _ _ _ q140 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) q141
                                                        have q143 := Oom.fuse_neg _ _ _ _ _ _ q142 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q138
                                                        have q144 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q120 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.M) Oom.dotZ)))) _
                                                          (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q143
                                                        have q145 := Oom.fuse_cancel _ _ _ _ _ _ q13 q120 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have q146 := Oom.fuse_both _ _ _ _ _ _ q145 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                        have q147 := Oom.fuse_pos _ _ _ _ _ _ q146 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q144)
                                                        have q148 := Oom.fuse_left _ _ _ _ _ _ q5 q120 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have q149 := Oom.fuse_cancel _ _ _ _ _ _ q148 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have q150 := Oom.fuse_both _ _ _ _ _ _ q149 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q141
                                                        have q151 := Oom.fuse_neg _ _ _ _ _ _ q150 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q147
                                                        have q152 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q122 q151)
                                                        have q153 := Oom.fuse_pos _ _ _ _ _ _ q118 rfl rfl rfl true _ Oom.miss_zero q152
                                                        have q154 := Oom.fuse_left _ _ _ _ _ _ q100 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                        have q155 := Oom.fuse_cancel _ _ _ _ _ _ q154 q114 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have q156 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                        have q157 := Oom.fuse_both _ _ _ _ _ _ q155 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                          (Int.ofNat 1000000000000000000000000000000000000) q156
                                                        have q158 := Oom.fuse_neg _ _ _ _ _ _ q157 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q153
                                                        have q159 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q114 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R0) Oom.dotZ)))) _
                                                          (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q158
                                                        have q160 := Oom.fuse_cancel _ _ _ _ _ _ q13 q114 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have q161 := Oom.fuse_both _ _ _ _ _ _ q160 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                          (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                        have q162 := Oom.fuse_pos _ _ _ _ _ _ q161 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q159)
                                                        have q163 := Oom.fuse_left _ _ _ _ _ _ q5 q114 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have q164 := Oom.fuse_cancel _ _ _ _ _ _ q163 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have q165 := Oom.fuse_both _ _ _ _ _ _ q164 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                          (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q156
                                                        have q166 := Oom.fuse_neg _ _ _ _ _ _ q165 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q162
                                                        have q167 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q116 q166)
                                                        have q168 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have q169 := Oom.fuse_both _ _ _ _ _ _ q168 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                          (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                        have q170 := Oom.fuse_pos _ _ _ _ _ _ q169 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q167
                                                        have q171 := Oom.fuse_left _ _ _ _ _ _ q100 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                        have q172 := Oom.fuse_cancel _ _ _ _ _ _ q171 q110 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have q173 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                                        have q174 := Oom.fuse_both _ _ _ _ _ _ q172 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                          (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q173
                                                        have q175 := Oom.fuse_neg _ _ _ _ _ _ q174 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q170
                                                        have q176 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q110 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R) Oom.dotZ)))) _
                                                          (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q175
                                                        have q177 := Oom.fuse_cancel _ _ _ _ _ _ q13 q110 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have q178 := Oom.fuse_both _ _ _ _ _ _ q177 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                                          (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                        have q179 := Oom.fuse_pos _ _ _ _ _ _ q178 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q176)
                                                        have q180 := Oom.fuse_left _ _ _ _ _ _ q5 q110 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have q181 := Oom.fuse_cancel _ _ _ _ _ _ q180 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have q182 := Oom.fuse_both _ _ _ _ _ _ q181 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                          (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q173
                                                        have q183 := Oom.fuse_neg _ _ _ _ _ _ q182 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q179
                                                        have q184 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q112 q183)
                                                        have q185 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have q186 := Oom.fuse_both _ _ _ _ _ _ q185 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                                          (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                        have q187 := Oom.fuse_pos _ _ _ _ _ _ q186 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q184
                                                        have q188 := Oom.fuse_left _ _ _ _ _ _ q100 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                        have q189 := Oom.fuse_cancel _ _ _ _ _ _ q188 q106 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have q190 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                        have q191 := Oom.fuse_both _ _ _ _ _ _ q189 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                          (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q190
                                                        have q192 := Oom.fuse_neg _ _ _ _ _ _ q191 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q187
                                                        have q193 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q106 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dS) Oom.dotZ)))) _
                                                          (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q192
                                                        have q194 := Oom.fuse_cancel _ _ _ _ _ _ q13 q106 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have q195 := Oom.fuse_both _ _ _ _ _ _ q194 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                          (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                        have q196 := Oom.fuse_pos _ _ _ _ _ _ q195 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q193)
                                                        have q197 := Oom.fuse_left _ _ _ _ _ _ q5 q106 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have q198 := Oom.fuse_cancel _ _ _ _ _ _ q197 (Oom.V c.S) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have q199 := Oom.fuse_both _ _ _ _ _ _ q198 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                          (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q190
                                                        have q200 := Oom.fuse_neg _ _ _ _ _ _ q199 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q196
                                                        have q201 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q108 q200)
                                                        have q202 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.V c.S) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have q203 := Oom.fuse_both _ _ _ _ _ _ q202 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                          (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                        have q204 := Oom.fuse_pos _ _ _ _ _ _ q203 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q201
                                                        have q205 := Oom.fuse_neg _ _ _ _ _ _ q104 rfl rfl rfl false false q204
                                                        have q206 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q97 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.S) Oom.dotZ)))) _
                                                          (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q205
                                                        have q207 := Oom.fuse_cancel _ _ _ _ _ _ q13 q97 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have q208 := Oom.fuse_both _ _ _ _ _ _ q207 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                          (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                        have q209 := Oom.fuse_pos _ _ _ _ _ _ q208 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q206)
                                                        have q210 := Oom.fuse_left _ _ _ _ _ _ q5 q97 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have q211 := Oom.fuse_cancel _ _ _ _ _ _ q210 q6 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have q212 := Oom.fuse_both _ _ _ _ _ _ q211 Oom.dotU (Int.ofNat 0)
                                                          (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                          (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q103
                                                        have q213 := Oom.fuse_neg _ _ _ _ _ _ q212 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q209
                                                        have q214 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q99 q213)
                                                        have q215 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 20) (Int.ofNat 20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                        have q216 := Oom.fuse_cancel _ _ _ _ _ _ q215 q6 (Int.negSucc 19) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q217 := @Eq.refl ℤ (Int.negSucc 20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                        have q218 := Oom.fuse_both _ _ _ _ _ _ q216 Oom.dotU (Int.negSucc 0)
                                                          (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q217
                                                        have q219 := Oom.fuse_pos _ _ _ _ _ _ q218 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q214
                                                        have q220 := Oom.fuse_right _ _ _ _ _ _ q5 q6 (Int.ofNat 20) (Int.negSucc 19) rfl
                                                        have q221 := Oom.fuse_cancel _ _ _ _ _ _ q220 q51 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have q222 := Oom.fuse_both _ _ _ _ _ _ q221 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                        have q223 := Oom.fuse_neg _ _ _ _ _ _ q222 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q219
                                                        have q224 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q51 (Oom.dot (Int.ofNat 20) q65 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                          (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q51 Oom.dotZ))) _ q89 q95 q223
                                                        have q225 := Oom.fuse_pos _ _ _ _ _ _ q63 rfl rfl rfl true _ q88 (Oom.FM.Forward.toHolds _ _ q224)
                                                        have q226 := Oom.fuse_neg _ _ _ _ _ _ q59 rfl rfl rfl false false q225
                                                        have q227 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 21) (Int.ofNat 21000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                        have q228 := Oom.fuse_cancel _ _ _ _ _ _ q227 q6 (Int.negSucc 20) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q229 := @Eq.refl ℤ (Int.negSucc 21000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                        have q230 := Oom.fuse_both _ _ _ _ _ _ q228 Oom.dotU (Int.negSucc 0)
                                                          (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q229
                                                        have q231 := Oom.fuse_pos _ _ _ _ _ _ q230 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q214
                                                        have q232 := Oom.fuse_cancel _ _ _ _ _ _ q7 q50 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have q233 := Oom.fuse_both _ _ _ _ _ _ q232 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                        have q234 := Oom.fuse_neg _ _ _ _ _ _ q233 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q231
                                                        have q235 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q55 q226 q234)
                                                        have q236 := Oom.fuse_cancel _ _ _ _ _ _ q14 q50 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                        have q237 := Oom.fuse_both _ _ _ _ _ _ q236 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have q238 := Oom.fuse_pos _ _ _ _ _ _ q237 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q235
                                                        have q239 := Oom.fuse_left _ _ _ _ _ _ q7 q50 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        let q240 := Oom.L q2
                                                        have q241 := Oom.fuse_cancel _ _ _ _ _ _ q239 q240 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have q242 := Oom.fuse_both _ _ _ _ _ _ q241 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q243 := Oom.fuse_neg _ _ _ _ _ _ q242 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q238
                                                        have q244 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q240 (Oom.dot (Int.ofNat 1) q50 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q2 _
                                                          (@Oom.eq_le q2 _ rfl)) q243
                                                        have q245 := Oom.fuse_cancel _ _ _ _ _ _ q14 q240 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                        have q246 := Oom.fuse_both _ _ _ _ _ _ q245 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have q247 := Oom.fuse_pos _ _ _ _ _ _ q246 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q244)
                                                        have q248 := Oom.fuse_left _ _ _ _ _ _ q7 q240 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have q249 := Oom.fuse_cancel _ _ _ _ _ _ q248 q19 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have q250 := Oom.fuse_both _ _ _ _ _ _ q249 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q251 := Oom.fuse_neg _ _ _ _ _ _ q250 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q247
                                                        have q252 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q19 (Oom.dot (Int.ofNat 1) q240 Oom.dotZ)))) _ q48 q251
                                                        have q253 := Oom.fuse_left _ _ _ _ _ _ q14 (Oom.L (Nat.clog 2 (Nat.card Bool))) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have q254 := Oom.fuse_cancel _ _ _ _ _ _ q253 q19 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                        have q255 := Oom.fuse_both _ _ _ _ _ _ q254 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q256 := Oom.fuse_pos _ _ _ _ _ _ q255 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q47 (Oom.FM.Forward.toHolds _ _ q252)
                                                        have q257 := Oom.fuse_neg _ _ _ _ _ _ q26 rfl rfl rfl false false q256
                                                        have q258 := Oom.FM.Forward.lift2 _ _ _ q22 q257 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q7 q18 _ _ (@Eq.refl ℤ
                                                          (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q231)
                                                        have q259 := Oom.fuse_cancel _ _ _ _ _ _ q14 q18 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                        have q260 := Oom.fuse_both _ _ _ _ _ _ q259 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have q261 := Oom.fuse_pos _ _ _ _ _ _ q260 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q258)
                                                        have q262 := Oom.fuse_left _ _ _ _ _ _ q7 q18 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have q263 := Oom.fuse_cancel _ _ _ _ _ _ q262 q8 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have q264 := Oom.fuse_both _ _ _ _ _ _ q263 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q265 := Oom.fuse_neg _ _ _ _ _ _ q264 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q261
                                                        have q266 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q8 (Oom.dot (Int.ofNat 1) q18 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _
                                                          (@Oom.C.pow _ _)) q265
                                                        have q267 := Oom.fuse_pos _ _ _ _ _ _ q16 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q266)
                                                        have q268 := Oom.fuse_neg _ _ _ _ _ _ q12 rfl rfl rfl false false q267
                                                        have q269 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 107)
                                                        have q270 := Oom.fuse_both _ _ _ _ _ _ q269 q6 (Int.ofNat 21) (Int.negSucc 127) (Int.negSucc 0) rfl
                                                        have q271 := Oom.fuse_cancel _ _ _ _ _ _ q270 q10 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have q272 := Oom.fuse_both _ _ _ _ _ _ q271 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have q273 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                        have q274 := Oom.fuse_cancel _ _ _ _ _ _ q273 q6 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q275 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                        have q276 := Oom.fuse_both _ _ _ _ _ _ q274 Oom.dotU (Int.ofNat 0)
                                                          (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q275
                                                        have q277 := Oom.fuse_pos _ _ _ _ _ _ q276 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q214
                                                        have q281 := Oom.fuse_right _ _ _ _ _ _ q5 q6 (Int.negSucc 127) (Int.ofNat 128) rfl
                                                        have q282 := Oom.fuse_left _ _ _ _ _ _ q281 (Oom.L (word c)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have q283 := Oom.fuse_cancel _ _ _ _ _ _ q282 q10 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have q284 := Oom.fuse_both _ _ _ _ _ _ q283 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        let q286 := Oom.L (c.p ^ shield 128)
                                                        have q287 := Oom.eq_le _ (word c) (@Eq.refl ℕ (c.p ^ shield 128))
                                                        have q289 := fun (q285 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (word c)) (Oom.dot (Int.negSucc 0) q286 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ q287
                                                          (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q286 _ _ _ rfl) q285)
                                                        have q290 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.p ^ shield 128)) _ (shield_eq 128) (@Eq.refl Bool true)
                                                        have q291 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 128)
                                                        have q292 := Oom.fuse_right _ _ _ _ _ _ q291 q6 (Int.negSucc 127) (Int.ofNat 1) rfl
                                                        have q293 := Oom.fuse_left _ _ _ _ _ _ q292 q65 (Int.negSucc 127) (Int.negSucc 0) rfl
                                                        have q294 := Oom.fuse_cancel _ _ _ _ _ _ q293 q286 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have q295 := Oom.fuse_both _ _ _ _ _ _ q294 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have q298 := fun (q296 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q65 (Oom.dot (Int.negSucc 0) q71 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                                                          (Oom.eq_bwd _ _ (Scale.p_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q71 q65 _ _ rfl) q296)
                                                        have q299 := Oom.fuse_right _ _ _ _ _ _ q5 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have q300 := Oom.fuse_left _ _ _ _ _ _ q299 q71 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have q301 := Oom.fuse_cancel _ _ _ _ _ _ q300 q65 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have q302 := Oom.fuse_both _ _ _ _ _ _ q301 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q303 := Oom.fuse_cancel _ _ _ _ _ _ q13 q6 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                        have q304 := Oom.fuse_cancel _ _ _ _ _ _ q303 q71 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have q305 := Oom.fuse_both _ _ _ _ _ _ q304 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have q306 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q71 (Oom.dot (Int.negSucc 0) q6 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ
                                                          (2 ^ c.dp)))
                                                        have q307 := Oom.fuse_pos _ _ _ _ _ _ q305 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q306
                                                        have q308 := Oom.fuse_neg _ _ _ _ _ _ q302 rfl rfl rfl false false q307
                                                        have q309 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q298 q308)
                                                        have q310 := Oom.fuse_cancel _ _ _ _ _ _ q303 q65 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have q311 := Oom.fuse_both _ _ _ _ _ _ q310 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have q312 := Oom.fuse_pos _ _ _ _ _ _ q311 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q309
                                                        have q313 := Oom.fuse_neg _ _ _ _ _ _ q295 rfl rfl rfl false false q312
                                                        have q314 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q286 (Oom.dot (Int.negSucc 127) q65 Oom.dotZ)))) _ q290 q313
                                                        have q315 := Oom.fuse_cancel _ _ _ _ _ _ q13 q6 (Int.ofNat 128) (Int.negSucc 127) rfl
                                                        have q316 := Oom.fuse_cancel _ _ _ _ _ _ q315 q286 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have q317 := Oom.fuse_both _ _ _ _ _ _ q316 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have q318 := Oom.fuse_pos _ _ _ _ _ _ q317 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q314)
                                                        have q319 := Oom.fuse_left _ _ _ _ _ _ q281 q286 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have q320 := Oom.fuse_cancel _ _ _ _ _ _ q319 (Oom.L (word c)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have q321 := Oom.fuse_both _ _ _ _ _ _ q320 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q322 := Oom.fuse_neg _ _ _ _ _ _ q321 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q318
                                                        have q323 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q289 q322)
                                                        have q324 := Oom.fuse_cancel _ _ _ _ _ _ q315 (Oom.L (word c)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have q325 := Oom.fuse_both _ _ _ _ _ _ q324 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have q326 := Oom.fuse_pos _ _ _ _ _ _ q325 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q323
                                                        have q327 := Oom.fuse_neg _ _ _ _ _ _ q284 rfl rfl rfl true true q326
                                                        have q331 := fun (q1 : Nat.lt (word c) (Nat.clog 2 (Nat.card (Fin q2 → Bool)))) => have q280 := (fun (q278 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q10
                                                          (Oom.dot (Int.negSucc 0) (Oom.L (word c)) Oom.dotZ)))) => And.left (@Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q10 _ _ rfl) q278) :);
                                                          have q328 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q280 q327) :); have q329 := (Oom.fuse_pos _ _ _ _ _ _ q272 rfl rfl rfl false _ q277 q328 :);
                                                          (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q10 (Oom.dot (Int.ofNat 1) q8 Oom.dotZ)))) _ q4 q268 q329 :)
                                                        exact Nat.le_of_not_gt q331))
  let d := Function.extend k read (fun _ => ⟨fun _ => 0, fun _ _ => 0⟩)
  refine ⟨⟨p, spacing f, Function.invFun w, d⟩, k.trans w, hp, fun a => ?_⟩
  change d (Function.invFun w (w (k a))) = _
  rw [Function.leftInverse_invFun w.injective]
  exact k.injective.extend_apply ..

lemma prod_yes {I : Type} [Fintype I] (P : I → Prop) :
    ∏ i, yes (P i) = yes (∀ i, P i) := by
  by_cases h : ∀ i, P i
  · simp [yes, h]
  rw [show yes (∀ i, P i) = 0 from if_neg h]
  obtain ⟨i, hi⟩ := not_forall.mp h
  exact prod_eq_zero (mem_univ i) (if_neg hi)

lemma cast_bitSign (P : Prop) : (bitSign P : ℚ) = yes P := by
  by_cases h : P <;> simp [bitSign, yes, h]

end OAI.NumberTheory.HeckeWeil.Flats.Press
