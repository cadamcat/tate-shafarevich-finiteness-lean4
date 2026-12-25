-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Package

set_option autoImplicit false
@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

open Finset

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

open scoped Circuit Classical

variable {c : Scale}

namespace Format

variable (f : Format c)

/-- Incident arc side. -/
abbrev Side := Port f.D

/-- Line slot. -/
abbrev Jack := Vec f.n × f.J

/-- Input names for evaluation job. -/
abbrev Name := Unit ⊕ f.Side ⊕ f.Jack ⊕ (f.Side × Index.Part c)

end Format

namespace Index

variable (f : Format c)

/-- Data for key: shifts to source lane, exterior presences/shifts, chunk counts. -/
structure Panel where
  turn : f.Side → f.X
  ext : f.Jack → Option (Stripe c)
  want : f.Side → Part c

instance _root_.OAI.NumberTheory.HeckeWeil.Flats.Press.Index.Panel.bus : Bus (Panel f) := Bus.equiv
  (Equiv.mk (fun p : Panel f => (p.turn, (p.ext, p.want))) (fun t : (f.Side → f.X) × (f.Jack → Option (Stripe c)) × (f.Side → Index.Part c) => (⟨t.1, t.2.1, t.2.2⟩ : Panel f)) (fun _ => rfl) (fun _ => rfl))

lemma _root_.OAI.NumberTheory.HeckeWeil.Flats.Press.Index.Panel.bus_width :
    width (Panel f) = width ((f.Side → f.X) × (f.Jack → Option (Stripe c)) × (f.Side → Index.Part c)) := rfl

lemma _root_.OAI.NumberTheory.HeckeWeil.Flats.Press.Index.Panel.bus_mk :
    Gates (fun t : (f.Side → f.X) × (f.Jack → Option (Stripe c)) × (f.Side → Index.Part c) => (⟨t.1, t.2.1, t.2.2⟩ : Panel f)) 0 := Cost.own ((f.Side → f.X) × (f.Jack → Option (Stripe c)) × (f.Side → Index.Part c))

lemma _root_.OAI.NumberTheory.HeckeWeil.Flats.Press.Index.Panel.bus_proj_turn :
    Gates (fun p : Panel f => p.turn) 0 :=
  let h : Cost (.own (Panel f)) (fun p : Panel f => (p.turn, (p.ext, p.want))) 0 := Cost.own (Panel f)
  (Cost.fst h)

lemma _root_.OAI.NumberTheory.HeckeWeil.Flats.Press.Index.Panel.bus_proj_ext :
    Gates (fun p : Panel f => p.ext) 0 :=
  let h : Cost (.own (Panel f)) (fun p : Panel f => (p.turn, (p.ext, p.want))) 0 := Cost.own (Panel f)
  (Cost.fst (Cost.snd h))

lemma _root_.OAI.NumberTheory.HeckeWeil.Flats.Press.Index.Panel.bus_proj_want :
    Gates (fun p : Panel f => p.want) 0 :=
  let h : Cost (.own (Panel f)) (fun p : Panel f => (p.turn, (p.ext, p.want))) 0 := Cost.own (Panel f)
  (Cost.snd (Cost.snd h))

instance _root_.OAI.NumberTheory.HeckeWeil.Flats.Press.Index.Panel.bus_pin : Finite (Pin (Panel f)) :=
  inferInstanceAs (Finite (Pin ((f.Side → f.X) × (f.Jack → Option (Stripe c)) × (f.Side → Index.Part c))))

instance _root_.OAI.NumberTheory.HeckeWeil.Flats.Press.Index.Panel.bus_finite : Finite (Panel f) := Bus.finite (Panel f)

variable {f : Format c}

/-- Row file input. -/
def main : f.Name := .inl ()

/-- Offset file input. -/
def index (p : f.Side) : f.Name := .inr (.inl p)

/-- Exterior input name. -/
def line (j : f.Jack) : f.Name := .inr (.inr (.inl j))

/-- Cable input name. -/
def plug (p : f.Side) (i : Part c) : f.Name := .inr (.inr (.inr (p, i)))

namespace Panel

variable (w : Panel f)

/-- Name active. -/
def on : f.Name → Prop
  | .inl _ => True
  | .inr (.inl _) => True
  | .inr (.inr (.inl j)) => (w.ext j).isSome
  | .inr (.inr (.inr (p, i))) => i < w.want p

/-- Port assignment to active names. -/
def ports : Ports c f.Name :=
  Ports.make {a | w.on a} ⟨main, mem_filter.mpr ⟨mem_univ _, trivial⟩⟩
    ((card_le_univ _).trans (by (set_option backward.isDefEq.respectTransparency false in
                                 let q2 := limit c
                                 have q3 := @Nat.instNeZeroSucc 1
                                 let q4 := Fintype.card (Unit ⊕ f.D.ty × Bool ⊕ Vec f.n × f.J.ty ⊕ (f.D.ty × Bool) × Fin q2)
                                 have q5 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                 let q6 := Oom.V c.M
                                 have q7 := Oom.fuse_right _ _ _ _ _ _ q5 q6 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 let q8 := Oom.V c.dp
                                 have q9 := Oom.fuse_right _ _ _ _ _ _ q7 q8 (Int.ofNat 64) (Int.negSucc 63) rfl
                                 let q10 := Oom.L (Nat.card (Unit ⊕ f.D.ty × Bool ⊕ Vec f.n × f.J.ty ⊕ (f.D.ty × Bool) × Fin q2))
                                 have q11 := Oom.fuse_left _ _ _ _ _ _ q9 q10 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q12 := Oom.L q4
                                 have q13 := Oom.fuse_cancel _ _ _ _ _ _ q11 q12 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q14 := Oom.fuse_both _ _ _ _ _ _ q13 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) rfl
                                 have q15 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                 have q16 := Oom.fuse_cancel _ _ _ _ _ _ q15 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q17 := Oom.fuse_cancel _ _ _ _ _ _ q16 q8 (Int.negSucc 63) (Int.ofNat 64) rfl
                                 have q18 := Oom.fuse_cancel _ _ _ _ _ _ q17 q10 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q19 := Oom.fuse_both _ _ _ _ _ _ q18 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
                                 have q20 := @Finite.instProd _ _ (@Finite.of_fintype f.D.ty f.D.fin) Bool.instFinite
                                 have q22 := fun (q21 : Fin f.n) => @Finite.of_fintype (ZMod 2) (ZMod.fintype 2)
                                 have q23 := @Pi.finite _ _ (@Finite.of_fintype (Fin f.n) (Fin.fintype f.n)) q22
                                 have q24 := @Finite.instProd _ _ q23 (@Finite.of_fintype f.J.ty f.J.fin)
                                 have q25 := @Finite.instProd _ _ q20 (@Finite.of_fintype (Fin q2) (Fin.fintype q2))
                                 have q26 := @Finite.instSum _ _ q20 (@Finite.instSum _ _ q24 q25)
                                 have q27 := @Nat.card_sum _ _ (@Finite.of_fintype Unit PUnit.fintype) q26
                                 let q28 := Nat.card (f.D.ty × Bool ⊕ Vec f.n × f.J.ty ⊕ (f.D.ty × Bool) × Fin q2)
                                 let q29 := Nat.card Unit + q28
                                 have q30 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q29))
                                 have q31 := Oom.fuse_left _ _ _ _ _ _ q15 q6 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q32 := Oom.fuse_left _ _ _ _ _ _ q31 q8 (Int.negSucc 63) (Int.negSucc 63) rfl
                                 have q33 := Oom.fuse_cancel _ _ _ _ _ _ q32 (Oom.L (Nat.card Unit)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q34 := Oom.fuse_both _ _ _ _ _ _ q33 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                 have q35 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 64) (Int.ofNat 1)
                                 have q36 := Oom.fuse_both _ _ _ _ _ _ q35 q6 (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                   (Int.negSucc 64000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) rfl
                                 have q37 := Oom.fuse_cancel _ _ _ _ _ _ q36 q8 (Int.negSucc 63) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q38 := Oom.fuse_both _ _ _ _ _ _ q37 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                 have q41 := fun (q39 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q6 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _
                                   (Scale.M_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q6 _ _ rfl) q39)
                                 have q42 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                                 have q43 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q42)
                                 have q44 := Oom.fuse_cancel _ _ _ _ _ _ q15 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q45 := Oom.fuse_both _ _ _ _ _ _ q44 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                 have q46 := Oom.fuse_pos _ _ _ _ _ _ q45 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q43
                                 have q47 := Oom.fuse_left _ _ _ _ _ _ q5 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q48 := Oom.fuse_cancel _ _ _ _ _ _ q47 q6 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q49 := Oom.fuse_both _ _ _ _ _ _ q48 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
                                 have q50 := Oom.fuse_neg _ _ _ _ _ _ q49 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q46
                                 have q51 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q41 q50)
                                 have q52 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 64000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                   (Int.ofNat 64000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000003)
                                 have q53 := Oom.fuse_cancel _ _ _ _ _ _ q52 q6 (Int.negSucc 64000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q54 := @Eq.refl ℤ (Int.negSucc 64000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000002)
                                 have q55 := Oom.fuse_both _ _ _ _ _ _ q53 Oom.dotU (Int.negSucc 2) (Int.negSucc 999999999999999999) (Int.negSucc 0) q54
                                 have q56 := Oom.fuse_pos _ _ _ _ _ _ q55 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q51
                                 let q58 := Oom.V (shield 1000000000000000000 * c.S)
                                 have q60 := fun (q57 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q8 (Oom.dot (Int.negSucc 0) q58 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dp_lower c) (@Oom.Order.restore _ _ _ _
                                   (@Oom.Order.step _ _ q58 q8 _ _ rfl) q57)
                                 have q61 := Oom.fuse_right _ _ _ _ _ _ q5 q6 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                   (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) rfl
                                 have q62 := Oom.fuse_left _ _ _ _ _ _ q61 q58 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                 have q63 := Oom.fuse_cancel _ _ _ _ _ _ q62 q8 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q64 := Oom.fuse_both _ _ _ _ _ _ q63 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q65 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                                 have q66 := Oom.fuse_right _ _ _ _ _ _ q65 q6 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                   (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) rfl
                                 have q67 := Oom.fuse_left _ _ _ _ _ _ q66 (Oom.V c.S) (Int.negSucc 999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
                                 have q68 := Oom.fuse_cancel _ _ _ _ _ _ q67 q58 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q69 := Oom.fuse_both _ _ _ _ _ _ q68 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 let q71 := Oom.V (shield 1000000000000000000 * c.dS)
                                 have q73 := fun (q70 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.S) (Oom.dot (Int.negSucc 0) q71 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.S_lower c)
                                   (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q71 _ _ _ rfl) q70)
                                 have q74 := Oom.fuse_right _ _ _ _ _ _ q5 q6 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                   (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) rfl
                                 have q75 := Oom.fuse_left _ _ _ _ _ _ q74 q71 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                 have q76 := Oom.fuse_cancel _ _ _ _ _ _ q75 (Oom.V c.S) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q77 := Oom.fuse_both _ _ _ _ _ _ q76 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q78 := Oom.fuse_right _ _ _ _ _ _ q65 q6 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) rfl
                                 have q79 := Oom.fuse_left _ _ _ _ _ _ q78 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
                                 have q80 := Oom.fuse_cancel _ _ _ _ _ _ q79 q71 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q81 := Oom.fuse_both _ _ _ _ _ _ q80 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 let q83 := Oom.V (shield 1000000000000000000 * c.R)
                                 have q85 := fun (q82 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) q83 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dS_lower c)
                                   (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q83 _ _ _ rfl) q82)
                                 have q86 := Oom.fuse_right _ _ _ _ _ _ q5 q6 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) rfl
                                 have q87 := Oom.fuse_left _ _ _ _ _ _ q86 q83 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                 have q88 := Oom.fuse_cancel _ _ _ _ _ _ q87 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q89 := Oom.fuse_both _ _ _ _ _ _ q88 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q90 := Oom.fuse_right _ _ _ _ _ _ q65 q6 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                                 have q91 := Oom.fuse_left _ _ _ _ _ _ q90 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
                                 have q92 := Oom.fuse_cancel _ _ _ _ _ _ q91 q83 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q93 := Oom.fuse_both _ _ _ _ _ _ q92 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 let q95 := Oom.V (shield 1000000000000000000 * c.R0)
                                 have q97 := fun (q94 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) q95 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R_lower c)
                                   (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q95 _ _ _ rfl) q94)
                                 have q98 := Oom.fuse_right _ _ _ _ _ _ q5 q6 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                                 have q99 := Oom.fuse_left _ _ _ _ _ _ q98 q95 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q100 := Oom.fuse_cancel _ _ _ _ _ _ q99 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q101 := Oom.fuse_both _ _ _ _ _ _ q100 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q102 := Oom.fuse_right _ _ _ _ _ _ q65 q6 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                 have q103 := Oom.fuse_left _ _ _ _ _ _ q102 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                 have q104 := Oom.fuse_cancel _ _ _ _ _ _ q103 q95 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q105 := Oom.fuse_both _ _ _ _ _ _ q104 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 let q107 := Oom.V (shield 1000000000000000000 * c.M)
                                 have q109 := fun (q106 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) q107 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R0_lower c)
                                   (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q107 _ _ _ rfl) q106)
                                 have q110 := Oom.fuse_right _ _ _ _ _ _ q5 q6 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                 have q111 := Oom.fuse_left _ _ _ _ _ _ q110 q107 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q112 := Oom.fuse_cancel _ _ _ _ _ _ q111 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q113 := Oom.fuse_both _ _ _ _ _ _ q112 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q114 := Oom.fuse_cancel _ _ _ _ _ _ q15 q6 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                 have q115 := Oom.fuse_cancel _ _ _ _ _ _ q114 q107 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q116 := Oom.fuse_both _ _ _ _ _ _ q115 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q117 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q107 (Oom.dot (Int.negSucc 999999999999999999) q6 Oom.dotZ))) (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
                                   (shield_eq 1000000000000000000))
                                 have q118 := Oom.fuse_pos _ _ _ _ _ _ q116 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q117
                                 have q119 := Oom.fuse_neg _ _ _ _ _ _ q113 rfl rfl rfl false false q118
                                 have q120 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q109 q119)
                                 have q121 := Oom.fuse_cancel _ _ _ _ _ _ q114 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q122 := Oom.fuse_both _ _ _ _ _ _ q121 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q123 := Oom.fuse_pos _ _ _ _ _ _ q122 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q120
                                 have q124 := Oom.fuse_neg _ _ _ _ _ _ q105 rfl rfl rfl false false q123
                                 have q125 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q95 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R0) Oom.dotZ)))) _
                                   (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q124
                                 have q126 := Oom.fuse_cancel _ _ _ _ _ _ q15 q6 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
                                 have q127 := Oom.fuse_cancel _ _ _ _ _ _ q126 q95 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q128 := Oom.fuse_both _ _ _ _ _ _ q127 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q129 := Oom.fuse_pos _ _ _ _ _ _ q128 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q125)
                                 have q130 := Oom.fuse_neg _ _ _ _ _ _ q101 rfl rfl rfl false false q129
                                 have q131 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q97 q130)
                                 have q132 := Oom.fuse_cancel _ _ _ _ _ _ q126 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q133 := Oom.fuse_both _ _ _ _ _ _ q132 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q134 := Oom.fuse_pos _ _ _ _ _ _ q133 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q131
                                 have q135 := Oom.fuse_neg _ _ _ _ _ _ q93 rfl rfl rfl false false q134
                                 have q136 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q83 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R) Oom.dotZ)))) _
                                   (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q135
                                 have q137 := Oom.fuse_cancel _ _ _ _ _ _ q15 q6 (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                                 have q138 := Oom.fuse_cancel _ _ _ _ _ _ q137 q83 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q139 := Oom.fuse_both _ _ _ _ _ _ q138 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q140 := Oom.fuse_pos _ _ _ _ _ _ q139 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q136)
                                 have q141 := Oom.fuse_neg _ _ _ _ _ _ q89 rfl rfl rfl false false q140
                                 have q142 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q85 q141)
                                 have q143 := Oom.fuse_cancel _ _ _ _ _ _ q137 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q144 := Oom.fuse_both _ _ _ _ _ _ q143 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q145 := Oom.fuse_pos _ _ _ _ _ _ q144 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q142
                                 have q146 := Oom.fuse_neg _ _ _ _ _ _ q81 rfl rfl rfl false false q145
                                 have q147 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q71 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dS) Oom.dotZ)))) _
                                   (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q146
                                 have q148 := Oom.fuse_cancel _ _ _ _ _ _ q15 q6 (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                   (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                                 have q149 := Oom.fuse_cancel _ _ _ _ _ _ q148 q71 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q150 := Oom.fuse_both _ _ _ _ _ _ q149 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q151 := Oom.fuse_pos _ _ _ _ _ _ q150 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q147)
                                 have q152 := Oom.fuse_neg _ _ _ _ _ _ q77 rfl rfl rfl false false q151
                                 have q153 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q73 q152)
                                 have q154 := Oom.fuse_cancel _ _ _ _ _ _ q148 (Oom.V c.S) (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q155 := Oom.fuse_both _ _ _ _ _ _ q154 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q156 := Oom.fuse_pos _ _ _ _ _ _ q155 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q153
                                 have q157 := Oom.fuse_neg _ _ _ _ _ _ q69 rfl rfl rfl false false q156
                                 have q158 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q58 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.S) Oom.dotZ)))) _
                                   (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q157
                                 have q159 := Oom.fuse_cancel _ _ _ _ _ _ q15 q6 (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                   (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                                 have q160 := Oom.fuse_cancel _ _ _ _ _ _ q159 q58 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q161 := Oom.fuse_both _ _ _ _ _ _ q160 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q162 := Oom.fuse_pos _ _ _ _ _ _ q161 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q158)
                                 have q163 := Oom.fuse_neg _ _ _ _ _ _ q64 rfl rfl rfl false false q162
                                 have q164 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q60 q163)
                                 have q165 := Oom.fuse_pos _ _ _ _ _ _ q38 rfl rfl rfl true _ q56 q164
                                 have q166 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ Oom.card_unit)
                                 have q167 := Oom.fuse_left _ _ _ _ _ _ q5 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q168 := Oom.fuse_cancel _ _ _ _ _ _ q167 (Oom.L (Nat.card Unit)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q169 := Oom.fuse_both _ _ _ _ _ _ q168 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q170 := Oom.fuse_cancel _ _ _ _ _ _ q15 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q171 := Oom.fuse_both _ _ _ _ _ _ q170 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q172 := Oom.fuse_pos _ _ _ _ _ _ q171 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 1 rfl 0 (@Eq.refl Bool true)))
                                 have q173 := Oom.fuse_neg _ _ _ _ _ _ q169 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q172
                                 have q174 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card Unit)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ q166 q173
                                 have q175 := Oom.fuse_pos _ _ _ _ _ _ q34 rfl rfl rfl true _ q165 (Oom.FM.Forward.toHolds _ _ q174)
                                 have q176 := Oom.fuse_left _ _ _ _ _ _ q9 (Oom.L (Nat.card Unit)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q177 := Oom.L q29
                                 have q178 := Oom.fuse_cancel _ _ _ _ _ _ q176 q177 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q179 := Oom.fuse_both _ _ _ _ _ _ q178 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                 have q180 := Oom.fuse_neg _ _ _ _ _ _ q179 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q175
                                 let q181 := Nat.card (f.D.ty × Bool)
                                 let q182 := Nat.card (Vec f.n × f.J.ty ⊕ (f.D.ty × Bool) × Fin q2)
                                 let q183 := q181 + q182
                                 have q184 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q183))
                                 have q185 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 64000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                   (Int.ofNat 64000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                 have q186 := Oom.fuse_cancel _ _ _ _ _ _ q185 q6 (Int.negSucc 63999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q187 := @Eq.refl ℤ (Int.negSucc 64000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                 have q188 := Oom.fuse_both _ _ _ _ _ _ q186 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q187
                                 have q189 := Oom.fuse_pos _ _ _ _ _ _ q188 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q51
                                 have q190 := Oom.fuse_right _ _ _ _ _ _ q35 q6 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                   (Int.negSucc 63999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                                 have q191 := Oom.fuse_cancel _ _ _ _ _ _ q190 q8 (Int.negSucc 63) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q192 := Oom.fuse_both _ _ _ _ _ _ q191 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                 have q193 := Oom.fuse_pos _ _ _ _ _ _ q192 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q189 q164
                                 have q194 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_prod f.D.ty Bool))
                                 let q196 := Oom.L (Nat.card f.D.ty * Nat.card Bool)
                                 let q197 := Oom.L (Nat.card f.D.ty)
                                 have q199 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (Nat.card f.D.ty * Nat.card Bool))
                                 have q201 := fun (q195 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q196 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card Bool)) (Oom.dot (Int.ofNat 1) q197 Oom.dotZ)))))
                                   (q198 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q196 Oom.dotZ))) => And.left q199 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q196 _ _ _
                                   (@Oom.Order.step _ _ q197 _ _ _ rfl) rfl) q195) q198
                                 have q202 := Oom.fuse_left _ _ _ _ _ _ q7 q197 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q203 := Oom.fuse_left _ _ _ _ _ _ q202 (Oom.L (Nat.card Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q204 := Oom.fuse_cancel _ _ _ _ _ _ q203 q196 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q205 := Oom.fuse_both _ _ _ _ _ _ q204 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                 let q206 := Oom.L (2 ^ c.M)
                                 have q207 := Oom.fuse_left _ _ _ _ _ _ q7 q206 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q208 := Oom.fuse_cancel _ _ _ _ _ _ q207 (Oom.L c.M) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q209 := Oom.fuse_both _ _ _ _ _ _ q208 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q210 := Oom.fuse_cancel _ _ _ _ _ _ q16 q206 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q211 := Oom.fuse_both _ _ _ _ _ _ q210 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q212 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q206 (Oom.dot (Int.ofNat 1) q6 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.M)))
                                 have q213 := Oom.fuse_pos _ _ _ _ _ _ q211 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q212
                                 have q214 := Oom.fuse_neg _ _ _ _ _ _ q209 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q213
                                 have q215 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.M) (Oom.dot (Int.ofNat 1) q206 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Scale.M_upper c)) q214
                                 have q216 := Oom.fuse_cancel _ _ _ _ _ _ q16 (Oom.L c.M) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q217 := Oom.fuse_both _ _ _ _ _ _ q216 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q218 := Oom.fuse_pos _ _ _ _ _ _ q217 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q215)
                                 have q219 := Oom.fuse_left _ _ _ _ _ _ q7 (Oom.L c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q220 := Oom.fuse_cancel _ _ _ _ _ _ q219 q197 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q221 := Oom.fuse_both _ _ _ _ _ _ q220 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q222 := Oom.fuse_neg _ _ _ _ _ _ q221 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q218
                                 have q223 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q197 (Oom.dot (Int.ofNat 1) (Oom.L c.M) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
                                   (@Format.dirs c f)) q222
                                 have q224 := Oom.fuse_cancel _ _ _ _ _ _ q16 q197 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q225 := Oom.fuse_both _ _ _ _ _ _ q224 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q226 := Oom.fuse_pos _ _ _ _ _ _ q225 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q223)
                                 have q227 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ Oom.card_bool)
                                 have q228 := Oom.fuse_left _ _ _ _ _ _ q5 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q229 := Oom.fuse_cancel _ _ _ _ _ _ q228 (Oom.L (Nat.card Bool)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q230 := Oom.fuse_both _ _ _ _ _ _ q229 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q231 := Oom.fuse_cancel _ _ _ _ _ _ q15 (Oom.L 2) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q232 := Oom.fuse_both _ _ _ _ _ _ q231 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                 have q233 := Oom.fuse_pos _ _ _ _ _ _ q232 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 2 rfl 1 (@Eq.refl Bool true)))
                                 have q234 := Oom.fuse_neg _ _ _ _ _ _ q230 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q233
                                 have q235 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card Bool)) (Oom.dot (Int.ofNat 1) (Oom.L 2) Oom.dotZ)))) _ q227 q234
                                 have q236 := Oom.fuse_left _ _ _ _ _ _ q31 q197 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q237 := Oom.fuse_cancel _ _ _ _ _ _ q236 (Oom.L (Nat.card Bool)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q238 := Oom.fuse_both _ _ _ _ _ _ q237 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q239 := Oom.fuse_pos _ _ _ _ _ _ q238 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q226 (Oom.FM.Forward.toHolds _ _ q235)
                                 have q240 := Oom.fuse_neg _ _ _ _ _ _ q205 rfl rfl rfl false false q239
                                 have q241 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000002)
                                 have q242 := Oom.fuse_cancel _ _ _ _ _ _ q241 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q243 := Oom.fuse_both _ _ _ _ _ _ q242 Oom.dotU (Int.negSucc 1) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                 have q244 := Oom.fuse_pos _ _ _ _ _ _ q243 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q51
                                 have q245 := Oom.fuse_cancel _ _ _ _ _ _ q7 q196 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q246 := Oom.fuse_both _ _ _ _ _ _ q245 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 1) rfl
                                 have q247 := Oom.fuse_neg _ _ _ _ _ _ q246 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q244
                                 have q248 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q201 q240 q247)
                                 have q249 := Oom.fuse_cancel _ _ _ _ _ _ q16 q196 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q250 := Oom.fuse_both _ _ _ _ _ _ q249 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                 have q251 := Oom.fuse_pos _ _ _ _ _ _ q250 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q248
                                 have q252 := Oom.fuse_left _ _ _ _ _ _ q7 q196 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q253 := Oom.L q181
                                 have q254 := Oom.fuse_cancel _ _ _ _ _ _ q252 q253 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q255 := Oom.fuse_both _ _ _ _ _ _ q254 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                 have q256 := Oom.fuse_neg _ _ _ _ _ _ q255 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q251
                                 have q257 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q253 (Oom.dot (Int.ofNat 1) q196 Oom.dotZ)))) _ q194 q256
                                 have q258 := Oom.fuse_left _ _ _ _ _ _ q16 q8 (Int.negSucc 63) (Int.negSucc 63) rfl
                                 have q259 := Oom.fuse_cancel _ _ _ _ _ _ q258 q253 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q260 := Oom.fuse_both _ _ _ _ _ _ q259 Oom.dotU (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                 have q261 := Oom.fuse_pos _ _ _ _ _ _ q260 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q193 (Oom.FM.Forward.toHolds _ _ q257)
                                 have q262 := Oom.fuse_left _ _ _ _ _ _ q9 q253 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q263 := Oom.L q183
                                 have q264 := Oom.fuse_cancel _ _ _ _ _ _ q262 q263 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q265 := Oom.fuse_both _ _ _ _ _ _ q264 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                 have q266 := Oom.fuse_neg _ _ _ _ _ _ q265 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q261
                                 let q267 := Nat.card ((f.D.ty × Bool) × Fin q2)
                                 let q268 := Nat.card (Vec f.n × f.J.ty) + q267
                                 have q269 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q268))
                                 have q270 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 43) (Int.ofNat 1)
                                 have q271 := Oom.fuse_both _ _ _ _ _ _ q270 q6 (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                   (Int.negSucc 43000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) rfl
                                 have q272 := Oom.fuse_cancel _ _ _ _ _ _ q271 q8 (Int.negSucc 42) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q273 := Oom.fuse_both _ _ _ _ _ _ q272 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                 have q274 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 43000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                   (Int.ofNat 43000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000001)
                                 have q275 := Oom.fuse_cancel _ _ _ _ _ _ q274 q6 (Int.negSucc 43000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q276 := @Eq.refl ℤ (Int.negSucc 43000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000)
                                 have q277 := Oom.fuse_both _ _ _ _ _ _ q275 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q276
                                 have q278 := Oom.fuse_pos _ _ _ _ _ _ q277 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q51
                                 have q279 := Oom.fuse_pos _ _ _ _ _ _ q273 rfl rfl rfl true _ q278 q164
                                 have q280 := Oom.fuse_right _ _ _ _ _ _ q5 q8 (Int.ofNat 21) (Int.negSucc 20) rfl
                                 let q281 := Oom.L (Nat.card (Vec f.n) * Nat.card f.J.ty)
                                 have q282 := Oom.fuse_left _ _ _ _ _ _ q280 q281 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q283 := Oom.L (Nat.card (Vec f.n × f.J.ty))
                                 have q284 := Oom.fuse_cancel _ _ _ _ _ _ q282 q283 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q285 := Oom.fuse_both _ _ _ _ _ _ q284 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 let q287 := Oom.L (Nat.card f.J.ty)
                                 let q288 := Oom.L (Nat.card (Vec f.n))
                                 have q291 := fun (q286 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q281 (Oom.dot (Int.ofNat 1) q287 (Oom.dot (Int.ofNat 1) q288 Oom.dotZ))))) (q289 : Oom.Miss false (Oom.dot
                                   (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q281 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q281 _ _ _
                                   (@Oom.Order.step _ _ q288 q287 _ _ rfl) rfl) q286) q289
                                 have q292 := Oom.fuse_left _ _ _ _ _ _ q280 q288 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q293 := Oom.fuse_left _ _ _ _ _ _ q292 q287 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q294 := Oom.fuse_cancel _ _ _ _ _ _ q293 q281 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q295 := Oom.fuse_both _ _ _ _ _ _ q294 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q296 := Oom.fuse_both _ _ _ _ _ _ q15 q8 (Int.negSucc 20) (Int.ofNat 1) (Int.negSucc 19) rfl
                                 have q297 := Oom.fuse_left _ _ _ _ _ _ q296 q288 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q298 := Oom.fuse_cancel _ _ _ _ _ _ q297 q287 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q299 := Oom.fuse_both _ _ _ _ _ _ q298 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q300 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (card_vector f.n))
                                 have q301 := Oom.fuse_right _ _ _ _ _ _ q5 q8 (Int.ofNat 20) (Int.negSucc 19) rfl
                                 let q302 := Oom.L (2 ^ f.n)
                                 have q303 := Oom.fuse_left _ _ _ _ _ _ q301 q302 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q304 := Oom.fuse_cancel _ _ _ _ _ _ q303 q288 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q305 := Oom.fuse_both _ _ _ _ _ _ q304 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q306 := Oom.Laws.V_le _ _ (Oom.eq_le (hi c) _ (@Eq.refl ℕ (20 * c.dp)))
                                 have q307 := Oom.fuse_cancel _ _ _ _ _ _ q15 q8 (Int.negSucc 19) (Int.ofNat 20) rfl
                                 let q308 := Oom.V (20 * c.dp)
                                 have q309 := Oom.fuse_cancel _ _ _ _ _ _ q307 q308 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q310 := Oom.fuse_both _ _ _ _ _ _ q309 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q311 := Oom.Laws.V_mul_l_up _ _ _ (@Eq.refl ℕ (20 * c.dp)) _ (@Eq.refl ℕ 20)
                                 have q312 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q308 (Oom.dot (Int.ofNat 20) q8 Oom.dotZ))) q311
                                 have q313 := Oom.fuse_pos _ _ _ _ _ _ q310 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q312
                                 have q314 := Oom.fuse_left _ _ _ _ _ _ q301 q308 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q315 := Oom.fuse_cancel _ _ _ _ _ _ q314 (Oom.V (hi c)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q316 := Oom.fuse_both _ _ _ _ _ _ q315 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q317 := Oom.fuse_neg _ _ _ _ _ _ q316 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q313
                                 have q318 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (hi c)) (Oom.dot (Int.ofNat 1) q308 Oom.dotZ)))) _ q306 q317
                                 have q319 := Oom.fuse_cancel _ _ _ _ _ _ q307 (Oom.V (hi c)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q320 := Oom.fuse_both _ _ _ _ _ _ q319 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q321 := Oom.fuse_pos _ _ _ _ _ _ q320 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q318)
                                 have q322 := Oom.fuse_left _ _ _ _ _ _ q301 (Oom.V (hi c)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q323 := Oom.fuse_cancel _ _ _ _ _ _ q322 (Oom.V f.n) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q324 := Oom.fuse_both _ _ _ _ _ _ q323 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q325 := Oom.fuse_neg _ _ _ _ _ _ q324 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q321
                                 have q326 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V f.n) (Oom.dot (Int.ofNat 1) (Oom.V (hi c)) Oom.dotZ)))) _ (Oom.Laws.V_le _ _
                                   (@Format.high c f)) q325
                                 have q327 := Oom.fuse_cancel _ _ _ _ _ _ q307 (Oom.V f.n) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q328 := Oom.fuse_both _ _ _ _ _ _ q327 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q329 := Oom.fuse_pos _ _ _ _ _ _ q328 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q326)
                                 have q330 := Oom.fuse_left _ _ _ _ _ _ q301 (Oom.V f.n) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q331 := Oom.fuse_cancel _ _ _ _ _ _ q330 q302 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q332 := Oom.fuse_both _ _ _ _ _ _ q331 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q333 := Oom.fuse_neg _ _ _ _ _ _ q332 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q329
                                 have q334 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q302 (Oom.dot (Int.ofNat 1) (Oom.V f.n) Oom.dotZ)))) _ (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ
                                   (2 ^ f.n))) q333
                                 have q335 := Oom.fuse_cancel _ _ _ _ _ _ q307 q302 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q336 := Oom.fuse_both _ _ _ _ _ _ q335 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q337 := Oom.fuse_pos _ _ _ _ _ _ q336 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q334)
                                 have q338 := Oom.fuse_neg _ _ _ _ _ _ q305 rfl rfl rfl false false q337
                                 have q339 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q288 (Oom.dot (Int.ofNat 1) q302 Oom.dotZ)))) _ q300 q338
                                 have q340 := Oom.fuse_cancel _ _ _ _ _ _ q307 q288 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q341 := Oom.fuse_both _ _ _ _ _ _ q340 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q342 := Oom.fuse_pos _ _ _ _ _ _ q341 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q339)
                                 have q343 := Oom.fuse_right _ _ _ _ _ _ q5 q8 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 let q344 := Oom.L f.progress
                                 have q345 := Oom.fuse_left _ _ _ _ _ _ q343 q344 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q346 := Oom.fuse_cancel _ _ _ _ _ _ q345 q287 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q347 := Oom.fuse_both _ _ _ _ _ _ q346 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q348 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.p_eq c))
                                 have q349 := Oom.fuse_cancel _ _ _ _ _ _ q15 q8 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 let q350 := Oom.L (2 ^ c.dp)
                                 have q351 := Oom.fuse_cancel _ _ _ _ _ _ q349 q350 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q352 := Oom.fuse_both _ _ _ _ _ _ q351 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q353 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q350 (Oom.dot (Int.ofNat 1) q8 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dp)))
                                 have q354 := Oom.fuse_pos _ _ _ _ _ _ q352 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q353
                                 have q355 := Oom.fuse_left _ _ _ _ _ _ q343 q350 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q356 := Oom.L c.p
                                 have q357 := Oom.fuse_cancel _ _ _ _ _ _ q355 q356 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q358 := Oom.fuse_both _ _ _ _ _ _ q357 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q359 := Oom.fuse_neg _ _ _ _ _ _ q358 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q354
                                 have q360 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q356 (Oom.dot (Int.ofNat 1) q350 Oom.dotZ)))) _ q348 q359
                                 have q361 := Oom.fuse_cancel _ _ _ _ _ _ q349 q356 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q362 := Oom.fuse_both _ _ _ _ _ _ q361 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q363 := Oom.fuse_pos _ _ _ _ _ _ q362 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q360)
                                 have q364 := Oom.fuse_left _ _ _ _ _ _ q343 q356 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q365 := Oom.fuse_cancel _ _ _ _ _ _ q364 q344 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q366 := Oom.fuse_both _ _ _ _ _ _ q365 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q367 := Oom.fuse_neg _ _ _ _ _ _ q366 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q363
                                 have q368 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q344 (Oom.dot (Int.ofNat 1) q356 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (@Format.early c f)) q367
                                 have q369 := Oom.fuse_cancel _ _ _ _ _ _ q349 q344 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q370 := Oom.fuse_both _ _ _ _ _ _ q369 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q371 := Oom.fuse_pos _ _ _ _ _ _ q370 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q368)
                                 have q372 := Oom.fuse_neg _ _ _ _ _ _ q347 rfl rfl rfl false false q371
                                 have q373 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q287 (Oom.dot (Int.ofNat 1) q344 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (@Format.slots c f)) q372
                                 have q374 := Oom.fuse_pos _ _ _ _ _ _ q299 rfl rfl rfl true _ q342 (Oom.FM.Forward.toHolds _ _ q373)
                                 have q375 := Oom.fuse_neg _ _ _ _ _ _ q295 rfl rfl rfl false false q374
                                 have q376 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 21) (Int.ofNat 1)
                                 have q377 := Oom.fuse_right _ _ _ _ _ _ q376 q6 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                   (Int.negSucc 20999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                                 have q378 := Oom.fuse_cancel _ _ _ _ _ _ q377 q8 (Int.negSucc 20) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q379 := Oom.fuse_both _ _ _ _ _ _ q378 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                 have q380 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 21000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                   (Int.ofNat 21000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                 have q381 := Oom.fuse_cancel _ _ _ _ _ _ q380 q6 (Int.negSucc 20999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q382 := @Eq.refl ℤ (Int.negSucc 21000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                 have q383 := Oom.fuse_both _ _ _ _ _ _ q381 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q382
                                 have q384 := Oom.fuse_pos _ _ _ _ _ _ q383 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q51
                                 have q385 := Oom.fuse_pos _ _ _ _ _ _ q379 rfl rfl rfl true _ q384 q164
                                 have q386 := Oom.fuse_cancel _ _ _ _ _ _ q280 q281 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q387 := Oom.fuse_both _ _ _ _ _ _ q386 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                 have q388 := Oom.fuse_neg _ _ _ _ _ _ q387 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q385
                                 have q389 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q291 q375 q388)
                                 have q390 := Oom.fuse_cancel _ _ _ _ _ _ q15 q8 (Int.negSucc 20) (Int.ofNat 21) rfl
                                 have q391 := Oom.fuse_cancel _ _ _ _ _ _ q390 q281 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q392 := Oom.fuse_both _ _ _ _ _ _ q391 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q393 := Oom.fuse_pos _ _ _ _ _ _ q392 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q389
                                 have q394 := Oom.fuse_neg _ _ _ _ _ _ q285 rfl rfl rfl false false q393
                                 have q395 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q283 (Oom.dot (Int.ofNat 1) q281 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _
                                   (@Nat.card_prod _ _))) q394
                                 have q396 := Oom.fuse_both _ _ _ _ _ _ q31 q8 (Int.negSucc 63) (Int.ofNat 21) (Int.negSucc 42) rfl
                                 have q397 := Oom.fuse_cancel _ _ _ _ _ _ q396 q283 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q398 := Oom.fuse_both _ _ _ _ _ _ q397 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                 have q399 := Oom.fuse_pos _ _ _ _ _ _ q398 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q279 (Oom.FM.Forward.toHolds _ _ q395)
                                 have q400 := Oom.fuse_left _ _ _ _ _ _ q9 q283 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q401 := Oom.L q268
                                 have q402 := Oom.fuse_cancel _ _ _ _ _ _ q400 q401 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q403 := Oom.fuse_both _ _ _ _ _ _ q402 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                 have q404 := Oom.fuse_neg _ _ _ _ _ _ q403 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q399
                                 let q406 := Nat.card (Fin q2)
                                 let q407 := Oom.L (q181 * q406)
                                 let q408 := Oom.L q406
                                 let q409 := Oom.dot (Int.ofNat 1) q253 Oom.dotZ
                                 have q412 := fun (q405 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q407 (Oom.dot (Int.ofNat 1) q408 q409)))) (q410 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                   (Int.negSucc 0) q407 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q181 q406 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q407 _ _ _ (@Oom.Order.step _ _ q253 q408 _ q409 rfl) rfl) q405) q410
                                 have q413 := Oom.fuse_cancel _ _ _ _ _ _ q31 q8 (Int.negSucc 63) (Int.ofNat 64) rfl
                                 have q414 := Oom.fuse_left _ _ _ _ _ _ q413 q253 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q415 := Oom.fuse_cancel _ _ _ _ _ _ q414 q408 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q416 := Oom.fuse_both _ _ _ _ _ _ q415 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                 have q417 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin q2))
                                 have q418 := Oom.fuse_right _ _ _ _ _ _ q5 q8 (Int.ofNat 64) (Int.negSucc 63) rfl
                                 let q419 := Oom.L q2
                                 have q420 := Oom.fuse_left _ _ _ _ _ _ q418 q419 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q421 := Oom.fuse_cancel _ _ _ _ _ _ q420 q408 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q422 := Oom.fuse_both _ _ _ _ _ _ q421 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q423 := Oom.Laws.L_leRow _ _ (Oom.eq_le q2 _ (@Eq.refl ℕ (c.p ^ 64)))
                                 have q424 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.p ^ 64)) _ (@Eq.refl ℕ 64) (@Eq.refl Bool true)
                                 have q425 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 64)
                                 have q426 := Oom.fuse_right _ _ _ _ _ _ q425 q8 (Int.ofNat 64) (Int.negSucc 0) rfl
                                 have q427 := Oom.fuse_left _ _ _ _ _ _ q426 q356 (Int.ofNat 64) (Int.ofNat 1) rfl
                                 let q428 := Oom.L (c.p ^ 64)
                                 have q429 := Oom.fuse_cancel _ _ _ _ _ _ q427 q428 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q430 := Oom.fuse_both _ _ _ _ _ _ q429 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q431 := Oom.fuse_neg _ _ _ _ _ _ q430 rfl rfl rfl false false q363
                                 have q432 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q428 (Oom.dot (Int.ofNat 64) q356 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
                                   (Oom.dot (Int.negSucc 0) q428 Oom.dotZ))) _ q424 q431 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q418 q428 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ
                                   (Int.negSucc 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q193)
                                 have q433 := Oom.fuse_cancel _ _ _ _ _ _ q15 q8 (Int.negSucc 63) (Int.ofNat 64) rfl
                                 have q434 := Oom.fuse_cancel _ _ _ _ _ _ q433 q428 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q435 := Oom.fuse_both _ _ _ _ _ _ q434 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q436 := Oom.fuse_pos _ _ _ _ _ _ q435 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q432)
                                 have q437 := Oom.fuse_left _ _ _ _ _ _ q418 q428 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q438 := Oom.fuse_cancel _ _ _ _ _ _ q437 q419 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q439 := Oom.fuse_both _ _ _ _ _ _ q438 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q440 := Oom.fuse_neg _ _ _ _ _ _ q439 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q436
                                 have q441 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q419 (Oom.dot (Int.ofNat 1) q428 Oom.dotZ)))) _ q423 q440
                                 have q442 := Oom.fuse_cancel _ _ _ _ _ _ q433 q419 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q443 := Oom.fuse_both _ _ _ _ _ _ q442 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q444 := Oom.fuse_pos _ _ _ _ _ _ q443 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q441)
                                 have q445 := Oom.fuse_neg _ _ _ _ _ _ q422 rfl rfl rfl false false q444
                                 have q446 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q408 (Oom.dot (Int.ofNat 1) q419 Oom.dotZ)))) _ q417 q445
                                 have q447 := Oom.fuse_pos _ _ _ _ _ _ q416 rfl rfl rfl true _ (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q16 q253 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ
                                   (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q257)) (Oom.FM.Forward.toHolds _ _ q446)
                                 have q448 := Oom.fuse_left _ _ _ _ _ _ q262 q408 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q449 := Oom.fuse_cancel _ _ _ _ _ _ q448 q407 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q450 := Oom.fuse_both _ _ _ _ _ _ q449 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                 have q451 := Oom.fuse_neg _ _ _ _ _ _ q450 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q447
                                 have q452 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 64000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                   (Int.ofNat 64000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000002)
                                 have q453 := Oom.fuse_cancel _ _ _ _ _ _ q452 q6 (Int.negSucc 64000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q454 := @Eq.refl ℤ (Int.negSucc 64000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000001)
                                 have q455 := Oom.fuse_both _ _ _ _ _ _ q453 Oom.dotU (Int.negSucc 1) (Int.negSucc 999999999999999999) (Int.negSucc 0) q454
                                 have q456 := Oom.fuse_pos _ _ _ _ _ _ q455 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q51
                                 have q457 := Oom.fuse_both _ _ _ _ _ _ q37 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 1) rfl
                                 have q458 := Oom.fuse_pos _ _ _ _ _ _ q457 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q456 q164
                                 have q459 := Oom.fuse_cancel _ _ _ _ _ _ q9 q407 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q460 := Oom.fuse_both _ _ _ _ _ _ q459 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                 have q461 := Oom.fuse_neg _ _ _ _ _ _ q460 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q458
                                 have q462 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q412 q451 q461)
                                 have q463 := Oom.fuse_cancel _ _ _ _ _ _ q17 q407 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q464 := Oom.fuse_both _ _ _ _ _ _ q463 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q465 := Oom.fuse_pos _ _ _ _ _ _ q464 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q462
                                 have q466 := Oom.fuse_left _ _ _ _ _ _ q9 q407 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q467 := Oom.L q267
                                 have q468 := Oom.fuse_cancel _ _ _ _ _ _ q466 q467 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q469 := Oom.fuse_both _ _ _ _ _ _ q468 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                 have q470 := Oom.fuse_neg _ _ _ _ _ _ q469 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q465
                                 have q471 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q467 (Oom.dot (Int.ofNat 1) q407 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q267 _ (@Oom.eq_le q267 _
                                   (@Nat.card_prod _ _))) q470
                                 have q472 := Oom.fuse_cancel _ _ _ _ _ _ q17 q467 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q473 := Oom.fuse_both _ _ _ _ _ _ q472 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q474 := Oom.fuse_pos _ _ _ _ _ _ q473 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q471)
                                 have q475 := Oom.fuse_left _ _ _ _ _ _ q9 q467 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q476 := Oom.fuse_cancel _ _ _ _ _ _ q475 q401 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q477 := Oom.fuse_both _ _ _ _ _ _ q476 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                 have q478 := Oom.fuse_neg _ _ _ _ _ _ q477 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q474
                                 have q479 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q401 (Oom.dot (Int.ofNat 1) q283 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU
                                   (Oom.dot (Int.negSucc 0) q401 (Oom.dot (Int.ofNat 1) q467 Oom.dotZ)))) _ q269 q404 q478
                                 have q480 := Oom.fuse_cancel _ _ _ _ _ _ q17 q401 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q481 := Oom.fuse_both _ _ _ _ _ _ q480 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q482 := Oom.fuse_pos _ _ _ _ _ _ q481 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q479)
                                 have q483 := Oom.fuse_left _ _ _ _ _ _ q9 q401 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q484 := Oom.L q182
                                 have q485 := Oom.fuse_cancel _ _ _ _ _ _ q483 q484 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q486 := Oom.fuse_both _ _ _ _ _ _ q485 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                 have q487 := Oom.fuse_neg _ _ _ _ _ _ q486 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q482
                                 have q488 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q484 (Oom.dot (Int.ofNat 1) q401 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q182 _ (@Oom.eq_le q182 _
                                   (@Nat.card_sum _ _ q24 q25))) q487
                                 have q489 := Oom.fuse_cancel _ _ _ _ _ _ q17 q484 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q490 := Oom.fuse_both _ _ _ _ _ _ q489 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q491 := Oom.fuse_pos _ _ _ _ _ _ q490 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q488)
                                 have q492 := Oom.fuse_left _ _ _ _ _ _ q9 q484 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q493 := Oom.fuse_cancel _ _ _ _ _ _ q492 q263 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q494 := Oom.fuse_both _ _ _ _ _ _ q493 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                 have q495 := Oom.fuse_neg _ _ _ _ _ _ q494 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q491
                                 have q496 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q263 q409))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q263 (Oom.dot
                                   (Int.ofNat 1) q484 Oom.dotZ)))) _ q184 q266 q495
                                 have q497 := Oom.fuse_cancel _ _ _ _ _ _ q17 q263 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q498 := Oom.fuse_both _ _ _ _ _ _ q497 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q499 := Oom.fuse_pos _ _ _ _ _ _ q498 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q496)
                                 have q500 := Oom.fuse_left _ _ _ _ _ _ q9 q263 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q501 := Oom.L q28
                                 have q502 := Oom.fuse_cancel _ _ _ _ _ _ q500 q501 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q503 := Oom.fuse_both _ _ _ _ _ _ q502 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                 have q504 := Oom.fuse_neg _ _ _ _ _ _ q503 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q499
                                 have q505 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q501 (Oom.dot (Int.ofNat 1) q263 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q28 _ (@Oom.eq_le q28 _
                                   (@Nat.card_sum _ _ q20 (@Finite.instSum _ _ q24 q25)))) q504
                                 have q506 := Oom.fuse_cancel _ _ _ _ _ _ q17 q501 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q507 := Oom.fuse_both _ _ _ _ _ _ q506 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q508 := Oom.fuse_pos _ _ _ _ _ _ q507 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q505)
                                 have q509 := Oom.fuse_left _ _ _ _ _ _ q9 q501 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q510 := Oom.fuse_cancel _ _ _ _ _ _ q509 q177 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q511 := Oom.fuse_both _ _ _ _ _ _ q510 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                 have q512 := Oom.fuse_neg _ _ _ _ _ _ q511 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q508
                                 have q513 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q177 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card Unit)) Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                   (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q177 (Oom.dot (Int.ofNat 1) q501 Oom.dotZ)))) _ q30 q180 q512
                                 have q514 := Oom.fuse_cancel _ _ _ _ _ _ q17 q177 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q515 := Oom.fuse_both _ _ _ _ _ _ q514 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q516 := Oom.fuse_pos _ _ _ _ _ _ q515 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q513)
                                 have q517 := Oom.fuse_left _ _ _ _ _ _ q9 q177 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q518 := Oom.fuse_cancel _ _ _ _ _ _ q517 q10 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q519 := Oom.fuse_both _ _ _ _ _ _ q518 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                                 have q520 := Oom.fuse_neg _ _ _ _ _ _ q519 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q516
                                 have q521 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q10 (Oom.dot (Int.ofNat 1) q177 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q27)) q520
                                 have q522 := Oom.fuse_pos _ _ _ _ _ _ q19 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q521)
                                 have q523 := Oom.fuse_neg _ _ _ _ _ _ q14 rfl rfl rfl false false q522
                                 have q524 := Oom.fuse_left _ _ _ _ _ _ q15 q6 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q525 := Oom.fuse_both _ _ _ _ _ _ q524 q8 (Int.ofNat 64) (Int.negSucc 127) (Int.negSucc 63) rfl
                                 have q526 := Oom.fuse_cancel _ _ _ _ _ _ q525 q12 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q527 := Oom.fuse_both _ _ _ _ _ _ q526 Oom.dotU (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
                                 have q528 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 63999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                   (Int.ofNat 63999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998999999999999999996)
                                 have q529 := Oom.fuse_cancel _ _ _ _ _ _ q528 q6 (Int.negSucc 63999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q530 := @Eq.refl ℤ (Int.negSucc 63999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998999999999999999995)
                                 have q531 := Oom.fuse_both _ _ _ _ _ _ q529 Oom.dotU (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 0) q530
                                 have q532 := Oom.fuse_pos _ _ _ _ _ _ q531 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q51
                                 have q533 := Oom.fuse_both _ _ _ _ _ _ q35 q6 (Int.ofNat 1) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                   (Int.negSucc 63999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998) rfl
                                 have q534 := Oom.fuse_cancel _ _ _ _ _ _ q533 q8 (Int.negSucc 63) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q535 := Oom.fuse_both _ _ _ _ _ _ q534 Oom.dotU (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
                                 have q536 := Oom.fuse_pos _ _ _ _ _ _ q535 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q532 q164
                                 let q538 := Oom.L (Scale.maxInputs c)
                                 have q541 := Oom.fuse_right _ _ _ _ _ _ q5 q8 (Int.negSucc 127) (Int.ofNat 128) rfl
                                 have q542 := Oom.fuse_left _ _ _ _ _ _ q541 q538 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q543 := Oom.fuse_cancel _ _ _ _ _ _ q542 q12 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q544 := Oom.fuse_both _ _ _ _ _ _ q543 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 let q546 := Oom.L (c.p ^ shield 128)
                                 have q547 := Oom.eq_le _ (Scale.maxInputs c) (@Eq.refl ℕ (c.p ^ shield 128))
                                 have q549 := fun (q545 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q538 (Oom.dot (Int.negSucc 0) q546 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ q547 (@Oom.Order.restore _ _ _ _
                                   (@Oom.Order.step _ _ q546 q538 _ _ rfl) q545)
                                 have q550 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.p ^ shield 128)) _ (shield_eq 128) (@Eq.refl Bool true)
                                 have q551 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 128)
                                 have q552 := Oom.fuse_right _ _ _ _ _ _ q551 q8 (Int.negSucc 127) (Int.ofNat 1) rfl
                                 have q553 := Oom.fuse_left _ _ _ _ _ _ q552 q356 (Int.negSucc 127) (Int.negSucc 0) rfl
                                 have q554 := Oom.fuse_cancel _ _ _ _ _ _ q553 q546 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q555 := Oom.fuse_both _ _ _ _ _ _ q554 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q558 := fun (q556 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q356 (Oom.dot (Int.negSucc 0) q350 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _
                                   (Scale.p_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q350 q356 _ _ rfl) q556)
                                 have q559 := Oom.fuse_right _ _ _ _ _ _ q5 q8 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q560 := Oom.fuse_left _ _ _ _ _ _ q559 q350 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q561 := Oom.fuse_cancel _ _ _ _ _ _ q560 q356 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q562 := Oom.fuse_both _ _ _ _ _ _ q561 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q563 := Oom.fuse_cancel _ _ _ _ _ _ q15 q8 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q564 := Oom.fuse_cancel _ _ _ _ _ _ q563 q350 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q565 := Oom.fuse_both _ _ _ _ _ _ q564 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q566 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q350 (Oom.dot (Int.negSucc 0) q8 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dp)))
                                 have q567 := Oom.fuse_pos _ _ _ _ _ _ q565 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q566
                                 have q568 := Oom.fuse_neg _ _ _ _ _ _ q562 rfl rfl rfl false false q567
                                 have q569 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q558 q568)
                                 have q570 := Oom.fuse_cancel _ _ _ _ _ _ q563 q356 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q571 := Oom.fuse_both _ _ _ _ _ _ q570 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q572 := Oom.fuse_pos _ _ _ _ _ _ q571 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q569
                                 have q573 := Oom.fuse_neg _ _ _ _ _ _ q555 rfl rfl rfl false false q572
                                 have q574 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q546 (Oom.dot (Int.negSucc 127) q356 Oom.dotZ)))) _ q550 q573
                                 have q575 := Oom.fuse_cancel _ _ _ _ _ _ q15 q8 (Int.ofNat 128) (Int.negSucc 127) rfl
                                 have q576 := Oom.fuse_cancel _ _ _ _ _ _ q575 q546 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q577 := Oom.fuse_both _ _ _ _ _ _ q576 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q578 := Oom.fuse_pos _ _ _ _ _ _ q577 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q574)
                                 have q579 := Oom.fuse_left _ _ _ _ _ _ q541 q546 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q580 := Oom.fuse_cancel _ _ _ _ _ _ q579 q538 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q581 := Oom.fuse_both _ _ _ _ _ _ q580 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q582 := Oom.fuse_neg _ _ _ _ _ _ q581 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q578
                                 have q583 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q549 q582)
                                 have q584 := Oom.fuse_cancel _ _ _ _ _ _ q575 q538 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q585 := Oom.fuse_both _ _ _ _ _ _ q584 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q586 := Oom.fuse_pos _ _ _ _ _ _ q585 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q583
                                 have q587 := Oom.fuse_neg _ _ _ _ _ _ q544 rfl rfl rfl true true q586
                                 have q591 := fun (q1 : Nat.lt (Scale.maxInputs c) q4) => have q540 := (fun (q537 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q12 (Oom.dot (Int.negSucc 0) q538 Oom.dotZ)))) =>
                                   And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q538 q12 _ _ rfl) q537) :); have q588 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q540 q587) :);
                                   have q589 := (Oom.fuse_pos _ _ _ _ _ _ q527 rfl rfl rfl false _ q536 q588 :);
                                   (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q12 (Oom.dot (Int.ofNat 1) q10 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q4 _ (@Oom.eq_le q4 _
                                      (@Oom.fcard _ _))) q523 q589 :)
                                 exact Nat.le_of_not_gt q591)))

lemma live (n) : n ∈ w.ports.live ↔ w.on n := mem_filter.trans (and_iff_right (mem_univ _))

/-- Present lines. -/
def wired : Finset f.Jack := {j | (w.ext j).isSome}

lemma sum (cost : f.Name → ℕ) :
    ∑ n ∈ w.ports.live, cost n =
      cost main + (∑ p, cost (index p)) + (∑ j ∈ w.wired, cost (line j)) +
        ∑ p, ∑ i ∈ Iio (w.want p), cost (plug p i) := by
  change ∑ n ∈ {a | w.on a}, cost n = _
  have h (p) : Iio (w.want p) = ({i | i < w.want p} : Finset _) := by ext; simp
  simp only [wired, h, sum_filter, Fintype.sum_sum_type, Fintype.sum_prod_type, on,
    add_assoc, index, plug, line, main]
  simp only [univ_unique, PUnit.default_eq_unit, ↓reduceIte, sum_singleton]
  congr!

lemma arity : w.ports.size.val + 1 =
    1 + Fintype.card f.Side + #w.wired + ∑ p, (w.want p).val := by
  rw [Ports.arity]
  simpa using w.sum (fun _ => 1)

end Panel

variable (k : Index f) (a : f.Front) (v : f.B)

/-- Source base and shift of an incident arc. -/
def origin (p : f.Side) :=
  if p.2 then a.1.graph.dart v p else (v, 0)

/-- Incident arc. -/
def arc (p : f.Side) : f.Arc := ((origin a v p).1, p.1)

/-- Exterior line assigned at slot. -/
def socket (j : f.Jack) := a.1.lines v j.1 j.2

/-- Build key data. -/
def panel : Panel f where
  turn p := (origin a v p).2
  ext j := (socket a v j).map Prod.snd
  want p := chunks a (arc a v p)

set_option maxHeartbeats 4000000 in
/-- Fallback exterior address. -/
def dummy (c : Scale) : c.Outer := (⟨0, by (set_option backward.isDefEq.respectTransparency false in
                                            have q2 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                            let q3 := Oom.V c.S
                                            have q4 := Oom.fuse_right _ _ _ _ _ _ q2 q3 (Int.ofNat 4) (Int.ofNat 4) rfl
                                            let q5 := Oom.V c.dp
                                            have q6 := Oom.fuse_right _ _ _ _ _ _ q4 q5 (Int.negSucc 10019) (Int.negSucc 10019) rfl
                                            let q7 := Oom.V c.dJ
                                            have q8 := Oom.fuse_right _ _ _ _ _ _ q6 q7 (Int.ofNat 10) (Int.ofNat 10) rfl
                                            let q9 := Oom.V c.dT
                                            have q10 := Oom.fuse_right _ _ _ _ _ _ q8 q9 (Int.negSucc 999999999999999998) (Int.negSucc 999999999999999998) rfl
                                            have q11 := Oom.fuse_cancel _ _ _ _ _ _ q10 (Oom.L 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                            have q12 := Oom.fuse_both _ _ _ _ _ _ q11 Oom.dotU (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 1) rfl
                                            have q13 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 999999999999999999) (Int.ofNat 2)
                                            have q14 := Oom.fuse_left _ _ _ _ _ _ q13 q3 (Int.ofNat 4) (Int.ofNat 2) rfl
                                            have q15 := Oom.fuse_left _ _ _ _ _ _ q14 q5 (Int.negSucc 10019) (Int.negSucc 5009) rfl
                                            have q16 := Oom.fuse_both _ _ _ _ _ _ q15 q7 (Int.ofNat 10) (Int.negSucc 999999999999999999) (Int.negSucc 499999999999999999499999999999999994) rfl
                                            have q17 := Oom.fuse_cancel _ _ _ _ _ _ q16 q9 (Int.negSucc 999999999999999998) (Int.ofNat 1) rfl
                                            have q18 := Oom.fuse_both _ _ _ _ _ _ q17 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 0) rfl
                                            have q19 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 499999999999999999499999999999999995) (Int.ofNat 1)
                                            have q20 := Oom.fuse_left _ _ _ _ _ _ q19 q3 (Int.ofNat 2) (Int.ofNat 2) rfl
                                            have q21 := Oom.fuse_both _ _ _ _ _ _ q20 q5 (Int.negSucc 5009) (Int.negSucc 999999999999999999) (Int.negSucc 499999999999999999499999999999999995000000000000005009) rfl
                                            have q22 := Oom.fuse_cancel _ _ _ _ _ _ q21 q7 (Int.negSucc 499999999999999999499999999999999994) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q23 := Oom.fuse_both _ _ _ _ _ _ q22 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                            have q24 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 499999999999999999499999999999999995000000000000005010) (Int.ofNat 1)
                                            have q25 := @Eq.refl ℤ (Int.negSucc 499999999999999999499999999999999995000000000000005009999999999999999997)
                                            have q26 := Oom.fuse_both _ _ _ _ _ _ q24 q3 (Int.ofNat 2) (Int.negSucc 999999999999999999) (Int.negSucc 499999999999999999499999999999999995000000000000005009999999999999999997) q25
                                            have q27 := Oom.fuse_cancel _ _ _ _ _ _ q26 q5 (Int.negSucc 499999999999999999499999999999999995000000000000005009) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q28 := Oom.fuse_both _ _ _ _ _ _ q27 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                            let q30 := Oom.V (shield 1000000000000000000 * c.dS)
                                            have q32 := fun (q29 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q3 (Oom.dot (Int.negSucc 0) q30 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.S_lower c)
                                              (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q30 q3 _ _ rfl) q29)
                                            have q33 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                            have q34 := Oom.fuse_left _ _ _ _ _ _ q33 q30 (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q35 := Oom.fuse_cancel _ _ _ _ _ _ q34 q3 (Int.ofNat 1) (Int.ofNat 1) rfl
                                            have q36 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                            have q37 := Oom.fuse_both _ _ _ _ _ _ q35 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                              (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q36
                                            have q38 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                                            have q39 := Oom.fuse_left _ _ _ _ _ _ q38 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                            have q40 := Oom.fuse_cancel _ _ _ _ _ _ q39 q30 (Int.ofNat 1) (Int.ofNat 1) rfl
                                            have q41 := Oom.fuse_both _ _ _ _ _ _ q40 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                              (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q36
                                            let q43 := Oom.V (shield 1000000000000000000 * c.R)
                                            have q45 := fun (q42 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) q43 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dS_lower c)
                                              (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q43 _ _ _ rfl) q42)
                                            let q47 := Oom.V (shield 1000000000000000000 * c.R0)
                                            have q49 := fun (q46 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) q47 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R_lower c)
                                              (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q47 _ _ _ rfl) q46)
                                            have q50 := Oom.fuse_cancel _ _ _ _ _ _ q2 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                            have q51 := Oom.fuse_both _ _ _ _ _ _ q50 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                            let q53 := Oom.V (shield 1000000000000000000 * c.M)
                                            have q55 := fun (q52 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) q53 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R0_lower c)
                                              (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q53 _ _ _ rfl) q52)
                                            have q56 := Oom.fuse_cancel _ _ _ _ _ _ q2 (Oom.V c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
                                            have q57 := Oom.fuse_both _ _ _ _ _ _ q56 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                            have q60 := fun (q58 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.M) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) =>
                                              Oom.Laws.V_le _ _ (Scale.M_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q58)
                                            have q61 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                                            have q62 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q61)
                                            have q63 := Oom.fuse_cancel _ _ _ _ _ _ q2 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                            have q64 := Oom.fuse_both _ _ _ _ _ _ q63 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                            have q65 := Oom.fuse_pos _ _ _ _ _ _ q64 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q62
                                            have q66 := Oom.fuse_left _ _ _ _ _ _ q33 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q67 := Oom.fuse_cancel _ _ _ _ _ _ q66 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                                            have q68 := Oom.fuse_both _ _ _ _ _ _ q67 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
                                            have q69 := Oom.fuse_neg _ _ _ _ _ _ q68 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q65
                                            have q70 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q60 q69)
                                            have q71 := Oom.fuse_pos _ _ _ _ _ _ q57 rfl rfl rfl true _ Oom.miss_zero q70
                                            have q72 := Oom.fuse_left _ _ _ _ _ _ q38 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                            have q73 := Oom.fuse_cancel _ _ _ _ _ _ q72 q53 (Int.ofNat 1) (Int.ofNat 1) rfl
                                            have q74 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000)
                                            have q75 := Oom.fuse_both _ _ _ _ _ _ q73 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) q74
                                            have q76 := Oom.fuse_neg _ _ _ _ _ _ q75 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q71
                                            have q77 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q53 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.M) Oom.dotZ)))) _
                                              (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q76
                                            have q78 := Oom.fuse_cancel _ _ _ _ _ _ q2 q53 (Int.negSucc 0) (Int.ofNat 1) rfl
                                            have q79 := Oom.fuse_both _ _ _ _ _ _ q78 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                            have q80 := Oom.fuse_pos _ _ _ _ _ _ q79 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q77)
                                            have q81 := Oom.fuse_left _ _ _ _ _ _ q33 q53 (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q82 := Oom.fuse_cancel _ _ _ _ _ _ q81 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                            have q83 := Oom.fuse_both _ _ _ _ _ _ q82 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q74
                                            have q84 := Oom.fuse_neg _ _ _ _ _ _ q83 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q80
                                            have q85 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q55 q84)
                                            have q86 := Oom.fuse_pos _ _ _ _ _ _ q51 rfl rfl rfl true _ Oom.miss_zero q85
                                            have q87 := Oom.fuse_left _ _ _ _ _ _ q38 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                            have q88 := Oom.fuse_cancel _ _ _ _ _ _ q87 q47 (Int.ofNat 1) (Int.ofNat 1) rfl
                                            have q89 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                            have q90 := Oom.fuse_both _ _ _ _ _ _ q88 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q89
                                            have q91 := Oom.fuse_neg _ _ _ _ _ _ q90 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q86
                                            have q92 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q47 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R0) Oom.dotZ)))) _
                                              (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q91
                                            have q93 := Oom.fuse_cancel _ _ _ _ _ _ q2 q47 (Int.negSucc 0) (Int.ofNat 1) rfl
                                            have q94 := Oom.fuse_both _ _ _ _ _ _ q93 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                              (Int.ofNat 0) rfl
                                            have q95 := Oom.fuse_pos _ _ _ _ _ _ q94 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q92)
                                            have q96 := Oom.fuse_left _ _ _ _ _ _ q33 q47 (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q97 := Oom.fuse_cancel _ _ _ _ _ _ q96 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) rfl
                                            have q98 := Oom.fuse_both _ _ _ _ _ _ q97 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                              (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q89
                                            have q99 := Oom.fuse_neg _ _ _ _ _ _ q98 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q95
                                            have q100 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q49 q99)
                                            have q101 := Oom.fuse_cancel _ _ _ _ _ _ q2 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
                                            have q102 := Oom.fuse_both _ _ _ _ _ _ q101 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                              (Int.ofNat 0) rfl
                                            have q103 := Oom.fuse_pos _ _ _ _ _ _ q102 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q100
                                            have q104 := Oom.fuse_left _ _ _ _ _ _ q38 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                            have q105 := Oom.fuse_cancel _ _ _ _ _ _ q104 q43 (Int.ofNat 1) (Int.ofNat 1) rfl
                                            have q106 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                            have q107 := Oom.fuse_both _ _ _ _ _ _ q105 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                              (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q106
                                            have q108 := Oom.fuse_neg _ _ _ _ _ _ q107 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q103
                                            have q109 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q43 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R) Oom.dotZ)))) _
                                              (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q108
                                            have q110 := Oom.fuse_cancel _ _ _ _ _ _ q2 q43 (Int.negSucc 0) (Int.ofNat 1) rfl
                                            have q111 := Oom.fuse_both _ _ _ _ _ _ q110 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                              (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                            have q112 := Oom.fuse_pos _ _ _ _ _ _ q111 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q109)
                                            have q113 := Oom.fuse_left _ _ _ _ _ _ q33 q43 (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q114 := Oom.fuse_cancel _ _ _ _ _ _ q113 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) rfl
                                            have q115 := Oom.fuse_both _ _ _ _ _ _ q114 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                              (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q106
                                            have q116 := Oom.fuse_neg _ _ _ _ _ _ q115 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q112
                                            have q117 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q45 q116)
                                            have q118 := Oom.fuse_cancel _ _ _ _ _ _ q2 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                                            have q119 := Oom.fuse_both _ _ _ _ _ _ q118 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                              (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                            have q120 := Oom.fuse_pos _ _ _ _ _ _ q119 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q117
                                            have q121 := Oom.fuse_neg _ _ _ _ _ _ q41 rfl rfl rfl false false q120
                                            have q122 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q30 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dS) Oom.dotZ)))) _
                                              (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q121
                                            have q123 := Oom.fuse_cancel _ _ _ _ _ _ q2 q30 (Int.negSucc 0) (Int.ofNat 1) rfl
                                            have q124 := Oom.fuse_both _ _ _ _ _ _ q123 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                              (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                            have q125 := Oom.fuse_pos _ _ _ _ _ _ q124 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q122)
                                            have q126 := Oom.fuse_neg _ _ _ _ _ _ q37 rfl rfl rfl false false q125
                                            have q127 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q32 q126)
                                            have q128 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 499999999999999999499999999999999995000000000000005009999999999999999998)
                                              (Int.ofNat 499999999999999999499999999999999995000000000000005009999999999999999998000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                            have q129 := Oom.fuse_cancel _ _ _ _ _ _ q128 q3 (Int.negSucc 499999999999999999499999999999999995000000000000005009999999999999999997) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q130 := @Eq.refl ℤ (Int.negSucc 499999999999999999499999999999999995000000000000005009999999999999999998000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                            have q131 := Oom.fuse_both _ _ _ _ _ _ q129 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q130
                                            have q132 := Oom.fuse_pos _ _ _ _ _ _ q131 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q127
                                            let q134 := Oom.V (shield 1000000000000000000 * c.S)
                                            have q136 := fun (q133 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q5 (Oom.dot (Int.negSucc 0) q134 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dp_lower c)
                                              (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q134 q5 _ _ rfl) q133)
                                            have q137 := Oom.fuse_right _ _ _ _ _ _ q33 q3 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                            have q138 := Oom.fuse_left _ _ _ _ _ _ q137 q134 (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q139 := Oom.fuse_cancel _ _ _ _ _ _ q138 q5 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q140 := Oom.fuse_both _ _ _ _ _ _ q139 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q141 := Oom.fuse_cancel _ _ _ _ _ _ q2 q3 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                            have q142 := Oom.fuse_cancel _ _ _ _ _ _ q141 q134 (Int.negSucc 0) (Int.ofNat 1) rfl
                                            have q143 := Oom.fuse_both _ _ _ _ _ _ q142 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q144 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q134 (Oom.dot (Int.negSucc 999999999999999999) q3 Oom.dotZ)))
                                              (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                            have q145 := Oom.fuse_pos _ _ _ _ _ _ q143 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q144
                                            have q146 := Oom.fuse_neg _ _ _ _ _ _ q140 rfl rfl rfl false false q145
                                            have q147 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q136 q146)
                                            have q148 := Oom.fuse_pos _ _ _ _ _ _ q28 rfl rfl rfl false _ q132 q147
                                            let q150 := Oom.V (shield 1000000000000000000 * c.dp)
                                            have q152 := fun (q149 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q7 (Oom.dot (Int.negSucc 0) q150 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dJ_lower c)
                                              (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q150 q7 _ _ rfl) q149)
                                            have q153 := Oom.fuse_right _ _ _ _ _ _ q33 q5 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                            have q154 := Oom.fuse_left _ _ _ _ _ _ q153 q150 (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q155 := Oom.fuse_cancel _ _ _ _ _ _ q154 q7 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q156 := Oom.fuse_both _ _ _ _ _ _ q155 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q157 := Oom.fuse_cancel _ _ _ _ _ _ q2 q5 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                            have q158 := Oom.fuse_cancel _ _ _ _ _ _ q157 q150 (Int.negSucc 0) (Int.ofNat 1) rfl
                                            have q159 := Oom.fuse_both _ _ _ _ _ _ q158 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q160 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q150 (Oom.dot (Int.negSucc 999999999999999999) q5 Oom.dotZ)))
                                              (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                            have q161 := Oom.fuse_pos _ _ _ _ _ _ q159 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q160
                                            have q162 := Oom.fuse_neg _ _ _ _ _ _ q156 rfl rfl rfl false false q161
                                            have q163 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q152 q162)
                                            have q164 := Oom.fuse_pos _ _ _ _ _ _ q23 rfl rfl rfl false _ q148 q163
                                            let q166 := Oom.V (shield 1000000000000000000 * c.dJ)
                                            have q168 := fun (q165 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q9 (Oom.dot (Int.negSucc 0) q166 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dT_lower c)
                                              (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q166 q9 _ _ rfl) q165)
                                            have q169 := Oom.fuse_right _ _ _ _ _ _ q33 q7 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                            have q170 := Oom.fuse_left _ _ _ _ _ _ q169 q166 (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q171 := Oom.fuse_cancel _ _ _ _ _ _ q170 q9 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q172 := Oom.fuse_both _ _ _ _ _ _ q171 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q173 := Oom.fuse_cancel _ _ _ _ _ _ q2 q7 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                            have q174 := Oom.fuse_cancel _ _ _ _ _ _ q173 q166 (Int.negSucc 0) (Int.ofNat 1) rfl
                                            have q175 := Oom.fuse_both _ _ _ _ _ _ q174 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q176 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q166 (Oom.dot (Int.negSucc 999999999999999999) q7 Oom.dotZ)))
                                              (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                            have q177 := Oom.fuse_pos _ _ _ _ _ _ q175 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q176
                                            have q178 := Oom.fuse_neg _ _ _ _ _ _ q172 rfl rfl rfl false false q177
                                            have q179 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q168 q178)
                                            have q180 := Oom.fuse_pos _ _ _ _ _ _ q18 rfl rfl rfl false _ q164 q179
                                            let q182 := Oom.L (Scale.pageCount c)
                                            have q185 := Oom.fuse_right _ _ _ _ _ _ q33 q3 (Int.ofNat 4) (Int.negSucc 3) rfl
                                            have q186 := Oom.fuse_right _ _ _ _ _ _ q185 q5 (Int.negSucc 10019) (Int.ofNat 10020) rfl
                                            have q187 := Oom.fuse_right _ _ _ _ _ _ q186 q7 (Int.ofNat 10) (Int.negSucc 9) rfl
                                            have q188 := Oom.fuse_right _ _ _ _ _ _ q187 q9 (Int.negSucc 999999999999999998) (Int.ofNat 999999999999999999) (@Eq.refl ℤ (Int.ofNat 999999999999999999))
                                            have q189 := Oom.fuse_left _ _ _ _ _ _ q188 q182 (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q190 := Oom.fuse_cancel _ _ _ _ _ _ q189 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                            have q191 := Oom.fuse_both _ _ _ _ _ _ q190 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                            have q192 := Oom.fuse_cancel _ _ _ _ _ _ q2 q3 (Int.negSucc 3) (Int.ofNat 4) rfl
                                            have q193 := Oom.fuse_cancel _ _ _ _ _ _ q192 q5 (Int.ofNat 10020) (Int.negSucc 10019) rfl
                                            have q194 := Oom.fuse_cancel _ _ _ _ _ _ q193 q7 (Int.negSucc 9) (Int.ofNat 10) rfl
                                            have q195 := Oom.fuse_cancel _ _ _ _ _ _ q194 q9 (Int.ofNat 999999999999999999) (Int.negSucc 999999999999999998) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q196 := Oom.fuse_cancel _ _ _ _ _ _ q195 q182 (Int.negSucc 0) (Int.ofNat 1) rfl
                                            have q197 := Oom.fuse_both _ _ _ _ _ _ q196 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                            let q199 := Oom.L (2 * c.k * (c.P / c.q / c.T))
                                            have q201 := fun (q198 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q182 (Oom.dot (Int.negSucc 0) q199 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)
                                              (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q199 q182 _ _ rfl) q198)
                                            let q203 := Oom.L (c.P / c.q / c.T)
                                            let q204 := Oom.L (2 * c.k)
                                            let q205 := Oom.dot (Int.negSucc 0) q204 Oom.dotZ
                                            have q209 := fun (q202 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q199 (Oom.dot (Int.negSucc 0) q203 q205)))) (q206 : Oom.Miss false (Oom.dot
                                              (Int.negSucc 0) Oom.dotU q205)) (q207 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q203 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _
                                              (@Oom.Order.ins _ q199 _ _ _ (@Oom.Order.step _ _ q204 q203 _ q205 rfl) rfl) q202) q206 q207
                                            have q210 := Oom.fuse_left _ _ _ _ _ _ q188 q204 (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q211 := Oom.fuse_left _ _ _ _ _ _ q210 q203 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                            have q212 := Oom.fuse_cancel _ _ _ _ _ _ q211 q199 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q213 := Oom.fuse_both _ _ _ _ _ _ q212 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                            let q215 := Oom.L c.k
                                            have q219 := fun (q214 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q204 (Oom.dot (Int.negSucc 0) q215 (Oom.dot (Int.negSucc 0) (Oom.L 2) Oom.dotZ)))))
                                              (q216 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 2) Oom.dotZ))) (q217 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                              (Int.negSucc 0) q215 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q204 _ _ _ (@Oom.Order.step _ _ _ q215 _ _ rfl) rfl) q214) q216 q217
                                            have q220 := Oom.fuse_left _ _ _ _ _ _ q33 (Oom.L 2) (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q221 := Oom.fuse_left _ _ _ _ _ _ q220 q215 (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q222 := Oom.fuse_cancel _ _ _ _ _ _ q221 q204 (Int.ofNat 1) (Int.ofNat 1) rfl
                                            have q223 := Oom.fuse_both _ _ _ _ _ _ q222 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                            have q226 := fun (q224 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q215 (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Scale.k_lower c)
                                              (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q215 _ _ rfl) q224)
                                            have q227 := Oom.fuse_left _ _ _ _ _ _ q33 (Oom.L 1) (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q228 := Oom.fuse_cancel _ _ _ _ _ _ q227 q215 (Int.ofNat 1) (Int.ofNat 1) rfl
                                            have q229 := Oom.fuse_both _ _ _ _ _ _ q228 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                            have q230 := Oom.fuse_cancel _ _ _ _ _ _ q2 (Oom.L 1) (Int.negSucc 0) (Int.ofNat 1) rfl
                                            have q231 := Oom.fuse_both _ _ _ _ _ _ q230 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                            have q232 := Oom.fuse_pos _ _ _ _ _ _ q231 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 1 rfl 0 (@Eq.refl Bool true)))
                                            have q233 := Oom.fuse_neg _ _ _ _ _ _ q229 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q232
                                            have q234 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q226 q233)
                                            have q235 := Oom.fuse_left _ _ _ _ _ _ q2 (Oom.L 2) (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q236 := Oom.fuse_cancel _ _ _ _ _ _ q235 q215 (Int.negSucc 0) (Int.ofNat 1) rfl
                                            have q237 := Oom.fuse_both _ _ _ _ _ _ q236 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                                            have q238 := Oom.fuse_cancel _ _ _ _ _ _ q2 (Oom.L 2) (Int.negSucc 0) (Int.ofNat 1) rfl
                                            have q239 := Oom.fuse_both _ _ _ _ _ _ q238 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                            have q240 := Oom.fuse_pos _ _ _ _ _ _ q239 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 2 rfl 1 (@Eq.refl Bool true)))
                                            have q241 := Oom.fuse_pos _ _ _ _ _ _ q237 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q240 q234
                                            have q242 := Oom.fuse_neg _ _ _ _ _ _ q223 rfl rfl rfl false false q241
                                            have q243 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2)
                                            have q244 := Oom.fuse_cancel _ _ _ _ _ _ q243 (Oom.L 2) (Int.negSucc 0) (Int.ofNat 1) rfl
                                            have q245 := Oom.fuse_both _ _ _ _ _ _ q244 Oom.dotU (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q246 := Oom.fuse_pos _ _ _ _ _ _ q245 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 2 rfl 1 (@Eq.refl Bool true)))
                                            let q247 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 1) q204 Oom.dotZ)
                                            have q248 := Oom.FM.Forward.constImp (Oom.Miss false q247) _ q246
                                            have q249 := Oom.fuse_cancel _ _ _ _ _ _ q2 q215 (Int.negSucc 0) (Int.ofNat 1) rfl
                                            have q250 := Oom.fuse_both _ _ _ _ _ _ q249 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                            have q251 := Oom.fuse_pos _ _ _ _ _ _ q250 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q234
                                            have q252 := Oom.FM.Forward.constImp (Oom.Miss false q247) _ q251
                                            have q253 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q219 q242 q248 q252)
                                            have q254 := Oom.fuse_cancel _ _ _ _ _ _ q2 q204 (Int.negSucc 0) (Int.ofNat 1) rfl
                                            have q255 := Oom.fuse_both _ _ _ _ _ _ q254 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                            have q256 := Oom.fuse_pos _ _ _ _ _ _ q255 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q253
                                            have q257 := Oom.binary_num _ _ (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true)
                                            have q258 := Oom.binary_eq _ _ (Scale.p_eq c) (Binary.pow c.dp q257)
                                            have q259 := Oom.binary_eq _ _ (Scale.h_eq c) (Binary.pow (shield 10000) q258)
                                            have q260 := Oom.binary_eq _ _ (Scale.s_eq c) (Binary.pow c.S q257)
                                            have q261 := Binary.div (Binary.mul (Binary.pow c.h q257) q259) (Binary.pow 4 q260)
                                            have q262 := Oom.binary_eq _ _ (Scale.H_eq c) (Binary.pow c.dH q257)
                                            have q263 := Oom.binary_eq _ _ (Scale.q_eq c) (Binary.div q262 (Binary.pow 20 q258))
                                            have q264 := Binary.div (Oom.binary_eq _ _ (Scale.P_eq c) q261) q263
                                            have q265 := Oom.binary_eq _ _ (Scale.T_eq c) (Binary.pow c.dT q257)
                                            let q266 := Oom.L c.T
                                            have q267 := Oom.fuse_left _ _ _ _ _ _ q188 q266 (Int.ofNat 1) (Int.ofNat 1) rfl
                                            let q268 := Oom.L (c.P / c.q)
                                            have q269 := Oom.fuse_left _ _ _ _ _ _ q267 q268 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                            have q270 := Oom.fuse_cancel _ _ _ _ _ _ q269 q203 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q271 := Oom.fuse_both _ _ _ _ _ _ q270 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q272 := Oom.fuse_both _ _ _ _ _ _ q194 q9 (Int.ofNat 999999999999999999) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                            have q273 := Oom.fuse_left _ _ _ _ _ _ q272 q266 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                            have q274 := Oom.fuse_cancel _ _ _ _ _ _ q273 q268 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q275 := Oom.fuse_both _ _ _ _ _ _ q274 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q276 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.T_eq c))
                                            have q277 := Oom.fuse_right _ _ _ _ _ _ q33 q9 (Int.ofNat 1) (Int.negSucc 0) rfl
                                            let q278 := Oom.L (2 ^ c.dT)
                                            have q279 := Oom.fuse_left _ _ _ _ _ _ q277 q278 (Int.ofNat 1) (Int.ofNat 1) rfl
                                            have q280 := Oom.fuse_cancel _ _ _ _ _ _ q279 q266 (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q281 := Oom.fuse_both _ _ _ _ _ _ q280 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q282 := Oom.fuse_cancel _ _ _ _ _ _ q2 q9 (Int.negSucc 0) (Int.ofNat 1) rfl
                                            have q283 := Oom.fuse_cancel _ _ _ _ _ _ q282 q278 (Int.ofNat 1) (Int.negSucc 0) rfl
                                            have q284 := Oom.fuse_both _ _ _ _ _ _ q283 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                            have q285 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q278 (Oom.dot (Int.ofNat 1) q9 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dT)))
                                            have q286 := Oom.fuse_pos _ _ _ _ _ _ q284 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q285
                                            have q287 := Oom.fuse_neg _ _ _ _ _ _ q281 rfl rfl rfl false false q286
                                            have q288 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q266 (Oom.dot (Int.ofNat 1) q278 Oom.dotZ)))) _ q276 q287
                                            have q289 := Oom.fuse_cancel _ _ _ _ _ _ q282 q266 (Int.ofNat 1) (Int.negSucc 0) rfl
                                            have q290 := Oom.fuse_both _ _ _ _ _ _ q289 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                            have q291 := Oom.fuse_pos _ _ _ _ _ _ q290 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q288)
                                            have q292 := Oom.Laws.L_div_exact _ _ _ rfl (Oom.binary_eq _ _ (Scale.P_eq c) q261) q263
                                            have q293 := Oom.fuse_right _ _ _ _ _ _ q187 q9 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                            let q294 := Oom.L c.q
                                            have q295 := Oom.fuse_left _ _ _ _ _ _ q293 q294 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                            have q296 := Oom.fuse_left _ _ _ _ _ _ q295 (Oom.L c.P) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                            have q297 := Oom.fuse_cancel _ _ _ _ _ _ q296 q268 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q298 := Oom.fuse_both _ _ _ _ _ _ q297 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                            have q299 := Oom.fuse_both _ _ _ _ _ _ q192 q5 (Int.ofNat 10020) (Int.negSucc 9999) (Int.ofNat 20) rfl
                                            have q300 := Oom.fuse_left _ _ _ _ _ _ q299 q7 (Int.negSucc 9) (Int.negSucc 9) rfl
                                            have q301 := Oom.fuse_cancel _ _ _ _ _ _ q300 q9 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q302 := Oom.fuse_left _ _ _ _ _ _ q301 q294 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                            have q303 := Oom.fuse_cancel _ _ _ _ _ _ q302 (Oom.L c.P) (Int.negSucc 0) (Int.ofNat 1) rfl
                                            have q304 := Oom.fuse_both _ _ _ _ _ _ q303 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                            have q305 := Oom.fuse_cancel _ _ _ _ _ _ q2 q5 (Int.ofNat 20) (Int.negSucc 19) rfl
                                            have q306 := Oom.fuse_cancel _ _ _ _ _ _ q305 q7 (Int.negSucc 9) (Int.ofNat 10) rfl
                                            have q307 := Oom.fuse_cancel _ _ _ _ _ _ q306 q294 (Int.ofNat 1) (Int.negSucc 0) rfl
                                            have q308 := Oom.fuse_both _ _ _ _ _ _ q307 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q309 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.q_eq c))
                                            have q310 := Oom.fuse_right _ _ _ _ _ _ q33 q5 (Int.negSucc 19) (Int.ofNat 20) rfl
                                            have q311 := Oom.fuse_right _ _ _ _ _ _ q310 q7 (Int.ofNat 10) (Int.negSucc 9) rfl
                                            let q312 := c.p ^ 20
                                            let q313 := Oom.L (c.H / q312)
                                            have q314 := Oom.fuse_left _ _ _ _ _ _ q311 q313 (Int.ofNat 1) (Int.ofNat 1) rfl
                                            have q315 := Oom.fuse_cancel _ _ _ _ _ _ q314 q294 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q316 := Oom.fuse_both _ _ _ _ _ _ q315 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                            let q318 := Oom.L q312
                                            let q319 := Oom.L c.H
                                            let q321 := Oom.dot (Int.negSucc 0) q313 Oom.dotZ
                                            have q322 := Oom.Laws.L_div_up _ _ _ (@Eq.refl ℕ (c.H / q312))
                                            have q324 := fun (q317 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q313 (Oom.dot (Int.negSucc 0) q318 (Oom.dot (Int.ofNat 1) q319 Oom.dotZ))))) (q320 : Oom.Miss false
                                              (Oom.dot (Int.negSucc 0) Oom.dotU q321)) => And.left q322 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q313 _ _ _ (@Oom.Order.step _ _ q319 q318 _ _ rfl) rfl) q317) q320
                                            have q325 := Oom.fuse_left _ _ _ _ _ _ q311 q319 (Int.ofNat 1) (Int.ofNat 1) rfl
                                            have q326 := Oom.fuse_left _ _ _ _ _ _ q325 q318 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                            have q327 := Oom.fuse_cancel _ _ _ _ _ _ q326 q313 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q328 := Oom.fuse_both _ _ _ _ _ _ q327 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q329 := Oom.fuse_left _ _ _ _ _ _ q305 q7 (Int.negSucc 9) (Int.negSucc 9) rfl
                                            have q330 := Oom.fuse_left _ _ _ _ _ _ q329 q319 (Int.ofNat 1) (Int.ofNat 1) rfl
                                            have q331 := Oom.fuse_cancel _ _ _ _ _ _ q330 q318 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q332 := Oom.fuse_both _ _ _ _ _ _ q331 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q333 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.H_eq c))
                                            have q334 := Oom.fuse_right _ _ _ _ _ _ q33 q7 (Int.ofNat 10) (Int.negSucc 9) rfl
                                            let q335 := Oom.L (2 ^ c.dH)
                                            have q336 := Oom.fuse_left _ _ _ _ _ _ q334 q335 (Int.ofNat 1) (Int.ofNat 1) rfl
                                            have q337 := Oom.fuse_cancel _ _ _ _ _ _ q336 q319 (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q338 := Oom.fuse_both _ _ _ _ _ _ q337 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q339 := Oom.Laws.V_le _ _ (Oom.eq_le _ _ (Scale.dH_eq c))
                                            have q340 := Oom.fuse_cancel _ _ _ _ _ _ q2 q7 (Int.negSucc 9) (Int.ofNat 10) rfl
                                            let q341 := Oom.V (10 * c.dJ)
                                            have q342 := Oom.fuse_cancel _ _ _ _ _ _ q340 q341 (Int.ofNat 1) (Int.negSucc 0) rfl
                                            have q343 := Oom.fuse_both _ _ _ _ _ _ q342 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                            have q344 := Oom.Laws.V_mul_l_up _ _ _ (@Eq.refl ℕ (10 * c.dJ)) _ (@Eq.refl ℕ 10)
                                            have q345 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q341 (Oom.dot (Int.ofNat 10) q7 Oom.dotZ))) q344
                                            have q346 := Oom.fuse_pos _ _ _ _ _ _ q343 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q345
                                            have q347 := Oom.fuse_left _ _ _ _ _ _ q334 q341 (Int.ofNat 1) (Int.ofNat 1) rfl
                                            let q348 := Oom.V c.dH
                                            have q349 := Oom.fuse_cancel _ _ _ _ _ _ q347 q348 (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q350 := Oom.fuse_both _ _ _ _ _ _ q349 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q351 := Oom.fuse_neg _ _ _ _ _ _ q350 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q346
                                            have q352 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q348 (Oom.dot (Int.ofNat 1) q341 Oom.dotZ)))) _ q339 q351
                                            have q353 := Oom.fuse_cancel _ _ _ _ _ _ q340 q348 (Int.ofNat 1) (Int.negSucc 0) rfl
                                            have q354 := Oom.fuse_both _ _ _ _ _ _ q353 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                            have q355 := Oom.fuse_pos _ _ _ _ _ _ q354 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q352)
                                            have q356 := Oom.fuse_left _ _ _ _ _ _ q334 q348 (Int.ofNat 1) (Int.ofNat 1) rfl
                                            have q357 := Oom.fuse_cancel _ _ _ _ _ _ q356 q335 (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q358 := Oom.fuse_both _ _ _ _ _ _ q357 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q359 := Oom.fuse_neg _ _ _ _ _ _ q358 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q355
                                            have q360 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q335 (Oom.dot (Int.ofNat 1) q348 Oom.dotZ)))) _ (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ
                                              (2 ^ c.dH))) q359
                                            have q361 := Oom.fuse_cancel _ _ _ _ _ _ q340 q335 (Int.ofNat 1) (Int.negSucc 0) rfl
                                            have q362 := Oom.fuse_both _ _ _ _ _ _ q361 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                            have q363 := Oom.fuse_pos _ _ _ _ _ _ q362 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q360)
                                            have q364 := Oom.fuse_neg _ _ _ _ _ _ q338 rfl rfl rfl false false q363
                                            have q365 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q319 (Oom.dot (Int.ofNat 1) q335 Oom.dotZ)))) _ q333 q364
                                            have q366 := Oom.fuse_cancel _ _ _ _ _ _ q340 q319 (Int.ofNat 1) (Int.negSucc 0) rfl
                                            have q367 := Oom.fuse_both _ _ _ _ _ _ q366 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                            have q368 := Oom.fuse_pos _ _ _ _ _ _ q367 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q365)
                                            have q369 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ q312) _ (@Eq.refl ℕ 20) (@Eq.refl Bool true)
                                            have q370 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 20)
                                            have q371 := Oom.fuse_right _ _ _ _ _ _ q370 q5 (Int.negSucc 19) (Int.ofNat 1) rfl
                                            let q372 := Oom.L c.p
                                            have q373 := Oom.fuse_left _ _ _ _ _ _ q371 q372 (Int.negSucc 19) (Int.negSucc 0) rfl
                                            have q374 := Oom.fuse_cancel _ _ _ _ _ _ q373 q318 (Int.ofNat 1) (Int.ofNat 1) rfl
                                            have q375 := Oom.fuse_both _ _ _ _ _ _ q374 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                            let q377 := Oom.L (2 ^ c.dp)
                                            have q379 := fun (q376 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q372 (Oom.dot (Int.negSucc 0) q377 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                                              (Oom.eq_bwd _ _ (Scale.p_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q377 q372 _ _ rfl) q376)
                                            have q380 := Oom.fuse_right _ _ _ _ _ _ q33 q5 (Int.negSucc 0) (Int.ofNat 1) rfl
                                            have q381 := Oom.fuse_left _ _ _ _ _ _ q380 q377 (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q382 := Oom.fuse_cancel _ _ _ _ _ _ q381 q372 (Int.ofNat 1) (Int.ofNat 1) rfl
                                            have q383 := Oom.fuse_both _ _ _ _ _ _ q382 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q384 := Oom.fuse_cancel _ _ _ _ _ _ q2 q5 (Int.ofNat 1) (Int.negSucc 0) rfl
                                            have q385 := Oom.fuse_cancel _ _ _ _ _ _ q384 q377 (Int.negSucc 0) (Int.ofNat 1) rfl
                                            have q386 := Oom.fuse_both _ _ _ _ _ _ q385 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                            have q387 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q377 (Oom.dot (Int.negSucc 0) q5 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dp)))
                                            have q388 := Oom.fuse_pos _ _ _ _ _ _ q386 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q387
                                            have q389 := Oom.fuse_neg _ _ _ _ _ _ q383 rfl rfl rfl false false q388
                                            have q390 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q379 q389)
                                            have q391 := Oom.fuse_cancel _ _ _ _ _ _ q384 q372 (Int.negSucc 0) (Int.ofNat 1) rfl
                                            have q392 := Oom.fuse_both _ _ _ _ _ _ q391 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                            have q393 := Oom.fuse_pos _ _ _ _ _ _ q392 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q390
                                            have q394 := Oom.fuse_neg _ _ _ _ _ _ q375 rfl rfl rfl false false q393
                                            have q395 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q318 (Oom.dot (Int.negSucc 19) q372 Oom.dotZ)))) _ q369 q394
                                            have q396 := Oom.fuse_pos _ _ _ _ _ _ q332 rfl rfl rfl true _ q368 (Oom.FM.Forward.toHolds _ _ q395)
                                            have q397 := Oom.fuse_neg _ _ _ _ _ _ q328 rfl rfl rfl false false q396
                                            have q398 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10) (Int.ofNat 1)
                                            have q399 := Oom.fuse_both _ _ _ _ _ _ q398 q5 (Int.ofNat 20) (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999979) rfl
                                            have q400 := Oom.fuse_cancel _ _ _ _ _ _ q399 q7 (Int.negSucc 9) (Int.ofNat 1) rfl
                                            have q401 := Oom.fuse_both _ _ _ _ _ _ q400 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                            have q402 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9999999999999999980) (Int.ofNat 1)
                                            have q403 := Oom.fuse_right _ _ _ _ _ _ q402 q3 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999979999999999999999999) rfl
                                            have q404 := Oom.fuse_cancel _ _ _ _ _ _ q403 q5 (Int.negSucc 9999999999999999979) (Int.ofNat 1) rfl
                                            have q405 := Oom.fuse_both _ _ _ _ _ _ q404 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                            have q406 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9999999999999999980000000000000000000)
                                              (Int.ofNat 9999999999999999980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                            have q407 := Oom.fuse_cancel _ _ _ _ _ _ q406 q3 (Int.negSucc 9999999999999999979999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q408 := @Eq.refl ℤ (Int.negSucc 9999999999999999980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                            have q409 := Oom.fuse_both _ _ _ _ _ _ q407 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q408
                                            have q410 := Oom.fuse_pos _ _ _ _ _ _ q409 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q127
                                            have q411 := Oom.fuse_pos _ _ _ _ _ _ q405 rfl rfl rfl true _ q410 q147
                                            have q412 := Oom.fuse_pos _ _ _ _ _ _ q401 rfl rfl rfl true _ q411 q163
                                            have q413 := Oom.fuse_cancel _ _ _ _ _ _ q311 q313 (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q414 := Oom.fuse_both _ _ _ _ _ _ q413 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                            have q415 := Oom.fuse_neg _ _ _ _ _ _ q414 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q412
                                            have q416 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q324 q397 q415)
                                            have q417 := Oom.fuse_cancel _ _ _ _ _ _ q306 q313 (Int.ofNat 1) (Int.negSucc 0) rfl
                                            have q418 := Oom.fuse_both _ _ _ _ _ _ q417 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q419 := Oom.fuse_pos _ _ _ _ _ _ q418 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q416
                                            have q420 := Oom.fuse_neg _ _ _ _ _ _ q316 rfl rfl rfl false false q419
                                            have q421 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q294 (Oom.dot (Int.ofNat 1) q313 Oom.dotZ)))) _ q309 q420
                                            have q422 := Oom.fuse_pos _ _ _ _ _ _ q308 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q421)
                                            let q424 := 2 ^ c.h
                                            let q425 := Oom.L (q424 * c.h / c.s ^ 4)
                                            have q427 := fun (q423 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.P) (Oom.dot (Int.negSucc 0) q425 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _
                                              (@Oom.eq_bwd _ _ (Scale.P_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q425 _ _ _ rfl) q423)
                                            have q428 := Oom.fuse_right _ _ _ _ _ _ q185 q5 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                                            have q429 := Oom.fuse_right _ _ _ _ _ _ q428 q9 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                            have q430 := Oom.fuse_left _ _ _ _ _ _ q429 q425 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                            have q431 := Oom.fuse_cancel _ _ _ _ _ _ q430 (Oom.L c.P) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q432 := Oom.fuse_both _ _ _ _ _ _ q431 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                            have q433 := Oom.fuse_cancel _ _ _ _ _ _ q192 q5 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                                            have q434 := Oom.fuse_cancel _ _ _ _ _ _ q433 q9 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                            have q435 := Oom.fuse_cancel _ _ _ _ _ _ q434 q425 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q436 := Oom.fuse_both _ _ _ _ _ _ q435 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                            let q437 := Oom.L (c.s ^ 4)
                                            have q438 := Oom.fuse_left _ _ _ _ _ _ q429 q437 (Int.ofNat 1) (Int.ofNat 1) rfl
                                            let q439 := Oom.L (q424 * c.h)
                                            have q440 := Oom.fuse_left _ _ _ _ _ _ q438 q439 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                            have q441 := Oom.fuse_cancel _ _ _ _ _ _ q440 q425 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q442 := Oom.fuse_both _ _ _ _ _ _ q441 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q443 := Oom.fuse_left _ _ _ _ _ _ q2 q3 (Int.negSucc 3) (Int.negSucc 3) rfl
                                            have q444 := Oom.fuse_cancel _ _ _ _ _ _ q443 q5 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                                            have q445 := Oom.fuse_cancel _ _ _ _ _ _ q444 q9 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                            have q446 := Oom.fuse_left _ _ _ _ _ _ q445 q437 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                            have q447 := Oom.fuse_cancel _ _ _ _ _ _ q446 q439 (Int.negSucc 0) (Int.ofNat 1) rfl
                                            have q448 := Oom.fuse_both _ _ _ _ _ _ q447 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                            have q449 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.s ^ 4)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
                                            have q450 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 4)
                                            have q451 := Oom.fuse_right _ _ _ _ _ _ q450 q3 (Int.ofNat 4) (Int.negSucc 0) rfl
                                            let q452 := Oom.L c.s
                                            have q453 := Oom.fuse_left _ _ _ _ _ _ q451 q452 (Int.ofNat 4) (Int.ofNat 1) rfl
                                            have q454 := Oom.fuse_cancel _ _ _ _ _ _ q453 q437 (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q455 := Oom.fuse_both _ _ _ _ _ _ q454 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                            have q456 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.s_eq c))
                                            have q457 := Oom.fuse_right _ _ _ _ _ _ q33 q3 (Int.ofNat 1) (Int.negSucc 0) rfl
                                            let q458 := Oom.L (2 ^ c.S)
                                            have q459 := Oom.fuse_left _ _ _ _ _ _ q457 q458 (Int.ofNat 1) (Int.ofNat 1) rfl
                                            have q460 := Oom.fuse_cancel _ _ _ _ _ _ q459 q452 (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q461 := Oom.fuse_both _ _ _ _ _ _ q460 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q462 := Oom.fuse_cancel _ _ _ _ _ _ q2 q3 (Int.negSucc 0) (Int.ofNat 1) rfl
                                            have q463 := Oom.fuse_cancel _ _ _ _ _ _ q462 q458 (Int.ofNat 1) (Int.negSucc 0) rfl
                                            have q464 := Oom.fuse_both _ _ _ _ _ _ q463 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                            have q465 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q458 (Oom.dot (Int.ofNat 1) q3 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.S)))
                                            have q466 := Oom.fuse_pos _ _ _ _ _ _ q464 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q465
                                            have q467 := Oom.fuse_neg _ _ _ _ _ _ q461 rfl rfl rfl false false q466
                                            have q468 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q452 (Oom.dot (Int.ofNat 1) q458 Oom.dotZ)))) _ q456 q467
                                            have q469 := Oom.fuse_cancel _ _ _ _ _ _ q462 q452 (Int.ofNat 1) (Int.negSucc 0) rfl
                                            have q470 := Oom.fuse_both _ _ _ _ _ _ q469 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                            have q471 := Oom.fuse_pos _ _ _ _ _ _ q470 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q468)
                                            have q472 := Oom.fuse_neg _ _ _ _ _ _ q455 rfl rfl rfl false false q471
                                            have q473 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                            have q474 := Oom.fuse_cancel _ _ _ _ _ _ q473 q3 (Int.negSucc 3) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q475 := @Eq.refl ℤ (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                            have q476 := Oom.fuse_both _ _ _ _ _ _ q474 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q475
                                            have q477 := Oom.fuse_pos _ _ _ _ _ _ q476 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q127
                                            have q478 := Oom.fuse_cancel _ _ _ _ _ _ q185 q437 (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q479 := Oom.fuse_both _ _ _ _ _ _ q478 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                            have q480 := Oom.fuse_neg _ _ _ _ _ _ q479 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q477
                                            let q481 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q437 Oom.dotZ)
                                            have q482 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q437 (Oom.dot (Int.ofNat 4) q452 Oom.dotZ)))) (Oom.Miss false q481) _ q449 q472 q480
                                            have q483 := Oom.fuse_cancel _ _ _ _ _ _ q192 q437 (Int.ofNat 1) (Int.negSucc 0) rfl
                                            have q484 := Oom.fuse_both _ _ _ _ _ _ q483 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                            have q485 := Oom.fuse_pos _ _ _ _ _ _ q484 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q482)
                                            let q487 := Oom.L c.h
                                            let q488 := Oom.L q424
                                            let q489 := Oom.dot (Int.negSucc 0) q488 Oom.dotZ
                                            have q493 := fun (q486 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q439 (Oom.dot (Int.negSucc 0) q487 q489)))) (q490 : Oom.Miss false (Oom.dot
                                              (Int.negSucc 0) Oom.dotU q489)) (q491 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q487 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _
                                              (@Oom.Order.ins _ q439 _ _ _ (@Oom.Order.step _ _ q488 q487 _ q489 rfl) rfl) q486) q490 q491
                                            have q494 := Oom.fuse_right _ _ _ _ _ _ q33 q5 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                                            have q495 := Oom.fuse_right _ _ _ _ _ _ q494 q9 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                            have q496 := Oom.fuse_left _ _ _ _ _ _ q495 q488 (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q497 := Oom.fuse_left _ _ _ _ _ _ q496 q487 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                            have q498 := Oom.fuse_cancel _ _ _ _ _ _ q497 q439 (Int.ofNat 1) (Int.ofNat 1) rfl
                                            have q499 := Oom.fuse_both _ _ _ _ _ _ q498 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                            have q500 := Oom.fuse_cancel _ _ _ _ _ _ q2 q5 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                                            have q501 := Oom.fuse_left _ _ _ _ _ _ q500 q9 (Int.ofNat 1000000000000000000) (Int.ofNat 1000000000000000000) rfl
                                            have q502 := Oom.fuse_left _ _ _ _ _ _ q501 q488 (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q503 := Oom.fuse_cancel _ _ _ _ _ _ q502 q487 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q504 := Oom.fuse_both _ _ _ _ _ _ q503 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                            have q505 := Oom.fuse_right _ _ _ _ _ _ q33 q9 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                            have q506 := Oom.fuse_left _ _ _ _ _ _ q505 (Oom.V c.h) (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q507 := Oom.fuse_cancel _ _ _ _ _ _ q506 q488 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q508 := Oom.fuse_both _ _ _ _ _ _ q507 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                            let q510 := Oom.V (shield 1000000000000000000 * c.dT)
                                            have q512 := fun (q509 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.h) (Oom.dot (Int.negSucc 0) q510 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.h_lower c)
                                              (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q510 _ _ _ rfl) q509)
                                            have q513 := Oom.fuse_cancel _ _ _ _ _ _ q2 q9 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                            have q514 := Oom.fuse_cancel _ _ _ _ _ _ q513 q510 (Int.negSucc 0) (Int.ofNat 1) rfl
                                            have q515 := Oom.fuse_both _ _ _ _ _ _ q514 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q516 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q510 (Oom.dot (Int.negSucc 999999999999999999) q9 Oom.dotZ)))
                                              (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                            have q517 := Oom.fuse_pos _ _ _ _ _ _ q515 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q516
                                            have q518 := Oom.fuse_left _ _ _ _ _ _ q505 q510 (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q519 := Oom.fuse_cancel _ _ _ _ _ _ q518 (Oom.V c.h) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q520 := Oom.fuse_both _ _ _ _ _ _ q519 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q521 := Oom.fuse_neg _ _ _ _ _ _ q520 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q517
                                            have q522 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q512 q521)
                                            have q523 := Oom.fuse_cancel _ _ _ _ _ _ q513 (Oom.V c.h) (Int.negSucc 0) (Int.ofNat 1) rfl
                                            have q524 := Oom.fuse_both _ _ _ _ _ _ q523 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q525 := Oom.fuse_pos _ _ _ _ _ _ q524 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q522
                                            have q526 := Oom.fuse_neg _ _ _ _ _ _ q508 rfl rfl rfl false false q525
                                            have q527 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q488 (Oom.dot (Int.negSucc 0) (Oom.V c.h) Oom.dotZ)))) _ (Oom.Laws.L_powTwo_lo _ _
                                              (@Eq.refl ℕ q424)) q526
                                            have q528 := Oom.fuse_cancel _ _ _ _ _ _ q513 q488 (Int.negSucc 0) (Int.ofNat 1) rfl
                                            have q529 := Oom.fuse_both _ _ _ _ _ _ q528 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q530 := Oom.fuse_pos _ _ _ _ _ _ q529 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q527)
                                            let q532 := Oom.L (c.p ^ shield 10000)
                                            have q534 := fun (q531 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q487 (Oom.dot (Int.negSucc 0) q532 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                                              (Oom.eq_bwd _ _ (Scale.h_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q532 q487 _ _ rfl) q531)
                                            have q535 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.p ^ shield 10000)) _ (shield_eq 10000) (@Eq.refl Bool true)
                                            have q536 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 10000)
                                            have q537 := Oom.fuse_right _ _ _ _ _ _ q536 q5 (Int.negSucc 9999) (Int.ofNat 1) rfl
                                            have q538 := Oom.fuse_left _ _ _ _ _ _ q537 q372 (Int.negSucc 9999) (Int.negSucc 0) rfl
                                            have q539 := Oom.fuse_cancel _ _ _ _ _ _ q538 q532 (Int.ofNat 1) (Int.ofNat 1) rfl
                                            have q540 := Oom.fuse_both _ _ _ _ _ _ q539 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                            have q541 := Oom.fuse_neg _ _ _ _ _ _ q540 rfl rfl rfl false false q393
                                            have q542 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q532 (Oom.dot (Int.negSucc 9999) q372 Oom.dotZ)))) _ q535 q541
                                            have q543 := Oom.fuse_cancel _ _ _ _ _ _ q500 q532 (Int.negSucc 0) (Int.ofNat 1) rfl
                                            have q544 := Oom.fuse_both _ _ _ _ _ _ q543 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                            have q545 := Oom.fuse_pos _ _ _ _ _ _ q544 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q542)
                                            have q546 := Oom.fuse_left _ _ _ _ _ _ q494 q532 (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q547 := Oom.fuse_cancel _ _ _ _ _ _ q546 q487 (Int.ofNat 1) (Int.ofNat 1) rfl
                                            have q548 := Oom.fuse_both _ _ _ _ _ _ q547 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q549 := Oom.fuse_neg _ _ _ _ _ _ q548 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q545
                                            have q550 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q534 q549)
                                            have q551 := Oom.fuse_pos _ _ _ _ _ _ q504 rfl rfl rfl true _ q530 q550
                                            have q552 := Oom.fuse_neg _ _ _ _ _ _ q499 rfl rfl rfl false false q551
                                            have q553 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000) (Int.ofNat 1)
                                            have q554 := Oom.fuse_right _ _ _ _ _ _ q553 q7 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
                                            have q555 := Oom.fuse_cancel _ _ _ _ _ _ q554 q9 (Int.negSucc 999999999999999999) (Int.ofNat 1) rfl
                                            have q556 := Oom.fuse_both _ _ _ _ _ _ q555 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                            have q557 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000) (Int.ofNat 1)
                                            have q558 := Oom.fuse_right _ _ _ _ _ _ q557 q5 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                                            have q559 := Oom.fuse_cancel _ _ _ _ _ _ q558 q7 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q560 := Oom.fuse_both _ _ _ _ _ _ q559 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                            have q561 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                                            have q562 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                            have q563 := Oom.fuse_right _ _ _ _ _ _ q561 q3 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) q562
                                            have q564 := Oom.fuse_cancel _ _ _ _ _ _ q563 q5 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q565 := Oom.fuse_both _ _ _ _ _ _ q564 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                            have q566 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                              (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                            have q567 := Oom.fuse_cancel _ _ _ _ _ _ q566 q3 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q568 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                            have q569 := Oom.fuse_both _ _ _ _ _ _ q567 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q568
                                            have q570 := Oom.fuse_pos _ _ _ _ _ _ q569 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q127
                                            have q571 := Oom.fuse_pos _ _ _ _ _ _ q565 rfl rfl rfl false _ q570 q147
                                            have q572 := Oom.fuse_pos _ _ _ _ _ _ q560 rfl rfl rfl false _ q571 q163
                                            have q573 := Oom.fuse_pos _ _ _ _ _ _ q556 rfl rfl rfl false _ q572 q179
                                            have q574 := Oom.fuse_right _ _ _ _ _ _ q2 q9 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                                            have q575 := Oom.fuse_cancel _ _ _ _ _ _ q574 q488 (Int.negSucc 0) (Int.ofNat 1) rfl
                                            have q576 := Oom.fuse_both _ _ _ _ _ _ q575 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                            have q577 := Oom.fuse_pos _ _ _ _ _ _ q576 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q573 (Oom.FM.Forward.toHolds _ _ q527)
                                            let q578 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q439 (Oom.dot (Int.negSucc 999999999999999999) q9 (Oom.dot (Int.negSucc 9999) q5 Oom.dotZ)))
                                            have q579 := Oom.FM.Forward.constImp (Oom.Miss false q578) _ q577
                                            have q580 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000) (Int.ofNat 1)
                                            have q581 := Oom.fuse_right _ _ _ _ _ _ q580 q3 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999) rfl
                                            have q582 := Oom.fuse_cancel _ _ _ _ _ _ q581 q5 (Int.negSucc 9999) (Int.ofNat 1) rfl
                                            have q583 := Oom.fuse_both _ _ _ _ _ _ q582 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                            have q584 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000)
                                              (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                            have q585 := Oom.fuse_cancel _ _ _ _ _ _ q584 q3 (Int.negSucc 9999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q586 := @Eq.refl ℤ (Int.negSucc 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                            have q587 := Oom.fuse_both _ _ _ _ _ _ q585 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q586
                                            have q588 := Oom.fuse_pos _ _ _ _ _ _ q587 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q127
                                            have q589 := Oom.fuse_pos _ _ _ _ _ _ q583 rfl rfl rfl false _ q588 q147
                                            have q590 := Oom.fuse_right _ _ _ _ _ _ q2 q5 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                            have q591 := Oom.fuse_cancel _ _ _ _ _ _ q590 q487 (Int.negSucc 0) (Int.ofNat 1) rfl
                                            have q592 := Oom.fuse_both _ _ _ _ _ _ q591 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                            have q593 := Oom.fuse_pos _ _ _ _ _ _ q592 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q589 q550
                                            have q594 := Oom.FM.Forward.constImp (Oom.Miss false q578) _ q593
                                            have q595 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q493 q552 q579 q594)
                                            have q596 := Oom.fuse_pos _ _ _ _ _ _ q448 rfl rfl rfl true _ q485 q595
                                            have q597 := Oom.fuse_neg _ _ _ _ _ _ q442 rfl rfl rfl false false q596
                                            have q598 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.s ^ 4)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
                                            have q599 := Oom.fuse_right _ _ _ _ _ _ q450 q3 (Int.negSucc 3) (Int.ofNat 1) rfl
                                            have q600 := Oom.fuse_left _ _ _ _ _ _ q599 q452 (Int.negSucc 3) (Int.negSucc 0) rfl
                                            have q601 := Oom.fuse_cancel _ _ _ _ _ _ q600 q437 (Int.ofNat 1) (Int.ofNat 1) rfl
                                            have q602 := Oom.fuse_both _ _ _ _ _ _ q601 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q605 := fun (q603 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q452 (Oom.dot (Int.negSucc 0) q458 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                                              (Oom.eq_bwd _ _ (Scale.s_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q458 q452 _ _ rfl) q603)
                                            have q606 := Oom.fuse_right _ _ _ _ _ _ q33 q3 (Int.negSucc 0) (Int.ofNat 1) rfl
                                            have q607 := Oom.fuse_left _ _ _ _ _ _ q606 q458 (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q608 := Oom.fuse_cancel _ _ _ _ _ _ q607 q452 (Int.ofNat 1) (Int.ofNat 1) rfl
                                            have q609 := Oom.fuse_both _ _ _ _ _ _ q608 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q610 := Oom.fuse_cancel _ _ _ _ _ _ q2 q3 (Int.ofNat 1) (Int.negSucc 0) rfl
                                            have q611 := Oom.fuse_cancel _ _ _ _ _ _ q610 q458 (Int.negSucc 0) (Int.ofNat 1) rfl
                                            have q612 := Oom.fuse_both _ _ _ _ _ _ q611 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                            have q613 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q458 (Oom.dot (Int.negSucc 0) q3 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.S)))
                                            have q614 := Oom.fuse_pos _ _ _ _ _ _ q612 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q613
                                            have q615 := Oom.fuse_neg _ _ _ _ _ _ q609 rfl rfl rfl false false q614
                                            have q616 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q605 q615)
                                            have q617 := Oom.fuse_cancel _ _ _ _ _ _ q610 q452 (Int.negSucc 0) (Int.ofNat 1) rfl
                                            have q618 := Oom.fuse_both _ _ _ _ _ _ q617 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                            have q619 := Oom.fuse_pos _ _ _ _ _ _ q618 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q616
                                            have q620 := Oom.fuse_neg _ _ _ _ _ _ q602 rfl rfl rfl false false q619
                                            have q621 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q437 (Oom.dot (Int.negSucc 3) q452 Oom.dotZ)))) _ q598 q620
                                            have q622 := Oom.fuse_right _ _ _ _ _ _ q2 q3 (Int.negSucc 3) (Int.negSucc 3) rfl
                                            have q623 := Oom.fuse_cancel _ _ _ _ _ _ q622 q437 (Int.negSucc 0) (Int.ofNat 1) rfl
                                            have q624 := Oom.fuse_both _ _ _ _ _ _ q623 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                            have q625 := Oom.fuse_pos _ _ _ _ _ _ q476 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q127
                                            have q626 := Oom.fuse_pos _ _ _ _ _ _ q624 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q625 (Oom.FM.Forward.toHolds _ _ q621)
                                            have q627 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q425 (Oom.dot (Int.negSucc 999999999999999999) q9 (Oom.dot (Int.negSucc 9999) q5
                                              (Oom.dot (Int.ofNat 4) q3 Oom.dotZ)))))) _ q626
                                            have q628 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q425 (Oom.dot (Int.negSucc 0) q439 (Oom.dot (Int.ofNat 1) q437 Oom.dotZ)))))
                                              (Oom.Miss false q481) _ (@Oom.Laws.L_div_exact _ _ _ rfl (Binary.mul (Binary.pow c.h q257) q259) (Binary.pow 4 q260)) q597 q627
                                            have q629 := Oom.fuse_pos _ _ _ _ _ _ q436 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q628)
                                            have q630 := Oom.fuse_neg _ _ _ _ _ _ q432 rfl rfl rfl false false q629
                                            have q631 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q427 q630)
                                            have q632 := Oom.fuse_pos _ _ _ _ _ _ q304 rfl rfl rfl true _ q422 q631
                                            have q633 := Oom.fuse_neg _ _ _ _ _ _ q298 rfl rfl rfl false false q632
                                            have q634 := Oom.fuse_right _ _ _ _ _ _ q2 q5 (Int.ofNat 20) (Int.ofNat 20) rfl
                                            have q635 := Oom.fuse_right _ _ _ _ _ _ q634 q7 (Int.negSucc 9) (Int.negSucc 9) rfl
                                            have q636 := Oom.fuse_cancel _ _ _ _ _ _ q635 q294 (Int.negSucc 0) (Int.ofNat 1) rfl
                                            have q637 := Oom.fuse_both _ _ _ _ _ _ q636 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                            have q640 := fun (q638 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q294 q321))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.q_eq c)))
                                              (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q313 q294 _ q321 rfl) q638)
                                            have q641 := Oom.fuse_right _ _ _ _ _ _ q33 q5 (Int.ofNat 20) (Int.negSucc 19) rfl
                                            have q642 := Oom.fuse_right _ _ _ _ _ _ q641 q7 (Int.negSucc 9) (Int.ofNat 10) rfl
                                            have q643 := Oom.fuse_left _ _ _ _ _ _ q642 q313 (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q644 := Oom.fuse_cancel _ _ _ _ _ _ q643 q294 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q645 := Oom.fuse_both _ _ _ _ _ _ q644 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                            have q646 := Oom.fuse_cancel _ _ _ _ _ _ q2 q5 (Int.negSucc 19) (Int.ofNat 20) rfl
                                            have q647 := Oom.fuse_cancel _ _ _ _ _ _ q646 q7 (Int.ofNat 10) (Int.negSucc 9) rfl
                                            have q648 := Oom.fuse_cancel _ _ _ _ _ _ q647 q313 (Int.negSucc 0) (Int.ofNat 1) rfl
                                            have q649 := Oom.fuse_both _ _ _ _ _ _ q648 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                            let q652 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q318 Oom.dotZ)
                                            have q654 := fun (q650 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q313 (Oom.dot (Int.ofNat 1) q318 (Oom.dot (Int.negSucc 0) q319 Oom.dotZ)))))
                                              (q651 : Oom.Miss false q652) => Oom.Laws.L_div_exact _ _ _ rfl q262 (Binary.pow 20 q258) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q313 _ _ _
                                              (@Oom.Order.step _ _ q319 q318 _ _ rfl) rfl) q650) q651
                                            have q655 := Oom.fuse_left _ _ _ _ _ _ q642 q319 (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q656 := Oom.fuse_left _ _ _ _ _ _ q655 q318 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                            have q657 := Oom.fuse_cancel _ _ _ _ _ _ q656 q313 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q658 := Oom.fuse_both _ _ _ _ _ _ q657 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q659 := Oom.fuse_left _ _ _ _ _ _ q646 q7 (Int.ofNat 10) (Int.ofNat 10) rfl
                                            have q660 := Oom.fuse_left _ _ _ _ _ _ q659 q319 (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q661 := Oom.fuse_cancel _ _ _ _ _ _ q660 q318 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q662 := Oom.fuse_both _ _ _ _ _ _ q661 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q665 := fun (q663 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q319 (Oom.dot (Int.negSucc 0) q335 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                                              (Oom.eq_bwd _ _ (Scale.H_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q335 q319 _ _ rfl) q663)
                                            have q666 := Oom.fuse_right _ _ _ _ _ _ q33 q7 (Int.negSucc 9) (Int.ofNat 10) rfl
                                            have q667 := Oom.fuse_left _ _ _ _ _ _ q666 q335 (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q668 := Oom.fuse_cancel _ _ _ _ _ _ q667 q319 (Int.ofNat 1) (Int.ofNat 1) rfl
                                            have q669 := Oom.fuse_both _ _ _ _ _ _ q668 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q672 := fun (q670 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q348 (Oom.dot (Int.negSucc 0) q341 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _
                                              (Scale.dH_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q341 q348 _ _ rfl) q670)
                                            have q673 := Oom.fuse_cancel _ _ _ _ _ _ q2 q7 (Int.ofNat 10) (Int.negSucc 9) rfl
                                            have q674 := Oom.fuse_cancel _ _ _ _ _ _ q673 q341 (Int.negSucc 0) (Int.ofNat 1) rfl
                                            have q675 := Oom.fuse_both _ _ _ _ _ _ q674 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                            have q676 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ (10 * c.dJ)) _ (@Eq.refl ℕ 10)
                                            have q677 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q341 (Oom.dot (Int.negSucc 9) q7 Oom.dotZ))) q676
                                            have q678 := Oom.fuse_pos _ _ _ _ _ _ q675 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q677
                                            have q679 := Oom.fuse_left _ _ _ _ _ _ q666 q341 (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q680 := Oom.fuse_cancel _ _ _ _ _ _ q679 q348 (Int.ofNat 1) (Int.ofNat 1) rfl
                                            have q681 := Oom.fuse_both _ _ _ _ _ _ q680 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q682 := Oom.fuse_neg _ _ _ _ _ _ q681 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q678
                                            have q683 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q672 q682)
                                            have q684 := Oom.fuse_cancel _ _ _ _ _ _ q673 q348 (Int.negSucc 0) (Int.ofNat 1) rfl
                                            have q685 := Oom.fuse_both _ _ _ _ _ _ q684 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                            have q686 := Oom.fuse_pos _ _ _ _ _ _ q685 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q683
                                            have q687 := Oom.fuse_left _ _ _ _ _ _ q666 q348 (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q688 := Oom.fuse_cancel _ _ _ _ _ _ q687 q335 (Int.ofNat 1) (Int.ofNat 1) rfl
                                            have q689 := Oom.fuse_both _ _ _ _ _ _ q688 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q690 := Oom.fuse_neg _ _ _ _ _ _ q689 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q686
                                            have q691 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q335 (Oom.dot (Int.negSucc 0) q348 Oom.dotZ)))) _ (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ
                                              (2 ^ c.dH))) q690
                                            have q692 := Oom.fuse_cancel _ _ _ _ _ _ q673 q335 (Int.negSucc 0) (Int.ofNat 1) rfl
                                            have q693 := Oom.fuse_both _ _ _ _ _ _ q692 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                            have q694 := Oom.fuse_pos _ _ _ _ _ _ q693 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q691)
                                            have q695 := Oom.fuse_neg _ _ _ _ _ _ q669 rfl rfl rfl false false q694
                                            have q696 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q665 q695)
                                            have q697 := Oom.fuse_cancel _ _ _ _ _ _ q673 q319 (Int.negSucc 0) (Int.ofNat 1) rfl
                                            have q698 := Oom.fuse_both _ _ _ _ _ _ q697 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                            have q699 := Oom.fuse_pos _ _ _ _ _ _ q698 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q696
                                            have q700 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ q312) _ (@Eq.refl ℕ 20) (@Eq.refl Bool true)
                                            have q701 := Oom.fuse_right _ _ _ _ _ _ q370 q5 (Int.ofNat 20) (Int.negSucc 0) rfl
                                            have q702 := Oom.fuse_left _ _ _ _ _ _ q701 q372 (Int.ofNat 20) (Int.ofNat 1) rfl
                                            have q703 := Oom.fuse_cancel _ _ _ _ _ _ q702 q318 (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q704 := Oom.fuse_both _ _ _ _ _ _ q703 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q705 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.p_eq c))
                                            have q706 := Oom.fuse_right _ _ _ _ _ _ q33 q5 (Int.ofNat 1) (Int.negSucc 0) rfl
                                            have q707 := Oom.fuse_left _ _ _ _ _ _ q706 q377 (Int.ofNat 1) (Int.ofNat 1) rfl
                                            have q708 := Oom.fuse_cancel _ _ _ _ _ _ q707 q372 (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q709 := Oom.fuse_both _ _ _ _ _ _ q708 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q710 := Oom.fuse_cancel _ _ _ _ _ _ q2 q5 (Int.negSucc 0) (Int.ofNat 1) rfl
                                            have q711 := Oom.fuse_cancel _ _ _ _ _ _ q710 q377 (Int.ofNat 1) (Int.negSucc 0) rfl
                                            have q712 := Oom.fuse_both _ _ _ _ _ _ q711 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                            have q713 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q377 (Oom.dot (Int.ofNat 1) q5 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dp)))
                                            have q714 := Oom.fuse_pos _ _ _ _ _ _ q712 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q713
                                            have q715 := Oom.fuse_neg _ _ _ _ _ _ q709 rfl rfl rfl false false q714
                                            have q716 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q372 (Oom.dot (Int.ofNat 1) q377 Oom.dotZ)))) _ q705 q715
                                            have q717 := Oom.fuse_cancel _ _ _ _ _ _ q710 q372 (Int.ofNat 1) (Int.negSucc 0) rfl
                                            have q718 := Oom.fuse_both _ _ _ _ _ _ q717 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                            have q719 := Oom.fuse_pos _ _ _ _ _ _ q718 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q716)
                                            have q720 := Oom.fuse_neg _ _ _ _ _ _ q704 rfl rfl rfl false false q719
                                            have q721 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 20) (Int.ofNat 1)
                                            have q722 := Oom.fuse_right _ _ _ _ _ _ q721 q3 (Int.negSucc 999999999999999999) (Int.negSucc 19999999999999999999) rfl
                                            have q723 := Oom.fuse_cancel _ _ _ _ _ _ q722 q5 (Int.negSucc 19) (Int.ofNat 1) rfl
                                            have q724 := Oom.fuse_both _ _ _ _ _ _ q723 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                            have q725 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 20000000000000000000) (Int.ofNat 20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                            have q726 := Oom.fuse_cancel _ _ _ _ _ _ q725 q3 (Int.negSucc 19999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q727 := @Eq.refl ℤ (Int.negSucc 20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                            have q728 := Oom.fuse_both _ _ _ _ _ _ q726 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q727
                                            have q729 := Oom.fuse_pos _ _ _ _ _ _ q728 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q127
                                            have q730 := Oom.fuse_pos _ _ _ _ _ _ q724 rfl rfl rfl true _ q729 q147
                                            have q731 := Oom.fuse_cancel _ _ _ _ _ _ q641 q318 (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q732 := Oom.fuse_both _ _ _ _ _ _ q731 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                            have q733 := Oom.fuse_neg _ _ _ _ _ _ q732 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q730
                                            have q734 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q318 (Oom.dot (Int.ofNat 20) q372 Oom.dotZ)))) (Oom.Miss false q652) _ q700 q720 q733
                                            have q735 := Oom.fuse_pos _ _ _ _ _ _ q662 rfl rfl rfl true _ q699 (Oom.FM.Forward.toHolds _ _ q734)
                                            have q736 := Oom.fuse_neg _ _ _ _ _ _ q658 rfl rfl rfl false false q735
                                            have q737 := Oom.fuse_right _ _ _ _ _ _ q2 q5 (Int.negSucc 19) (Int.negSucc 19) rfl
                                            have q738 := Oom.fuse_cancel _ _ _ _ _ _ q737 q318 (Int.negSucc 0) (Int.ofNat 1) rfl
                                            have q739 := Oom.fuse_both _ _ _ _ _ _ q738 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                            have q740 := Oom.fuse_pos _ _ _ _ _ _ q728 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q127
                                            have q741 := Oom.fuse_pos _ _ _ _ _ _ q724 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q740 q147
                                            have q742 := Oom.fuse_pos _ _ _ _ _ _ q739 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q741 (Oom.FM.Forward.toHolds _ _ q395)
                                            have q743 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q313 (Oom.dot (Int.negSucc 9) q7 (Oom.dot (Int.ofNat 20) q5 Oom.dotZ))))) _ q742
                                            have q744 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q654 q736 q743)
                                            have q745 := Oom.fuse_pos _ _ _ _ _ _ q649 rfl rfl rfl true _ Oom.miss_zero q744
                                            have q746 := Oom.fuse_neg _ _ _ _ _ _ q645 rfl rfl rfl false false q745
                                            have q747 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q640 q746)
                                            have q748 := Oom.fuse_pos _ _ _ _ _ _ q409 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q127
                                            have q749 := Oom.fuse_pos _ _ _ _ _ _ q405 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q748 q147
                                            have q750 := Oom.fuse_pos _ _ _ _ _ _ q401 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q749 q163
                                            have q751 := Oom.fuse_pos _ _ _ _ _ _ q637 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q750 q747
                                            let q752 := Oom.dot (Int.ofNat 10) q7 (Oom.dot (Int.negSucc 10019) q5 (Oom.dot (Int.ofNat 4) q3 Oom.dotZ))
                                            have q753 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q268 (Oom.dot (Int.negSucc 999999999999999999) q9 q752)))) _ q751
                                            have q754 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q268 (Oom.dot (Int.negSucc 0) (Oom.L c.P) (Oom.dot (Int.ofNat 1) q294 Oom.dotZ)))))
                                              (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q294 Oom.dotZ))) _ q292 q633 q753
                                            have q755 := Oom.fuse_pos _ _ _ _ _ _ q275 rfl rfl rfl true _ q291 (Oom.FM.Forward.toHolds _ _ q754)
                                            have q756 := Oom.fuse_neg _ _ _ _ _ _ q271 rfl rfl rfl false false q755
                                            have q757 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                              (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                            have q758 := Oom.fuse_cancel _ _ _ _ _ _ q757 q3 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q759 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                            have q760 := Oom.fuse_both _ _ _ _ _ _ q758 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q759
                                            have q761 := Oom.fuse_pos _ _ _ _ _ _ q760 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q127
                                            have q762 := Oom.fuse_right _ _ _ _ _ _ q557 q3 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                                            have q763 := Oom.fuse_cancel _ _ _ _ _ _ q762 q5 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q764 := Oom.fuse_both _ _ _ _ _ _ q763 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                            have q765 := Oom.fuse_pos _ _ _ _ _ _ q764 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q761 q147
                                            have q766 := Oom.fuse_right _ _ _ _ _ _ q553 q5 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
                                            have q767 := Oom.fuse_cancel _ _ _ _ _ _ q766 q7 (Int.negSucc 999999999999999999) (Int.ofNat 1) rfl
                                            have q768 := Oom.fuse_both _ _ _ _ _ _ q767 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                            have q769 := Oom.fuse_pos _ _ _ _ _ _ q768 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q765 q163
                                            have q770 := Oom.fuse_right _ _ _ _ _ _ q2 q7 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                                            have q771 := Oom.fuse_cancel _ _ _ _ _ _ q770 q9 (Int.negSucc 0) (Int.ofNat 1) rfl
                                            have q772 := Oom.fuse_both _ _ _ _ _ _ q771 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                            have q773 := Oom.fuse_pos _ _ _ _ _ _ q772 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q769 q179
                                            have q776 := fun (q774 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q266 (Oom.dot (Int.negSucc 0) q278 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                                              (Oom.eq_bwd _ _ (Scale.T_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q278 q266 _ _ rfl) q774)
                                            have q777 := Oom.fuse_right _ _ _ _ _ _ q33 q9 (Int.negSucc 0) (Int.ofNat 1) rfl
                                            have q778 := Oom.fuse_left _ _ _ _ _ _ q777 q278 (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q779 := Oom.fuse_cancel _ _ _ _ _ _ q778 q266 (Int.ofNat 1) (Int.ofNat 1) rfl
                                            have q780 := Oom.fuse_both _ _ _ _ _ _ q779 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q781 := Oom.fuse_cancel _ _ _ _ _ _ q2 q9 (Int.ofNat 1) (Int.negSucc 0) rfl
                                            have q782 := Oom.fuse_cancel _ _ _ _ _ _ q781 q278 (Int.negSucc 0) (Int.ofNat 1) rfl
                                            have q783 := Oom.fuse_both _ _ _ _ _ _ q782 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                            have q784 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q278 (Oom.dot (Int.negSucc 0) q9 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dT)))
                                            have q785 := Oom.fuse_pos _ _ _ _ _ _ q783 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q784
                                            have q786 := Oom.fuse_neg _ _ _ _ _ _ q780 rfl rfl rfl false false q785
                                            have q787 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q776 q786)
                                            have q788 := Oom.fuse_right _ _ _ _ _ _ q2 q9 (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q789 := Oom.fuse_cancel _ _ _ _ _ _ q788 q266 (Int.negSucc 0) (Int.ofNat 1) rfl
                                            have q790 := Oom.fuse_both _ _ _ _ _ _ q789 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                            have q791 := Oom.fuse_pos _ _ _ _ _ _ q790 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q773 q787
                                            let q792 := Oom.dot (Int.negSucc 999999999999999998) q9 q752
                                            have q793 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q203 q792))) _ q791
                                            have q794 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q203 (Oom.dot (Int.negSucc 0) q268 (Oom.dot (Int.ofNat 1) q266 Oom.dotZ)))))
                                              (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q266 Oom.dotZ))) _ (Oom.Laws.L_div_exact _ _ _ rfl q264 q265) q756 q793
                                            have q795 := Oom.fuse_left _ _ _ _ _ _ q195 q204 (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q796 := Oom.fuse_cancel _ _ _ _ _ _ q795 q203 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q797 := Oom.fuse_both _ _ _ _ _ _ q796 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                            have q798 := Oom.fuse_pos _ _ _ _ _ _ q797 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q256 (Oom.FM.Forward.toHolds _ _ q794)
                                            have q799 := Oom.fuse_neg _ _ _ _ _ _ q213 rfl rfl rfl false false q798
                                            have q800 := Oom.fuse_cancel _ _ _ _ _ _ q243 q204 (Int.negSucc 0) (Int.ofNat 1) rfl
                                            have q801 := Oom.fuse_both _ _ _ _ _ _ q800 Oom.dotU (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q802 := Oom.fuse_pos _ _ _ _ _ _ q801 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q253
                                            let q803 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 1) q199 q792)
                                            have q804 := Oom.FM.Forward.constImp (Oom.Miss false q803) _ q802
                                            have q805 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 999999999999999999) (Int.ofNat 1)
                                            have q806 := Oom.fuse_left _ _ _ _ _ _ q805 q3 (Int.ofNat 4) (Int.ofNat 4) rfl
                                            have q807 := Oom.fuse_left _ _ _ _ _ _ q806 q5 (Int.negSucc 10019) (Int.negSucc 10019) rfl
                                            have q808 := Oom.fuse_both _ _ _ _ _ _ q807 q7 (Int.ofNat 10) (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999998999999999999999989) rfl
                                            have q809 := Oom.fuse_cancel _ _ _ _ _ _ q808 q9 (Int.negSucc 999999999999999998) (Int.ofNat 1) rfl
                                            have q810 := Oom.fuse_both _ _ _ _ _ _ q809 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                            have q811 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 999999999999999998999999999999999990) (Int.ofNat 1)
                                            have q812 := Oom.fuse_left _ _ _ _ _ _ q811 q3 (Int.ofNat 4) (Int.ofNat 4) rfl
                                            have q813 := Oom.fuse_both _ _ _ _ _ _ q812 q5 (Int.negSucc 10019) (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999998999999999999999990000000000000010019) rfl
                                            have q814 := Oom.fuse_cancel _ _ _ _ _ _ q813 q7 (Int.negSucc 999999999999999998999999999999999989) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q815 := Oom.fuse_both _ _ _ _ _ _ q814 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                            have q816 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 999999999999999998999999999999999990000000000000010020) (Int.ofNat 1)
                                            have q817 := @Eq.refl ℤ (Int.negSucc 999999999999999998999999999999999990000000000000010019999999999999999995)
                                            have q818 := Oom.fuse_both _ _ _ _ _ _ q816 q3 (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999998999999999999999990000000000000010019999999999999999995) q817
                                            have q819 := Oom.fuse_cancel _ _ _ _ _ _ q818 q5 (Int.negSucc 999999999999999998999999999999999990000000000000010019) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q820 := Oom.fuse_both _ _ _ _ _ _ q819 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                            have q821 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 999999999999999998999999999999999990000000000000010019999999999999999996)
                                              (Int.ofNat 999999999999999998999999999999999990000000000000010019999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                            have q822 := Oom.fuse_cancel _ _ _ _ _ _ q821 q3 (Int.negSucc 999999999999999998999999999999999990000000000000010019999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q823 := @Eq.refl ℤ (Int.negSucc 999999999999999998999999999999999990000000000000010019999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                            have q824 := Oom.fuse_both _ _ _ _ _ _ q822 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q823
                                            have q825 := Oom.fuse_pos _ _ _ _ _ _ q824 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q127
                                            have q826 := Oom.fuse_pos _ _ _ _ _ _ q820 rfl rfl rfl false _ q825 q147
                                            have q827 := Oom.fuse_pos _ _ _ _ _ _ q815 rfl rfl rfl false _ q826 q163
                                            have q828 := Oom.fuse_pos _ _ _ _ _ _ q810 rfl rfl rfl false _ q827 q179
                                            have q829 := Oom.fuse_cancel _ _ _ _ _ _ q10 q203 (Int.negSucc 0) (Int.ofNat 1) rfl
                                            have q830 := Oom.fuse_both _ _ _ _ _ _ q829 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                            have q831 := Oom.fuse_pos _ _ _ _ _ _ q830 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q828 (Oom.FM.Forward.toHolds _ _ q794)
                                            have q832 := Oom.FM.Forward.constImp (Oom.Miss false q803) _ q831
                                            have q833 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q209 q799 q804 q832)
                                            have q834 := Oom.fuse_cancel _ _ _ _ _ _ q195 q199 (Int.negSucc 0) (Int.ofNat 1) rfl
                                            have q835 := Oom.fuse_both _ _ _ _ _ _ q834 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q836 := Oom.fuse_pos _ _ _ _ _ _ q835 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q833
                                            have q837 := Oom.fuse_left _ _ _ _ _ _ q188 q199 (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q838 := Oom.fuse_cancel _ _ _ _ _ _ q837 q182 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q839 := Oom.fuse_both _ _ _ _ _ _ q838 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                            have q840 := Oom.fuse_neg _ _ _ _ _ _ q839 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q836
                                            have q841 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q201 q840)
                                            have q842 := Oom.fuse_pos _ _ _ _ _ _ q197 rfl rfl rfl true _ Oom.miss_zero q841
                                            have q843 := Oom.fuse_neg _ _ _ _ _ _ q191 rfl rfl rfl false false q842
                                            have q846 := fun (q1 : Nat.le (Scale.pageCount c) 0) => have q184 := (fun (q181 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 0) (Oom.dot
                                              (Int.negSucc 0) q182 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ q1 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q182 _ _ _ rfl) q181) :); have q844 := (Oom.FM.Forward.toHolds _ _
                                              (Oom.FM.Forward.lift1 _ _ q184 q843) :); have q845 := (Oom.fuse_pos _ _ _ _ _ _ q12 rfl rfl rfl false _ q180 q844 :); (Oom.Laws.L_zeroRow _ rfl q845 :)
                                            exact Nat.lt_of_not_ge q846)⟩, ⟨0, by (set_option backward.isDefEq.respectTransparency false in
                                                                                   have q2 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2)
                                                                                   let q3 := Oom.V c.dT
                                                                                   have q4 := Oom.fuse_right _ _ _ _ _ _ q2 q3 (Int.negSucc 1) (Int.negSucc 0) rfl
                                                                                   have q5 := Oom.fuse_cancel _ _ _ _ _ _ q4 (Oom.L 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                   have q6 := Oom.fuse_both _ _ _ _ _ _ q5 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                                                   let q8 := Oom.V (shield 1000000000000000000 * c.dJ)
                                                                                   have q10 := fun (q7 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q3 (Oom.dot (Int.negSucc 0) q8 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                                                     (Scale.dT_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q8 q3 _ _ rfl) q7)
                                                                                   have q11 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                                                   have q12 := Oom.fuse_left _ _ _ _ _ _ q11 q8 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                   have q13 := Oom.fuse_cancel _ _ _ _ _ _ q12 q3 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                   have q14 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                                   have q15 := Oom.fuse_both _ _ _ _ _ _ q13 Oom.dotU (Int.ofNat 0)
                                                                                     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                                     (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q14
                                                                                   have q16 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                                                                                   have q17 := Oom.fuse_left _ _ _ _ _ _ q16 (Oom.V c.dJ) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                                                   have q18 := Oom.fuse_cancel _ _ _ _ _ _ q17 q8 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                   have q19 := Oom.fuse_both _ _ _ _ _ _ q18 Oom.dotU (Int.ofNat 0)
                                                                                     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                                     (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q14
                                                                                   let q21 := Oom.V (shield 1000000000000000000 * c.dp)
                                                                                   have q23 := fun (q20 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dJ) (Oom.dot (Int.negSucc 0) q21 Oom.dotZ)))) =>
                                                                                     Oom.Laws.V_le _ _ (Scale.dJ_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q21 _ _ _ rfl) q20)
                                                                                   let q25 := Oom.V (shield 1000000000000000000 * c.S)
                                                                                   have q27 := fun (q24 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dp) (Oom.dot (Int.negSucc 0) q25 Oom.dotZ)))) =>
                                                                                     Oom.Laws.V_le _ _ (Scale.dp_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q25 _ _ _ rfl) q24)
                                                                                   let q29 := Oom.V (shield 1000000000000000000 * c.dS)
                                                                                   have q31 := fun (q28 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.S) (Oom.dot (Int.negSucc 0) q29 Oom.dotZ)))) =>
                                                                                     Oom.Laws.V_le _ _ (Scale.S_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q29 _ _ _ rfl) q28)
                                                                                   let q33 := Oom.V (shield 1000000000000000000 * c.R)
                                                                                   have q35 := fun (q32 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) q33 Oom.dotZ)))) =>
                                                                                     Oom.Laws.V_le _ _ (Scale.dS_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q33 _ _ _ rfl) q32)
                                                                                   let q37 := Oom.V c.R
                                                                                   let q38 := Oom.V (shield 1000000000000000000 * c.R0)
                                                                                   have q40 := fun (q36 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q37 (Oom.dot (Int.negSucc 0) q38 Oom.dotZ)))) =>
                                                                                     Oom.Laws.V_le _ _ (Scale.R_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q38 q37 _ _ rfl) q36)
                                                                                   have q41 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                                                   have q42 := Oom.fuse_cancel _ _ _ _ _ _ q41 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                   have q43 := Oom.fuse_both _ _ _ _ _ _ q42 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999)
                                                                                     (Int.ofNat 0) rfl
                                                                                   let q45 := Oom.V (shield 1000000000000000000 * c.M)
                                                                                   have q47 := fun (q44 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) q45 Oom.dotZ)))) =>
                                                                                     Oom.Laws.V_le _ _ (Scale.R0_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q45 _ _ _ rfl) q44)
                                                                                   have q48 := Oom.fuse_cancel _ _ _ _ _ _ q41 (Oom.V c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                   have q49 := Oom.fuse_both _ _ _ _ _ _ q48 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                                                                   have q52 := fun (q50 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.M) (Oom.dot (Int.negSucc 0) (Oom.V
                                                                                     (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.M_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q50)
                                                                                   have q53 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                                                                                   have q54 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V
                                                                                     (shield 1000000000000000000)) Oom.dotZ)) (And.right q53)
                                                                                   have q55 := Oom.fuse_cancel _ _ _ _ _ _ q41 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                   have q56 := Oom.fuse_both _ _ _ _ _ _ q55 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                                                                   have q57 := Oom.fuse_pos _ _ _ _ _ _ q56 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q54
                                                                                   have q58 := Oom.fuse_left _ _ _ _ _ _ q11 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                   have q59 := Oom.fuse_cancel _ _ _ _ _ _ q58 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                   have q60 := Oom.fuse_both _ _ _ _ _ _ q59 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ
                                                                                     (Int.ofNat 1000000000000000000))
                                                                                   have q61 := Oom.fuse_neg _ _ _ _ _ _ q60 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q57
                                                                                   have q62 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q52 q61)
                                                                                   have q63 := Oom.fuse_pos _ _ _ _ _ _ q49 rfl rfl rfl true _ Oom.miss_zero q62
                                                                                   have q64 := Oom.fuse_left _ _ _ _ _ _ q16 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                                                   have q65 := Oom.fuse_cancel _ _ _ _ _ _ q64 q45 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                   have q66 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000)
                                                                                   have q67 := Oom.fuse_both _ _ _ _ _ _ q65 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) q66
                                                                                   have q68 := Oom.fuse_neg _ _ _ _ _ _ q67 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q63
                                                                                   have q69 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q45 (Oom.dot (Int.negSucc 999999999999999999)
                                                                                     (Oom.V c.M) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q68
                                                                                   have q70 := Oom.fuse_cancel _ _ _ _ _ _ q41 q45 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                   have q71 := Oom.fuse_both _ _ _ _ _ _ q70 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999)
                                                                                     (Int.ofNat 0) rfl
                                                                                   have q72 := Oom.fuse_pos _ _ _ _ _ _ q71 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q69)
                                                                                   have q73 := Oom.fuse_left _ _ _ _ _ _ q11 q45 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                   have q74 := Oom.fuse_cancel _ _ _ _ _ _ q73 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                   have q75 := Oom.fuse_both _ _ _ _ _ _ q74 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999)
                                                                                     (Int.ofNat 1000000000000000000000000000000000000) q66
                                                                                   have q76 := Oom.fuse_neg _ _ _ _ _ _ q75 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q72
                                                                                   have q77 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q47 q76)
                                                                                   have q78 := Oom.fuse_pos _ _ _ _ _ _ q43 rfl rfl rfl true _ Oom.miss_zero q77
                                                                                   have q79 := Oom.fuse_left _ _ _ _ _ _ q16 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                                                   have q80 := Oom.fuse_cancel _ _ _ _ _ _ q79 q38 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                   have q81 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                                                   have q82 := Oom.fuse_both _ _ _ _ _ _ q80 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                                                     (Int.ofNat 1000000000000000000000000000000000000) q81
                                                                                   have q83 := Oom.fuse_neg _ _ _ _ _ _ q82 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q78
                                                                                   have q84 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q38 (Oom.dot (Int.negSucc 999999999999999999)
                                                                                     (Oom.V c.R0) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q83
                                                                                   have q85 := Oom.fuse_cancel _ _ _ _ _ _ q41 q38 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                   have q86 := Oom.fuse_both _ _ _ _ _ _ q85 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                                                     (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                                                   have q87 := Oom.fuse_pos _ _ _ _ _ _ q86 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q84)
                                                                                   have q88 := Oom.fuse_left _ _ _ _ _ _ q11 q38 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                   have q89 := Oom.fuse_cancel _ _ _ _ _ _ q88 q37 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                   have q90 := Oom.fuse_both _ _ _ _ _ _ q89 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                                                     (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q81
                                                                                   have q91 := Oom.fuse_neg _ _ _ _ _ _ q90 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q87
                                                                                   have q92 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q40 q91)
                                                                                   have q93 := Oom.fuse_cancel _ _ _ _ _ _ q41 q37 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                   have q94 := Oom.fuse_both _ _ _ _ _ _ q93 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                                                     (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                                                   have q95 := Oom.fuse_pos _ _ _ _ _ _ q94 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q92
                                                                                   have q96 := Oom.fuse_left _ _ _ _ _ _ q16 q37 (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                                                   have q97 := Oom.fuse_cancel _ _ _ _ _ _ q96 q33 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                   have q98 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                                   have q99 := Oom.fuse_both _ _ _ _ _ _ q97 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                                     (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q98
                                                                                   have q100 := Oom.fuse_neg _ _ _ _ _ _ q99 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q95
                                                                                   have q101 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q33 (Oom.dot
                                                                                     (Int.negSucc 999999999999999999) q37 Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q100
                                                                                   have q102 := Oom.fuse_cancel _ _ _ _ _ _ q41 q33 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                   have q103 := Oom.fuse_both _ _ _ _ _ _ q102 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                                     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                                                   have q104 := Oom.fuse_pos _ _ _ _ _ _ q103 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero
                                                                                     (Oom.FM.Forward.toHolds _ _ q101)
                                                                                   have q105 := Oom.fuse_left _ _ _ _ _ _ q11 q33 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                   have q106 := Oom.fuse_cancel _ _ _ _ _ _ q105 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                   have q107 := Oom.fuse_both _ _ _ _ _ _ q106 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                                     (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q98
                                                                                   have q108 := Oom.fuse_neg _ _ _ _ _ _ q107 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q104
                                                                                   have q109 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q35 q108)
                                                                                   have q110 := Oom.fuse_cancel _ _ _ _ _ _ q41 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                   have q111 := Oom.fuse_both _ _ _ _ _ _ q110 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                                     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                                                   have q112 := Oom.fuse_pos _ _ _ _ _ _ q111 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q109
                                                                                   have q113 := Oom.fuse_left _ _ _ _ _ _ q16 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                                                   have q114 := Oom.fuse_cancel _ _ _ _ _ _ q113 q29 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                   have q115 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                                   have q116 := Oom.fuse_both _ _ _ _ _ _ q114 Oom.dotU (Int.ofNat 0)
                                                                                     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                                     (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q115
                                                                                   have q117 := Oom.fuse_neg _ _ _ _ _ _ q116 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q112
                                                                                   have q118 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q29 (Oom.dot (Int.negSucc 999999999999999999)
                                                                                     (Oom.V c.dS) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q117
                                                                                   have q119 := Oom.fuse_cancel _ _ _ _ _ _ q41 q29 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                   have q120 := Oom.fuse_both _ _ _ _ _ _ q119 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                                     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                                                   have q121 := Oom.fuse_pos _ _ _ _ _ _ q120 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero
                                                                                     (Oom.FM.Forward.toHolds _ _ q118)
                                                                                   have q122 := Oom.fuse_left _ _ _ _ _ _ q11 q29 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                   have q123 := Oom.fuse_cancel _ _ _ _ _ _ q122 (Oom.V c.S) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                   have q124 := Oom.fuse_both _ _ _ _ _ _ q123 Oom.dotU (Int.ofNat 0)
                                                                                     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                                     (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q115
                                                                                   have q125 := Oom.fuse_neg _ _ _ _ _ _ q124 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q121
                                                                                   have q126 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q31 q125)
                                                                                   have q127 := Oom.fuse_cancel _ _ _ _ _ _ q41 (Oom.V c.S) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                   have q128 := Oom.fuse_both _ _ _ _ _ _ q127 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                                     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                                                   have q129 := Oom.fuse_pos _ _ _ _ _ _ q128 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q126
                                                                                   have q130 := Oom.fuse_left _ _ _ _ _ _ q16 (Oom.V c.S) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                                                   have q131 := Oom.fuse_cancel _ _ _ _ _ _ q130 q25 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                   have q132 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                                   have q133 := Oom.fuse_both _ _ _ _ _ _ q131 Oom.dotU (Int.ofNat 0)
                                                                                     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                                     (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q132
                                                                                   have q134 := Oom.fuse_neg _ _ _ _ _ _ q133 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q129
                                                                                   have q135 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q25 (Oom.dot (Int.negSucc 999999999999999999)
                                                                                     (Oom.V c.S) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q134
                                                                                   have q136 := Oom.fuse_cancel _ _ _ _ _ _ q41 q25 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                   have q137 := Oom.fuse_both _ _ _ _ _ _ q136 Oom.dotU
                                                                                     (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                                     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                                                   have q138 := Oom.fuse_pos _ _ _ _ _ _ q137 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero
                                                                                     (Oom.FM.Forward.toHolds _ _ q135)
                                                                                   have q139 := Oom.fuse_left _ _ _ _ _ _ q11 q25 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                   have q140 := Oom.fuse_cancel _ _ _ _ _ _ q139 (Oom.V c.dp) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                   have q141 := Oom.fuse_both _ _ _ _ _ _ q140 Oom.dotU (Int.ofNat 0)
                                                                                     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                                     (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q132
                                                                                   have q142 := Oom.fuse_neg _ _ _ _ _ _ q141 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q138
                                                                                   have q143 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q27 q142)
                                                                                   have q144 := Oom.fuse_cancel _ _ _ _ _ _ q41 (Oom.V c.dp) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                   have q145 := Oom.fuse_both _ _ _ _ _ _ q144 Oom.dotU
                                                                                     (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                                     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                                                   have q146 := Oom.fuse_pos _ _ _ _ _ _ q145 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q143
                                                                                   have q147 := Oom.fuse_left _ _ _ _ _ _ q16 (Oom.V c.dp) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                                                   have q148 := Oom.fuse_cancel _ _ _ _ _ _ q147 q21 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                   have q149 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                                   have q150 := Oom.fuse_both _ _ _ _ _ _ q148 Oom.dotU (Int.ofNat 0)
                                                                                     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                                     (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q149
                                                                                   have q151 := Oom.fuse_neg _ _ _ _ _ _ q150 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q146
                                                                                   have q152 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q21 (Oom.dot (Int.negSucc 999999999999999999)
                                                                                     (Oom.V c.dp) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q151
                                                                                   have q153 := Oom.fuse_cancel _ _ _ _ _ _ q41 q21 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                   have q154 := Oom.fuse_both _ _ _ _ _ _ q153 Oom.dotU
                                                                                     (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                                     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                                     (Int.ofNat 0) rfl
                                                                                   have q155 := Oom.fuse_pos _ _ _ _ _ _ q154 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero
                                                                                     (Oom.FM.Forward.toHolds _ _ q152)
                                                                                   have q156 := Oom.fuse_left _ _ _ _ _ _ q11 q21 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                   have q157 := Oom.fuse_cancel _ _ _ _ _ _ q156 (Oom.V c.dJ) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                   have q158 := Oom.fuse_both _ _ _ _ _ _ q157 Oom.dotU (Int.ofNat 0)
                                                                                     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                                     (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q149
                                                                                   have q159 := Oom.fuse_neg _ _ _ _ _ _ q158 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q155
                                                                                   have q160 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q23 q159)
                                                                                   have q161 := Oom.fuse_cancel _ _ _ _ _ _ q41 (Oom.V c.dJ) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                   have q162 := Oom.fuse_both _ _ _ _ _ _ q161 Oom.dotU
                                                                                     (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                                     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                                     (Int.ofNat 0) rfl
                                                                                   have q163 := Oom.fuse_pos _ _ _ _ _ _ q162 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q160
                                                                                   have q164 := Oom.fuse_neg _ _ _ _ _ _ q19 rfl rfl rfl false false q163
                                                                                   have q165 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q8 (Oom.dot (Int.negSucc 999999999999999999)
                                                                                     (Oom.V c.dJ) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q164
                                                                                   have q166 := Oom.fuse_cancel _ _ _ _ _ _ q41 q8 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                   have q167 := Oom.fuse_both _ _ _ _ _ _ q166 Oom.dotU
                                                                                     (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                                     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                                     (Int.ofNat 0) rfl
                                                                                   have q168 := Oom.fuse_pos _ _ _ _ _ _ q167 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero
                                                                                     (Oom.FM.Forward.toHolds _ _ q165)
                                                                                   have q169 := Oom.fuse_neg _ _ _ _ _ _ q15 rfl rfl rfl false false q168
                                                                                   have q170 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q10 q169)
                                                                                   have q171 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1)
                                                                                     (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                                   have q172 := Oom.fuse_cancel _ _ _ _ _ _ q171 q3 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                   have q173 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                                   have q174 := Oom.fuse_both _ _ _ _ _ _ q172 Oom.dotU (Int.ofNat 0)
                                                                                     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                                     (Int.negSucc 0) q173
                                                                                   have q175 := Oom.fuse_pos _ _ _ _ _ _ q174 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false
                                                                                     (Int.negSucc 0) rfl) q170
                                                                                   let q177 := Oom.L (Scale.extFill c)
                                                                                   have q180 := Oom.fuse_right _ _ _ _ _ _ q11 q3 (Int.negSucc 1) (Int.ofNat 2) rfl
                                                                                   have q181 := Oom.fuse_left _ _ _ _ _ _ q180 q177 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                   have q182 := Oom.fuse_cancel _ _ _ _ _ _ q181 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                   have q183 := Oom.fuse_both _ _ _ _ _ _ q182 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                                   let q185 := c.T ^ 2
                                                                                   let q186 := c.r ^ shield 1000
                                                                                   let q187 := q185 / q186
                                                                                   let q188 := Oom.L (q185 - q187)
                                                                                   have q190 := fun (q184 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q177 (Oom.dot (Int.negSucc 0) q188 Oom.dotZ)))) =>
                                                                                     Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q188 q177 _ _ rfl) q184)
                                                                                   let q192 := Oom.L q185
                                                                                   let q193 := Oom.dot (Int.negSucc 0) q192 Oom.dotZ
                                                                                   let q195 := Oom.L q187
                                                                                   have q197 := fun (q191 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q188 q193))) (q194 : Oom.Miss true (Oom.dot
                                                                                     (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q195 q193))) => And.left (@Oom.Laws.L_sub_lo q185 q187 _ rfl) q191 (@Oom.Order.restore _ _ _ _
                                                                                     (@Oom.Order.step _ _ q192 q195 _ q193 rfl) q194)
                                                                                   have q198 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ q185) _ (@Eq.refl ℕ 2) (@Eq.refl Bool true)
                                                                                   have q199 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2)
                                                                                   have q200 := Oom.fuse_right _ _ _ _ _ _ q199 q3 (Int.negSucc 1) (Int.ofNat 1) rfl
                                                                                   let q201 := Oom.L c.T
                                                                                   have q202 := Oom.fuse_left _ _ _ _ _ _ q200 q201 (Int.negSucc 1) (Int.negSucc 0) rfl
                                                                                   have q203 := Oom.fuse_cancel _ _ _ _ _ _ q202 q192 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                   have q204 := Oom.fuse_both _ _ _ _ _ _ q203 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                   let q206 := Oom.L (2 ^ c.dT)
                                                                                   have q208 := fun (q205 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q201 (Oom.dot (Int.negSucc 0) q206 Oom.dotZ)))) =>
                                                                                     Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.T_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q206 q201 _ _ rfl) q205)
                                                                                   have q209 := Oom.fuse_right _ _ _ _ _ _ q11 q3 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                   have q210 := Oom.fuse_left _ _ _ _ _ _ q209 q206 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                   have q211 := Oom.fuse_cancel _ _ _ _ _ _ q210 q201 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                   have q212 := Oom.fuse_both _ _ _ _ _ _ q211 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                   have q213 := Oom.fuse_cancel _ _ _ _ _ _ q41 q3 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                   have q214 := Oom.fuse_cancel _ _ _ _ _ _ q213 q206 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                   have q215 := Oom.fuse_both _ _ _ _ _ _ q214 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                   have q216 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q206 (Oom.dot (Int.negSucc 0) q3 Oom.dotZ)))
                                                                                     (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dT)))
                                                                                   have q217 := Oom.fuse_pos _ _ _ _ _ _ q215 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q216
                                                                                   have q218 := Oom.fuse_neg _ _ _ _ _ _ q212 rfl rfl rfl false false q217
                                                                                   have q219 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q208 q218)
                                                                                   have q220 := Oom.fuse_cancel _ _ _ _ _ _ q213 q201 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                   have q221 := Oom.fuse_both _ _ _ _ _ _ q220 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                   have q222 := Oom.fuse_pos _ _ _ _ _ _ q221 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q219
                                                                                   have q223 := Oom.fuse_neg _ _ _ _ _ _ q204 rfl rfl rfl false false q222
                                                                                   have q224 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q192 (Oom.dot
                                                                                     (Int.negSucc 1) q201 Oom.dotZ)))) _ q198 q223
                                                                                   have q225 := Oom.fuse_cancel _ _ _ _ _ _ q41 q3 (Int.ofNat 2) (Int.negSucc 1) rfl
                                                                                   have q226 := Oom.fuse_cancel _ _ _ _ _ _ q225 q192 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                   have q227 := Oom.fuse_both _ _ _ _ _ _ q226 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                   have q228 := Oom.fuse_pos _ _ _ _ _ _ q227 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero
                                                                                     (Oom.FM.Forward.toHolds _ _ q224)
                                                                                   have q229 := Oom.fuse_left _ _ _ _ _ _ q180 q192 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                   have q230 := Oom.fuse_cancel _ _ _ _ _ _ q229 q188 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                   have q231 := Oom.fuse_both _ _ _ _ _ _ q230 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                   have q232 := Oom.fuse_neg _ _ _ _ _ _ q231 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q228
                                                                                   have q233 := Oom.fuse_right _ _ _ _ _ _ q41 q3 (Int.ofNat 2) (Int.ofNat 2) rfl
                                                                                   have q234 := Oom.fuse_left _ _ _ _ _ _ q233 q192 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                   have q235 := Oom.fuse_cancel _ _ _ _ _ _ q234 q195 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                   have q236 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999998)
                                                                                   have q237 := Oom.fuse_both _ _ _ _ _ _ q235 Oom.dotU (Int.ofNat 1) (Int.negSucc 999999999999999999999999999999999999999999999999999999999)
                                                                                     (Int.negSucc 999999999999999999999999999999999999999999999999999999998) q236
                                                                                   have q238 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 999999999999999999999999999999999999999999999999999999999)
                                                                                   have q239 := Oom.fuse_cancel _ _ _ _ _ _ q238 q3 (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                   have q240 := Oom.fuse_cancel _ _ _ _ _ _ q239 q192 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                   have q241 := Oom.fuse_both _ _ _ _ _ _ q240 Oom.dotU (Int.negSucc 999999999999999999999999999999999999999999999999999999998) (Int.ofNat 0)
                                                                                     (Int.negSucc 0) q236
                                                                                   have q242 := Oom.fuse_pos _ _ _ _ _ _ q241 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q224)
                                                                                   let q244 := Oom.L q186
                                                                                   have q247 := fun (q243 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q195 (Oom.dot (Int.negSucc 0) q244 (Oom.dot
                                                                                     (Int.ofNat 1) q192 Oom.dotZ))))) (q245 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q195 Oom.dotZ))) => And.left
                                                                                     (Oom.Laws.L_div_up _ _ _ (@Eq.refl ℕ q187)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q195 _ _ _
                                                                                     (@Oom.Order.step _ _ q192 q244 _ _ rfl) rfl) q243) q245
                                                                                   have q248 := Oom.fuse_right _ _ _ _ _ _ q11 q3 (Int.ofNat 2) (Int.negSucc 1) rfl
                                                                                   have q249 := Oom.fuse_left _ _ _ _ _ _ q248 q192 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                   have q250 := Oom.fuse_left _ _ _ _ _ _ q249 q244 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                   have q251 := Oom.fuse_cancel _ _ _ _ _ _ q250 q195 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                   have q252 := Oom.fuse_both _ _ _ _ _ _ q251 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999)
                                                                                     (Int.ofNat 1000000000000000000000000000000000000000000000000000000000) rfl
                                                                                   have q253 := Oom.fuse_left _ _ _ _ _ _ q41 q3 (Int.negSucc 1) (Int.negSucc 1) rfl
                                                                                   have q254 := Oom.fuse_left _ _ _ _ _ _ q253 q192 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                   have q255 := Oom.fuse_cancel _ _ _ _ _ _ q254 q244 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                   have q256 := Oom.fuse_both _ _ _ _ _ _ q255 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000)
                                                                                     (Int.negSucc 999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                   have q257 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ q185) _ (@Eq.refl ℕ 2) (@Eq.refl Bool true)
                                                                                   have q258 := Oom.fuse_right _ _ _ _ _ _ q199 q3 (Int.ofNat 2) (Int.negSucc 0) rfl
                                                                                   have q259 := Oom.fuse_left _ _ _ _ _ _ q258 q201 (Int.ofNat 2) (Int.ofNat 1) rfl
                                                                                   have q260 := Oom.fuse_cancel _ _ _ _ _ _ q259 q192 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                   have q261 := Oom.fuse_both _ _ _ _ _ _ q260 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                   have q262 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.T_eq c))
                                                                                   have q263 := Oom.fuse_right _ _ _ _ _ _ q11 q3 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                   have q264 := Oom.fuse_left _ _ _ _ _ _ q263 q206 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                   have q265 := Oom.fuse_cancel _ _ _ _ _ _ q264 q201 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                   have q266 := Oom.fuse_both _ _ _ _ _ _ q265 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                   have q267 := Oom.fuse_cancel _ _ _ _ _ _ q41 q3 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                   have q268 := Oom.fuse_cancel _ _ _ _ _ _ q267 q206 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                   have q269 := Oom.fuse_both _ _ _ _ _ _ q268 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                   have q270 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q206 (Oom.dot (Int.ofNat 1) q3 Oom.dotZ)))
                                                                                     (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dT)))
                                                                                   have q271 := Oom.fuse_pos _ _ _ _ _ _ q269 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q270
                                                                                   have q272 := Oom.fuse_neg _ _ _ _ _ _ q266 rfl rfl rfl false false q271
                                                                                   have q273 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q201 (Oom.dot
                                                                                     (Int.ofNat 1) q206 Oom.dotZ)))) _ q262 q272
                                                                                   have q274 := Oom.fuse_cancel _ _ _ _ _ _ q267 q201 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                   have q275 := Oom.fuse_both _ _ _ _ _ _ q274 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                   have q276 := Oom.fuse_pos _ _ _ _ _ _ q275 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero
                                                                                     (Oom.FM.Forward.toHolds _ _ q273)
                                                                                   have q277 := Oom.fuse_neg _ _ _ _ _ _ q261 rfl rfl rfl false false q276
                                                                                   have q278 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2)
                                                                                     (Int.ofNat 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                                                   have q279 := Oom.fuse_cancel _ _ _ _ _ _ q278 q3 (Int.negSucc 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                   have q280 := @Eq.refl ℤ (Int.negSucc 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                                   have q281 := Oom.fuse_both _ _ _ _ _ _ q279 Oom.dotU (Int.negSucc 0)
                                                                                     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                                     (Int.negSucc 0) q280
                                                                                   have q282 := Oom.fuse_pos _ _ _ _ _ _ q281 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q170
                                                                                   have q283 := Oom.fuse_cancel _ _ _ _ _ _ q248 q192 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                   have q284 := Oom.fuse_both _ _ _ _ _ _ q283 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                                   have q285 := Oom.fuse_neg _ _ _ _ _ _ q284 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q282
                                                                                   have q286 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q192 (Oom.dot (Int.ofNat 2) q201 Oom.dotZ))))
                                                                                     (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q193)) _ q257 q277 q285
                                                                                   have q287 := Oom.fuse_cancel _ _ _ _ _ _ q41 q3 (Int.negSucc 1) (Int.ofNat 2) rfl
                                                                                   have q288 := Oom.fuse_cancel _ _ _ _ _ _ q287 q192 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                   have q289 := Oom.fuse_both _ _ _ _ _ _ q288 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                   have q290 := Oom.fuse_pos _ _ _ _ _ _ q289 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero
                                                                                     (Oom.FM.Forward.toHolds _ _ q286)
                                                                                   have q291 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ q186) _ (shield_eq 1000) (@Eq.refl Bool true)
                                                                                   have q292 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000)
                                                                                   have q293 := Oom.fuse_left _ _ _ _ _ _ q292 (Oom.L c.r) (Int.negSucc 999) (Int.negSucc 0) rfl
                                                                                   have q294 := Oom.fuse_cancel _ _ _ _ _ _ q293 q244 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                   have q295 := Oom.fuse_both _ _ _ _ _ _ q294 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999)
                                                                                     (Int.ofNat 1000000000000000000000000000000000000000000000000000000) rfl
                                                                                   let q297 := Oom.L (2 ^ c.R)
                                                                                   have q299 := fun (q296 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.r) (Oom.dot (Int.negSucc 0) q297 Oom.dotZ)))) =>
                                                                                     Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.r_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q297 _ _ _ rfl) q296)
                                                                                   have q300 := Oom.fuse_left _ _ _ _ _ _ q11 q37 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                   have q301 := Oom.fuse_cancel _ _ _ _ _ _ q300 q297 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                   have q302 := Oom.fuse_both _ _ _ _ _ _ q301 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                                                     (Int.ofNat 1000000000000000000000000000000000000000000000000000000) rfl
                                                                                   have q303 := Oom.fuse_neg _ _ _ _ _ _ q302 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q95
                                                                                   have q304 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q297 (Oom.dot (Int.negSucc 0) q37 Oom.dotZ)))) _
                                                                                     (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.R))) q303
                                                                                   have q305 := Oom.fuse_cancel _ _ _ _ _ _ q41 q297 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                   have q306 := Oom.fuse_both _ _ _ _ _ _ q305 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                                                     (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                                                   have q307 := Oom.fuse_pos _ _ _ _ _ _ q306 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero
                                                                                     (Oom.FM.Forward.toHolds _ _ q304)
                                                                                   have q308 := Oom.fuse_left _ _ _ _ _ _ q11 q297 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                   have q309 := Oom.fuse_cancel _ _ _ _ _ _ q308 (Oom.L c.r) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                   have q310 := Oom.fuse_both _ _ _ _ _ _ q309 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                                                     (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q81
                                                                                   have q311 := Oom.fuse_neg _ _ _ _ _ _ q310 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q307
                                                                                   have q312 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q299 q311)
                                                                                   have q313 := Oom.fuse_cancel _ _ _ _ _ _ q41 (Oom.L c.r) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                   have q314 := Oom.fuse_both _ _ _ _ _ _ q313 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                                                     (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                                                   have q315 := Oom.fuse_pos _ _ _ _ _ _ q314 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q312
                                                                                   have q316 := Oom.fuse_neg _ _ _ _ _ _ q295 rfl rfl rfl false false q315
                                                                                   have q317 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q244 (Oom.dot (Int.negSucc 999)
                                                                                     (Oom.L c.r) Oom.dotZ)))) _ q291 q316
                                                                                   have q318 := Oom.fuse_pos _ _ _ _ _ _ q256 rfl rfl rfl true _ q290 (Oom.FM.Forward.toHolds _ _ q317)
                                                                                   have q319 := Oom.fuse_neg _ _ _ _ _ _ q252 rfl rfl rfl false false q318
                                                                                   have q320 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2)
                                                                                     (Int.ofNat 1999999999999999999999999999999999999999999999999999999999999999999999999999999999999999000000000000000000000000000000000000000000000000000000001)
                                                                                   have q321 := Oom.fuse_cancel _ _ _ _ _ _ q320 q3 (Int.negSucc 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                   have q322 := @Eq.refl ℤ (Int.negSucc 1999999999999999999999999999999999999999999999999999999999999999999999999999999999999999000000000000000000000000000000000000000000000000000000000)
                                                                                   have q323 := Oom.fuse_both _ _ _ _ _ _ q321 Oom.dotU (Int.ofNat 999999999999999999999999999999999999999999999999999999999)
                                                                                     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                                     (Int.negSucc 0) q322
                                                                                   have q324 := Oom.fuse_pos _ _ _ _ _ _ q323 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q170
                                                                                   have q325 := Oom.fuse_cancel _ _ _ _ _ _ q248 q195 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                   have q326 := Oom.fuse_both _ _ _ _ _ _ q325 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999)
                                                                                     (Int.ofNat 999999999999999999999999999999999999999999999999999999999) rfl
                                                                                   have q327 := Oom.fuse_neg _ _ _ _ _ _ q326 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q324
                                                                                   have q328 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q247 q319 q327)
                                                                                   have q329 := Oom.fuse_pos _ _ _ _ _ _ q237 rfl rfl rfl true _ q242 q328
                                                                                   have q330 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q188 (Oom.dot
                                                                                     (Int.negSucc 1) q3 Oom.dotZ)))) _ q329
                                                                                   have q331 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q197 q232 q330)
                                                                                   have q332 := Oom.fuse_cancel _ _ _ _ _ _ q225 q188 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                   have q333 := Oom.fuse_both _ _ _ _ _ _ q332 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                                                   have q334 := Oom.fuse_pos _ _ _ _ _ _ q333 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q331
                                                                                   have q335 := Oom.fuse_left _ _ _ _ _ _ q180 q188 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                   have q336 := Oom.fuse_cancel _ _ _ _ _ _ q335 q177 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                   have q337 := Oom.fuse_both _ _ _ _ _ _ q336 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                                   have q338 := Oom.fuse_neg _ _ _ _ _ _ q337 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q334
                                                                                   have q339 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q190 q338)
                                                                                   have q340 := Oom.fuse_cancel _ _ _ _ _ _ q225 q177 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                   have q341 := Oom.fuse_both _ _ _ _ _ _ q340 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                                                   have q342 := Oom.fuse_pos _ _ _ _ _ _ q341 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q339
                                                                                   have q343 := Oom.fuse_neg _ _ _ _ _ _ q183 rfl rfl rfl false false q342
                                                                                   have q346 := fun (q1 : Nat.le (Scale.extFill c) 0) => have q179 := (fun (q176 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1)
                                                                                     (Oom.L 0) (Oom.dot (Int.negSucc 0) q177 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ q1 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q177 _ _ _ rfl) q176) :);
                                                                                     have q344 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q179 q343) :);
                                                                                     have q345 := (Oom.fuse_pos _ _ _ _ _ _ q6 rfl rfl rfl false _ q175 q344 :); (Oom.Laws.L_zeroRow _ rfl q345 :)
                                                                                   exact Nat.lt_of_not_ge q346)⟩)

/-- Exterior chunk address. -/
def input (j : f.Jack) : c.Outer :=
  ((socket a v j).getD (dummy c, 0)).1

/-- Address by input name. -/
def sources : f.Name → Ref c :=
  concat (fun _ => inner (k.s.p.loc v)) <|
    concat (fun p => inner (k.p.loc (arc a v p).1)) <|
      concat (fun j => outer (input a v j))
        (fun r => inner (addr a (arc a v r.1) r.2))

/-- Evaluation job for a base. -/
def job (key : Panel f → c.TaskKey) (a : f.Front) (v : f.B) :=
  (panel a v).ports.job (key (panel a v)) (k.sources a v)

lemma input_ok (j) (o t) (h : socket a v j = some (o, t)) :
    j ∈ (panel a v).wired ∧ input a v j = o ∧ (panel a v).ext j = some t := by
  simp [input, panel, h, Panel.wired]

lemma wired (j) (h : j ∈ (panel a v).wired) :
    ∃ t, socket a v j = some (input a v j, t) := by
  cases e : socket a v j with
  | none => simp [panel, Panel.wired, e] at h
  | some u => exact ⟨u.2, by simp [input, e]⟩

lemma hits {A : Type} (s : Finset A) {n} (loc : A → c.Page × Fin n) (inj : Set.InjOn loc ↑s)
    (p : c.Page) : (∑ i ∈ s, if (loc i).1 = p then 1 else 0) ≤ n := by
  rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  refine le_trans (card_le_card_of_injOn (fun i => (loc i).2) (fun _ _ => mem_univ _) ?_) (by simp)
  intro i hi j hj e
  obtain ⟨hi, pi⟩ := mem_filter.mp hi
  obtain ⟨hj, pj⟩ := mem_filter.mp hj
  exact inj hi hj (Prod.ext (pi.trans pj.symm) e)

namespace Point

variable {k : Index f} (x : k.Point) (p : c.Page)

lemma arc_inj (s : f.Side) : Function.Injective (fun v => (arc x.front v s).1) := by
  by_cases h : s.2
  · simp only [arc, origin, h, if_true]
    have left : Function.LeftInverse (fun v => (x.front.1.graph.dart v (rev s)).1)
        (fun v => (x.front.1.graph.dart v s).1) :=
      fun v => congrArg Prod.fst (x.ok.1.good.1 s (v, 0))
    exact left.injective
  · simp only [arc, origin, if_neg h]; exact Function.injective_id (α := f.B)

/-- Charge exterior uses at most one exterior fill, by line thinness. -/
lemma hits_line :
    (∑ v, ∑ j ∈ (panel x.front v).wired, if (input x.front v j).1 = p then 1 else 0) ≤
      c.extFill := by
  rw [sum_sigma']
  apply hits _ (fun i : (Σ _ : f.B, f.Jack) => input x.front i.1 i.2)
  rintro ⟨v, j⟩ h ⟨v', j'⟩ h' e
  obtain ⟨_, hw⟩ := wired x.front v j (mem_sigma.mp h).2
  obtain ⟨_, hw'⟩ := wired x.front v' j' (mem_sigma.mp h').2
  change input x.front v j = input x.front v' j' at e
  rw [e] at hw
  cases show (v, j) = (v', j') from x.ok.1.thin.base hw hw'
  rfl

/-- Charge cable uses at most one inner fill per side, by allocation injectivity. -/
lemma hits_plug (s : f.Side) :
    (∑ v, ∑ i ∈ Iio ((panel x.front v).want s),
        if (addr x.front (arc x.front v s) i).1 = p then 1 else 0) ≤ c.innerFill := by
  rw [sum_sigma']
  apply hits _ (fun i : (Σ _ : f.B, Part c) => addr x.front (arc x.front i.1 s) i.2)
  rintro ⟨v, j⟩ h ⟨v', j'⟩ h' e
  have g : j < chunks x.front (arc x.front v s) := mem_Iio.mp (mem_sigma.mp h).2
  have g' : j' < chunks x.front (arc x.front v' s) := mem_Iio.mp (mem_sigma.mp h').2
  obtain ⟨he, rfl⟩ := x.addr_inj g g' e
  rw [x.arc_inj s (congrArg Prod.fst he)]

lemma uses (key) : (∑ v, (k.job key x.front v).uses p) ≤
    c.extFill + c.T ^ 2 / c.r ^ ⌜1500⌝ := by
  let b := ∑ _s : f.Side, c.innerFill
  have h : strip c + b + c.extFill + b ≤ c.extFill + c.T ^ 2 / c.r ^ ⌜1500⌝ := by
    have : strip c + b + b ≤ c.T ^ 2 / c.r ^ ⌜1500⌝ := by (set_option backward.isDefEq.respectTransparency false in
                                                           let q2 := c.T ^ 2
                                                           let q3 := c.r ^ shield 1500
                                                           let q4 := q2 / q3
                                                           let q5 := strip c + b + b
                                                           have q6 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q5))
                                                           have q7 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                           let q8 := Oom.V c.M
                                                           have q9 := Oom.fuse_right _ _ _ _ _ _ q7 q8 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                           let q10 := Oom.V c.R
                                                           have q11 := Oom.fuse_right _ _ _ _ _ _ q9 q10 (Int.negSucc 1999) (Int.ofNat 2000) rfl
                                                           let q12 := Oom.V c.dT
                                                           have q13 := Oom.fuse_right _ _ _ _ _ _ q11 q12 (Int.ofNat 2) (Int.negSucc 1) rfl
                                                           let q14 := Oom.L (strip c + b)
                                                           have q15 := Oom.fuse_left _ _ _ _ _ _ q13 q14 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           let q16 := Oom.L q5
                                                           have q17 := Oom.fuse_cancel _ _ _ _ _ _ q15 q16 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                           have q18 := Oom.fuse_both _ _ _ _ _ _ q17 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) rfl
                                                           have q19 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                           have q20 := Oom.fuse_cancel _ _ _ _ _ _ q19 q8 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                           have q21 := Oom.fuse_cancel _ _ _ _ _ _ q20 q10 (Int.ofNat 2000) (Int.negSucc 1999) rfl
                                                           have q22 := Oom.fuse_cancel _ _ _ _ _ _ q21 q12 (Int.negSucc 1) (Int.ofNat 2) rfl
                                                           have q23 := Oom.fuse_cancel _ _ _ _ _ _ q22 q14 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                           have q24 := Oom.fuse_both _ _ _ _ _ _ q23 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                                                           have q25 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (strip c + b))
                                                           have q26 := Oom.fuse_left _ _ _ _ _ _ q19 q8 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                           have q27 := Oom.fuse_both _ _ _ _ _ _ q26 q10 (Int.ofNat 2000) (Int.negSucc 12999999999999999999999999999999999999999999999999999999)
                                                             (Int.negSucc 12999999999999999999999999999999999999999999999999997999) rfl
                                                           have q28 := Oom.fuse_cancel _ _ _ _ _ _ q27 q12 (Int.negSucc 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 0))
                                                           let q29 := Oom.L (strip c)
                                                           have q30 := Oom.fuse_cancel _ _ _ _ _ _ q28 q29 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q31 := Oom.fuse_both _ _ _ _ _ _ q30 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                           have q32 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 12999999999999999999999999999999999999999999999999998000) (Int.ofNat 1)
                                                           have q33 := @Eq.refl ℤ (Int.negSucc 12999999999999999999999999999999999999999999999999998000000000000000000000000000000000000000)
                                                           have q34 := Oom.fuse_both _ _ _ _ _ _ q32 q8 (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999)
                                                             (Int.negSucc 12999999999999999999999999999999999999999999999999998000000000000000000000000000000000000000) q33
                                                           have q35 := Oom.fuse_cancel _ _ _ _ _ _ q34 q10 (Int.negSucc 12999999999999999999999999999999999999999999999999997999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q36 := Oom.fuse_both _ _ _ _ _ _ q35 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                           have q39 := fun (q37 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q8 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) =>
                                                             Oom.Laws.V_le _ _ (Scale.M_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q8 _ _ rfl) q37)
                                                           have q40 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                                                           have q41 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q40)
                                                           have q42 := Oom.fuse_cancel _ _ _ _ _ _ q19 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                           have q43 := Oom.fuse_both _ _ _ _ _ _ q42 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                                           have q44 := Oom.fuse_pos _ _ _ _ _ _ q43 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q41
                                                           have q45 := Oom.fuse_left _ _ _ _ _ _ q7 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                           have q46 := Oom.fuse_cancel _ _ _ _ _ _ q45 q8 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           have q47 := Oom.fuse_both _ _ _ _ _ _ q46 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
                                                           have q48 := Oom.fuse_neg _ _ _ _ _ _ q47 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q44
                                                           have q49 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q39 q48)
                                                           have q50 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 12999999999999999999999999999999999999999999999999998000000000000000000000000000000000000001)
                                                             (Int.ofNat 12999999999999999999999999999999999999999999999999998000000000000000000000000000000000000001000000000000000001)
                                                           have q51 := Oom.fuse_cancel _ _ _ _ _ _ q50 q8 (Int.negSucc 12999999999999999999999999999999999999999999999999998000000000000000000000000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ
                                                             (Int.ofNat 0))
                                                           have q52 := @Eq.refl ℤ (Int.negSucc 12999999999999999999999999999999999999999999999999998000000000000000000000000000000000000001000000000000000000)
                                                           have q53 := Oom.fuse_both _ _ _ _ _ _ q51 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q52
                                                           have q54 := Oom.fuse_pos _ _ _ _ _ _ q53 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q49
                                                           let q56 := Oom.V (shield 1000000000000000000 * c.R0)
                                                           have q58 := fun (q55 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q10 (Oom.dot (Int.negSucc 0) q56 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R_lower c)
                                                             (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q56 q10 _ _ rfl) q55)
                                                           have q59 := Oom.fuse_right _ _ _ _ _ _ q7 q8 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                                                           have q60 := Oom.fuse_left _ _ _ _ _ _ q59 q56 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                           have q61 := Oom.fuse_cancel _ _ _ _ _ _ q60 q10 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q62 := Oom.fuse_both _ _ _ _ _ _ q61 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q63 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                                                           have q64 := Oom.fuse_right _ _ _ _ _ _ q63 q8 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                           have q65 := Oom.fuse_left _ _ _ _ _ _ q64 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                           have q66 := Oom.fuse_cancel _ _ _ _ _ _ q65 q56 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q67 := Oom.fuse_both _ _ _ _ _ _ q66 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                           let q69 := Oom.V (shield 1000000000000000000 * c.M)
                                                           have q71 := fun (q68 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) q69 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                             (Scale.R0_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q69 _ _ _ rfl) q68)
                                                           have q72 := Oom.fuse_right _ _ _ _ _ _ q7 q8 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                           have q73 := Oom.fuse_left _ _ _ _ _ _ q72 q69 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                           have q74 := Oom.fuse_cancel _ _ _ _ _ _ q73 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q75 := Oom.fuse_both _ _ _ _ _ _ q74 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q76 := Oom.fuse_cancel _ _ _ _ _ _ q19 q8 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                                           have q77 := Oom.fuse_cancel _ _ _ _ _ _ q76 q69 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                           have q78 := Oom.fuse_both _ _ _ _ _ _ q77 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q79 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q69 (Oom.dot (Int.negSucc 999999999999999999) q8 Oom.dotZ)))
                                                             (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                                           have q80 := Oom.fuse_pos _ _ _ _ _ _ q78 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q79
                                                           have q81 := Oom.fuse_neg _ _ _ _ _ _ q75 rfl rfl rfl false false q80
                                                           have q82 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q71 q81)
                                                           have q83 := Oom.fuse_cancel _ _ _ _ _ _ q76 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                           have q84 := Oom.fuse_both _ _ _ _ _ _ q83 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q85 := Oom.fuse_pos _ _ _ _ _ _ q84 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q82
                                                           have q86 := Oom.fuse_neg _ _ _ _ _ _ q67 rfl rfl rfl false false q85
                                                           have q87 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q56 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R0) Oom.dotZ)))) _
                                                             (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q86
                                                           have q88 := Oom.fuse_cancel _ _ _ _ _ _ q19 q8 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
                                                           have q89 := Oom.fuse_cancel _ _ _ _ _ _ q88 q56 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                           have q90 := Oom.fuse_both _ _ _ _ _ _ q89 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q91 := Oom.fuse_pos _ _ _ _ _ _ q90 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q87)
                                                           have q92 := Oom.fuse_neg _ _ _ _ _ _ q62 rfl rfl rfl false false q91
                                                           have q93 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q58 q92)
                                                           have q94 := Oom.fuse_pos _ _ _ _ _ _ q36 rfl rfl rfl true _ q54 q93
                                                           have q95 := Oom.fuse_right _ _ _ _ _ _ q7 q10 (Int.negSucc 12999999999999999999999999999999999999999999999999999999)
                                                             (Int.ofNat 13000000000000000000000000000000000000000000000000000000) rfl
                                                           have q96 := Oom.fuse_right _ _ _ _ _ _ q95 q12 (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                           let q97 := Oom.L (q2 / c.p ^ 13)
                                                           have q98 := Oom.fuse_left _ _ _ _ _ _ q96 q97 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                           have q99 := Oom.fuse_cancel _ _ _ _ _ _ q98 q29 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q100 := Oom.fuse_both _ _ _ _ _ _ q99 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                           have q101 := Oom.fuse_cancel _ _ _ _ _ _ q19 q10 (Int.ofNat 13000000000000000000000000000000000000000000000000000000)
                                                             (Int.negSucc 12999999999999999999999999999999999999999999999999999999) rfl
                                                           have q102 := Oom.fuse_cancel _ _ _ _ _ _ q101 q12 (Int.negSucc 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q103 := Oom.fuse_cancel _ _ _ _ _ _ q102 q97 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q104 := Oom.fuse_both _ _ _ _ _ _ q103 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           let q106 := Oom.L (c.p ^ 13)
                                                           let q107 := Oom.L q2
                                                           let q108 := Oom.dot (Int.ofNat 1) q107 Oom.dotZ
                                                           have q111 := fun (q105 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q97 (Oom.dot (Int.negSucc 0) q106 q108)))) (q109 : Oom.Miss false (Oom.dot
                                                             (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q97 Oom.dotZ))) => And.left (@Oom.Laws.L_div_up q2 _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q97 _ _ _
                                                             (@Oom.Order.step _ _ q107 q106 _ q108 rfl) rfl) q105) q109
                                                           have q112 := Oom.fuse_left _ _ _ _ _ _ q96 q107 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           have q113 := Oom.fuse_left _ _ _ _ _ _ q112 q106 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                           have q114 := Oom.fuse_cancel _ _ _ _ _ _ q113 q97 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q115 := Oom.fuse_both _ _ _ _ _ _ q114 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q116 := Oom.fuse_left _ _ _ _ _ _ q101 q12 (Int.negSucc 1) (Int.negSucc 1) rfl
                                                           have q117 := Oom.fuse_left _ _ _ _ _ _ q116 q107 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                           have q118 := Oom.fuse_cancel _ _ _ _ _ _ q117 q106 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q119 := Oom.fuse_both _ _ _ _ _ _ q118 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q120 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ q2) _ (@Eq.refl ℕ 2) (@Eq.refl Bool true)
                                                           have q121 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2)
                                                           have q122 := Oom.fuse_right _ _ _ _ _ _ q121 q12 (Int.ofNat 2) (Int.negSucc 0) rfl
                                                           let q123 := Oom.L c.T
                                                           have q124 := Oom.fuse_left _ _ _ _ _ _ q122 q123 (Int.ofNat 2) (Int.ofNat 1) rfl
                                                           have q125 := Oom.fuse_cancel _ _ _ _ _ _ q124 q107 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                           have q126 := Oom.fuse_both _ _ _ _ _ _ q125 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                           have q127 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.T_eq c))
                                                           have q128 := Oom.fuse_right _ _ _ _ _ _ q7 q12 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                           let q129 := Oom.L (2 ^ c.dT)
                                                           have q130 := Oom.fuse_left _ _ _ _ _ _ q128 q129 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           have q131 := Oom.fuse_cancel _ _ _ _ _ _ q130 q123 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                           have q132 := Oom.fuse_both _ _ _ _ _ _ q131 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q133 := Oom.fuse_cancel _ _ _ _ _ _ q19 q12 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                           have q134 := Oom.fuse_cancel _ _ _ _ _ _ q133 q129 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                           have q135 := Oom.fuse_both _ _ _ _ _ _ q134 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                           have q136 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q129 (Oom.dot (Int.ofNat 1) q12 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ
                                                             (2 ^ c.dT)))
                                                           have q137 := Oom.fuse_pos _ _ _ _ _ _ q135 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q136
                                                           have q138 := Oom.fuse_neg _ _ _ _ _ _ q132 rfl rfl rfl false false q137
                                                           have q139 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q123 (Oom.dot (Int.ofNat 1) q129 Oom.dotZ)))) _ q127 q138
                                                           have q140 := Oom.fuse_cancel _ _ _ _ _ _ q133 q123 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                           have q141 := Oom.fuse_both _ _ _ _ _ _ q140 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                           have q142 := Oom.fuse_pos _ _ _ _ _ _ q141 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q139)
                                                           have q143 := Oom.fuse_neg _ _ _ _ _ _ q126 rfl rfl rfl false false q142
                                                           have q144 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 1)
                                                           have q145 := Oom.fuse_right _ _ _ _ _ _ q144 q10 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                             (Int.negSucc 1999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                                                           have q146 := Oom.fuse_cancel _ _ _ _ _ _ q145 q12 (Int.negSucc 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q147 := Oom.fuse_both _ _ _ _ _ _ q146 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                           have q148 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                                                           have q149 := @Eq.refl ℤ (Int.negSucc 1999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                           have q150 := Oom.fuse_right _ _ _ _ _ _ q148 q8 (Int.negSucc 999999999999999999999999999999999999)
                                                             (Int.negSucc 1999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q149
                                                           have q151 := Oom.fuse_cancel _ _ _ _ _ _ q150 q10 (Int.negSucc 1999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ
                                                             (Int.ofNat 0))
                                                           have q152 := Oom.fuse_both _ _ _ _ _ _ q151 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                           have q153 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                             (Int.ofNat 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                           have q154 := Oom.fuse_cancel _ _ _ _ _ _ q153 q8
                                                             (Int.negSucc 1999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ
                                                             (Int.ofNat 0))
                                                           have q155 := @Eq.refl ℤ (Int.negSucc 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                           have q156 := Oom.fuse_both _ _ _ _ _ _ q154 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q155
                                                           have q157 := Oom.fuse_pos _ _ _ _ _ _ q156 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q49
                                                           have q158 := Oom.fuse_pos _ _ _ _ _ _ q152 rfl rfl rfl true _ q157 q93
                                                           let q160 := Oom.V (shield 1000000000000000000 * c.dJ)
                                                           have q162 := fun (q159 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q12 (Oom.dot (Int.negSucc 0) q160 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dT_lower c)
                                                             (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q160 q12 _ _ rfl) q159)
                                                           have q163 := Oom.fuse_right _ _ _ _ _ _ q7 q10 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                             (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) rfl
                                                           have q164 := Oom.fuse_left _ _ _ _ _ _ q163 q160 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                           have q165 := Oom.fuse_cancel _ _ _ _ _ _ q164 q12 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q166 := Oom.fuse_both _ _ _ _ _ _ q165 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q167 := Oom.fuse_right _ _ _ _ _ _ q63 q10 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                             (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) rfl
                                                           have q168 := Oom.fuse_left _ _ _ _ _ _ q167 (Oom.V c.dJ) (Int.negSucc 999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
                                                           have q169 := Oom.fuse_cancel _ _ _ _ _ _ q168 q160 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q170 := Oom.fuse_both _ _ _ _ _ _ q169 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           let q172 := Oom.V (shield 1000000000000000000 * c.dp)
                                                           have q174 := fun (q171 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dJ) (Oom.dot (Int.negSucc 0) q172 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                             (Scale.dJ_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q172 _ _ _ rfl) q171)
                                                           have q175 := Oom.fuse_right _ _ _ _ _ _ q7 q10 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                             (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) rfl
                                                           have q176 := Oom.fuse_left _ _ _ _ _ _ q175 q172 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                           have q177 := Oom.fuse_cancel _ _ _ _ _ _ q176 (Oom.V c.dJ) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q178 := Oom.fuse_both _ _ _ _ _ _ q177 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q179 := Oom.fuse_right _ _ _ _ _ _ q63 q10 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                             (Int.ofNat 1000000000000000000000000000000000000000000000000000000) rfl
                                                           let q180 := Oom.V c.dp
                                                           have q181 := Oom.fuse_left _ _ _ _ _ _ q179 q180 (Int.negSucc 999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
                                                           have q182 := Oom.fuse_cancel _ _ _ _ _ _ q181 q172 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q183 := Oom.fuse_both _ _ _ _ _ _ q182 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           let q185 := Oom.V (shield 1000000000000000000 * c.S)
                                                           have q187 := fun (q184 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q180 (Oom.dot (Int.negSucc 0) q185 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                             (Scale.dp_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q185 q180 _ _ rfl) q184)
                                                           have q188 := Oom.fuse_right _ _ _ _ _ _ q7 q10 (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                             (Int.ofNat 1000000000000000000000000000000000000000000000000000000) rfl
                                                           have q189 := Oom.fuse_left _ _ _ _ _ _ q188 q185 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                           have q190 := Oom.fuse_cancel _ _ _ _ _ _ q189 q180 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q191 := Oom.fuse_both _ _ _ _ _ _ q190 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q192 := Oom.fuse_right _ _ _ _ _ _ q63 q10 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                                                           have q193 := Oom.fuse_left _ _ _ _ _ _ q192 (Oom.V c.S) (Int.negSucc 999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
                                                           have q194 := Oom.fuse_cancel _ _ _ _ _ _ q193 q185 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q195 := Oom.fuse_both _ _ _ _ _ _ q194 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           let q197 := Oom.V (shield 1000000000000000000 * c.dS)
                                                           have q199 := fun (q196 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.S) (Oom.dot (Int.negSucc 0) q197 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                             (Scale.S_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q197 _ _ _ rfl) q196)
                                                           have q200 := Oom.fuse_right _ _ _ _ _ _ q7 q10 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                                                           have q201 := Oom.fuse_left _ _ _ _ _ _ q200 q197 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                           have q202 := Oom.fuse_cancel _ _ _ _ _ _ q201 (Oom.V c.S) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q203 := Oom.fuse_both _ _ _ _ _ _ q202 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q204 := Oom.fuse_right _ _ _ _ _ _ q63 q10 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                           have q205 := Oom.fuse_left _ _ _ _ _ _ q204 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                           have q206 := Oom.fuse_cancel _ _ _ _ _ _ q205 q197 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q207 := Oom.fuse_both _ _ _ _ _ _ q206 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           let q209 := Oom.V (shield 1000000000000000000 * c.R)
                                                           have q211 := fun (q208 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) q209 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                             (Scale.dS_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q209 _ _ _ rfl) q208)
                                                           have q212 := Oom.fuse_right _ _ _ _ _ _ q7 q10 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                           have q213 := Oom.fuse_left _ _ _ _ _ _ q212 q209 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                           have q214 := Oom.fuse_cancel _ _ _ _ _ _ q213 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q215 := Oom.fuse_both _ _ _ _ _ _ q214 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q216 := Oom.fuse_cancel _ _ _ _ _ _ q19 q10 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                                           have q217 := Oom.fuse_cancel _ _ _ _ _ _ q216 q209 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                           have q218 := Oom.fuse_both _ _ _ _ _ _ q217 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q219 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q209 (Oom.dot (Int.negSucc 999999999999999999) q10 Oom.dotZ)))
                                                             (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                                           have q220 := Oom.fuse_pos _ _ _ _ _ _ q218 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q219
                                                           have q221 := Oom.fuse_neg _ _ _ _ _ _ q215 rfl rfl rfl false false q220
                                                           have q222 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q211 q221)
                                                           have q223 := Oom.fuse_cancel _ _ _ _ _ _ q216 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                           have q224 := Oom.fuse_both _ _ _ _ _ _ q223 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q225 := Oom.fuse_pos _ _ _ _ _ _ q224 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q222
                                                           have q226 := Oom.fuse_neg _ _ _ _ _ _ q207 rfl rfl rfl false false q225
                                                           have q227 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q197 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dS) Oom.dotZ)))) _
                                                             (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q226
                                                           have q228 := Oom.fuse_cancel _ _ _ _ _ _ q19 q10 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
                                                           have q229 := Oom.fuse_cancel _ _ _ _ _ _ q228 q197 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                           have q230 := Oom.fuse_both _ _ _ _ _ _ q229 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q231 := Oom.fuse_pos _ _ _ _ _ _ q230 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q227)
                                                           have q232 := Oom.fuse_neg _ _ _ _ _ _ q203 rfl rfl rfl false false q231
                                                           have q233 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q199 q232)
                                                           have q234 := Oom.fuse_cancel _ _ _ _ _ _ q228 (Oom.V c.S) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                           have q235 := Oom.fuse_both _ _ _ _ _ _ q234 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q236 := Oom.fuse_pos _ _ _ _ _ _ q235 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q233
                                                           have q237 := Oom.fuse_neg _ _ _ _ _ _ q195 rfl rfl rfl false false q236
                                                           have q238 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q185 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.S) Oom.dotZ)))) _
                                                             (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q237
                                                           have q239 := Oom.fuse_cancel _ _ _ _ _ _ q19 q10 (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                             (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                                                           have q240 := Oom.fuse_cancel _ _ _ _ _ _ q239 q185 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q241 := Oom.fuse_both _ _ _ _ _ _ q240 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q242 := Oom.fuse_pos _ _ _ _ _ _ q241 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q238)
                                                           have q243 := Oom.fuse_neg _ _ _ _ _ _ q191 rfl rfl rfl false false q242
                                                           have q244 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q187 q243)
                                                           have q245 := Oom.fuse_cancel _ _ _ _ _ _ q239 q180 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                           have q246 := Oom.fuse_both _ _ _ _ _ _ q245 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q247 := Oom.fuse_pos _ _ _ _ _ _ q246 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q244
                                                           have q248 := Oom.fuse_neg _ _ _ _ _ _ q183 rfl rfl rfl false false q247
                                                           have q249 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q172 (Oom.dot (Int.negSucc 999999999999999999) q180 Oom.dotZ)))) _
                                                             (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q248
                                                           have q250 := Oom.fuse_cancel _ _ _ _ _ _ q19 q10 (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                                             (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                                                           have q251 := Oom.fuse_cancel _ _ _ _ _ _ q250 q172 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q252 := Oom.fuse_both _ _ _ _ _ _ q251 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q253 := Oom.fuse_pos _ _ _ _ _ _ q252 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q249)
                                                           have q254 := Oom.fuse_neg _ _ _ _ _ _ q178 rfl rfl rfl false false q253
                                                           have q255 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q174 q254)
                                                           have q256 := Oom.fuse_cancel _ _ _ _ _ _ q250 (Oom.V c.dJ) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                           have q257 := Oom.fuse_both _ _ _ _ _ _ q256 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q258 := Oom.fuse_pos _ _ _ _ _ _ q257 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q255
                                                           have q259 := Oom.fuse_neg _ _ _ _ _ _ q170 rfl rfl rfl false false q258
                                                           have q260 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q160 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dJ) Oom.dotZ)))) _
                                                             (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q259
                                                           have q261 := Oom.fuse_cancel _ _ _ _ _ _ q19 q10 (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                             (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                                                           have q262 := Oom.fuse_cancel _ _ _ _ _ _ q261 q160 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q263 := Oom.fuse_both _ _ _ _ _ _ q262 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q264 := Oom.fuse_pos _ _ _ _ _ _ q263 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q260)
                                                           have q265 := Oom.fuse_neg _ _ _ _ _ _ q166 rfl rfl rfl false false q264
                                                           have q266 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q162 q265)
                                                           have q267 := Oom.fuse_pos _ _ _ _ _ _ q147 rfl rfl rfl true _ q158 q266
                                                           have q268 := Oom.fuse_right _ _ _ _ _ _ q7 q12 (Int.ofNat 2) (Int.negSucc 1) rfl
                                                           have q269 := Oom.fuse_cancel _ _ _ _ _ _ q268 q107 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                           have q270 := Oom.fuse_both _ _ _ _ _ _ q269 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                           have q271 := Oom.fuse_neg _ _ _ _ _ _ q270 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q267
                                                           let q272 := Oom.dot (Int.negSucc 0) q107 Oom.dotZ
                                                           have q273 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q107 (Oom.dot (Int.ofNat 2) q123 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                             (Int.negSucc 0) Oom.dotU q272)) _ q120 q143 q271
                                                           have q274 := Oom.fuse_cancel _ _ _ _ _ _ q19 q12 (Int.negSucc 1) (Int.ofNat 2) rfl
                                                           have q275 := Oom.fuse_cancel _ _ _ _ _ _ q274 q107 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                           have q276 := Oom.fuse_both _ _ _ _ _ _ q275 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                           have q277 := Oom.fuse_pos _ _ _ _ _ _ q276 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q273)
                                                           have q278 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.p ^ 13)) _ (@Eq.refl ℕ 13) (@Eq.refl Bool true)
                                                           have q279 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 13)
                                                           have q280 := Oom.fuse_right _ _ _ _ _ _ q279 q10 (Int.negSucc 12999999999999999999999999999999999999999999999999999999)
                                                             (Int.ofNat 1000000000000000000000000000000000000000000000000000000) rfl
                                                           have q281 := Oom.fuse_left _ _ _ _ _ _ q280 (Oom.L c.p) (Int.negSucc 12) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 12))
                                                           have q282 := Oom.fuse_cancel _ _ _ _ _ _ q281 q106 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q283 := Oom.fuse_both _ _ _ _ _ _ q282 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                           let q285 := Oom.L (2 ^ c.dp)
                                                           have q287 := fun (q284 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.p) (Oom.dot (Int.negSucc 0) q285 Oom.dotZ)))) => Oom.Laws.L_leRow _ _
                                                             (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.p_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q285 _ _ _ rfl) q284)
                                                           have q288 := Oom.fuse_left _ _ _ _ _ _ q188 q180 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                           have q289 := Oom.fuse_cancel _ _ _ _ _ _ q288 q285 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q290 := Oom.fuse_both _ _ _ _ _ _ q289 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q291 := Oom.fuse_neg _ _ _ _ _ _ q290 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q247
                                                           have q292 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q285 (Oom.dot (Int.negSucc 0) q180 Oom.dotZ)))) _ (Oom.Laws.L_powTwo_lo _ _
                                                             (@Eq.refl ℕ (2 ^ c.dp))) q291
                                                           have q293 := Oom.fuse_cancel _ _ _ _ _ _ q239 q285 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                           have q294 := Oom.fuse_both _ _ _ _ _ _ q293 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q295 := Oom.fuse_pos _ _ _ _ _ _ q294 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q292)
                                                           have q296 := Oom.fuse_left _ _ _ _ _ _ q188 q285 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                           have q297 := Oom.fuse_cancel _ _ _ _ _ _ q296 (Oom.L c.p) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q298 := Oom.fuse_both _ _ _ _ _ _ q297 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q299 := Oom.fuse_neg _ _ _ _ _ _ q298 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q295
                                                           have q300 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q287 q299)
                                                           have q301 := Oom.fuse_cancel _ _ _ _ _ _ q239 (Oom.L c.p) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                           have q302 := Oom.fuse_both _ _ _ _ _ _ q301 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q303 := Oom.fuse_pos _ _ _ _ _ _ q302 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q300
                                                           have q304 := Oom.fuse_neg _ _ _ _ _ _ q283 rfl rfl rfl false false q303
                                                           have q305 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q106 (Oom.dot (Int.negSucc 12) (Oom.L c.p) Oom.dotZ)))) _ q278 q304
                                                           have q306 := Oom.fuse_pos _ _ _ _ _ _ q119 rfl rfl rfl true _ q277 (Oom.FM.Forward.toHolds _ _ q305)
                                                           have q307 := Oom.fuse_neg _ _ _ _ _ _ q115 rfl rfl rfl false false q306
                                                           have q308 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1999999999999999999999999999999999987000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                                                           have q309 := @Eq.refl ℤ (Int.negSucc 1999999999999999999999999999999999986999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                           have q310 := Oom.fuse_right _ _ _ _ _ _ q308 q8 (Int.negSucc 999999999999999999999999999999999999)
                                                             (Int.negSucc 1999999999999999999999999999999999986999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q309
                                                           have q311 := Oom.fuse_cancel _ _ _ _ _ _ q310 q10 (Int.negSucc 1999999999999999999999999999999999986999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ
                                                             (Int.ofNat 0))
                                                           have q312 := Oom.fuse_both _ _ _ _ _ _ q311 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                           have q313 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1999999999999999999999999999999999987000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                             (Int.ofNat 1999999999999999999999999999999999987000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                           have q314 := Oom.fuse_cancel _ _ _ _ _ _ q313 q8
                                                             (Int.negSucc 1999999999999999999999999999999999986999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ
                                                             (Int.ofNat 0))
                                                           have q315 := @Eq.refl ℤ (Int.negSucc 1999999999999999999999999999999999987000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                           have q316 := Oom.fuse_both _ _ _ _ _ _ q314 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q315
                                                           have q317 := Oom.fuse_pos _ _ _ _ _ _ q316 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q49
                                                           have q318 := Oom.fuse_pos _ _ _ _ _ _ q312 rfl rfl rfl true _ q317 q93
                                                           have q319 := Oom.fuse_both _ _ _ _ _ _ q144 q10 (Int.ofNat 13000000000000000000000000000000000000000000000000000000)
                                                             (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                             (Int.negSucc 1999999999999999999999999999999999986999999999999999999999999999999999999999999999999999999) rfl
                                                           have q320 := Oom.fuse_cancel _ _ _ _ _ _ q319 q12 (Int.negSucc 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q321 := Oom.fuse_both _ _ _ _ _ _ q320 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                           have q322 := Oom.fuse_pos _ _ _ _ _ _ q321 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q318 q266
                                                           have q323 := Oom.fuse_cancel _ _ _ _ _ _ q96 q97 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                           have q324 := Oom.fuse_both _ _ _ _ _ _ q323 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                           have q325 := Oom.fuse_neg _ _ _ _ _ _ q324 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q322
                                                           have q326 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q111 q307 q325)
                                                           have q327 := Oom.fuse_pos _ _ _ _ _ _ q104 rfl rfl rfl true _ Oom.miss_zero q326
                                                           have q328 := Oom.fuse_neg _ _ _ _ _ _ q100 rfl rfl rfl false false q327
                                                           have q329 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q29 (Oom.dot (Int.ofNat 1) q97 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _
                                                             (@Oom.eq_le _ _ rfl)) q328
                                                           have q330 := Oom.fuse_pos _ _ _ _ _ _ q31 rfl rfl rfl true _ q94 (Oom.FM.Forward.toHolds _ _ q329)
                                                           have q331 := Oom.fuse_left _ _ _ _ _ _ q13 q29 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           have q332 := Oom.fuse_cancel _ _ _ _ _ _ q331 q14 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q333 := Oom.fuse_both _ _ _ _ _ _ q332 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                           have q334 := Oom.fuse_neg _ _ _ _ _ _ q333 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q330
                                                           have q335 := @Eq.refl ℕ (∑ _s : f.D.ty × Bool, Scale.innerFill c)
                                                           let q337 := Oom.L (Nat.card (f.D.ty × Bool) * peak fun (_s : f.D.ty × Bool) => Scale.innerFill c)
                                                           let q338 := Oom.L (peak fun (_s : f.D.ty × Bool) => Scale.innerFill c)
                                                           let q339 := Oom.L (Nat.card (f.D.ty × Bool))
                                                           have q342 := fun (q336 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q337 (Oom.dot (Int.ofNat 1) q338 (Oom.dot (Int.ofNat 1) q339 Oom.dotZ)))))
                                                             (q340 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q337 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _
                                                             (@Oom.Order.ins _ q337 _ _ _ (@Oom.Order.step _ _ q339 q338 _ _ rfl) rfl) q336) q340
                                                           have q343 := Oom.fuse_left _ _ _ _ _ _ q13 q339 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           have q344 := Oom.fuse_left _ _ _ _ _ _ q343 q338 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                           have q345 := Oom.fuse_cancel _ _ _ _ _ _ q344 q337 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q346 := Oom.fuse_both _ _ _ _ _ _ q345 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                           have q347 := Oom.fuse_cancel _ _ _ _ _ _ q26 q10 (Int.ofNat 2000) (Int.negSucc 1999) rfl
                                                           have q348 := Oom.fuse_cancel _ _ _ _ _ _ q347 q12 (Int.negSucc 1) (Int.ofNat 2) rfl
                                                           have q349 := Oom.fuse_left _ _ _ _ _ _ q348 q339 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                           have q350 := Oom.fuse_cancel _ _ _ _ _ _ q349 q338 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q351 := Oom.fuse_both _ _ _ _ _ _ q350 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                           have q352 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_prod f.D.ty Bool))
                                                           let q354 := Oom.L (Nat.card f.D.ty * Nat.card Bool)
                                                           let q355 := Oom.L (Nat.card f.D.ty)
                                                           have q357 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (Nat.card f.D.ty * Nat.card Bool))
                                                           have q359 := fun (q353 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q354 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card Bool)) (Oom.dot
                                                             (Int.ofNat 1) q355 Oom.dotZ))))) (q356 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q354 Oom.dotZ))) => And.left q357 (@Oom.Order.restore _ _ _ _
                                                             (@Oom.Order.ins _ q354 _ _ _ (@Oom.Order.step _ _ q355 _ _ _ rfl) rfl) q353) q356
                                                           have q360 := Oom.fuse_left _ _ _ _ _ _ q9 q355 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           have q361 := Oom.fuse_left _ _ _ _ _ _ q360 (Oom.L (Nat.card Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           have q362 := Oom.fuse_cancel _ _ _ _ _ _ q361 q354 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q363 := Oom.fuse_both _ _ _ _ _ _ q362 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                           let q364 := Oom.L (2 ^ c.M)
                                                           have q365 := Oom.fuse_left _ _ _ _ _ _ q9 q364 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           have q366 := Oom.fuse_cancel _ _ _ _ _ _ q365 (Oom.L c.M) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                           have q367 := Oom.fuse_both _ _ _ _ _ _ q366 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q368 := Oom.fuse_cancel _ _ _ _ _ _ q20 q364 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                           have q369 := Oom.fuse_both _ _ _ _ _ _ q368 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                           have q370 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q364 (Oom.dot (Int.ofNat 1) q8 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ
                                                             (2 ^ c.M)))
                                                           have q371 := Oom.fuse_pos _ _ _ _ _ _ q369 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q370
                                                           have q372 := Oom.fuse_neg _ _ _ _ _ _ q367 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q371
                                                           have q373 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.M) (Oom.dot (Int.ofNat 1) q364 Oom.dotZ)))) _
                                                             (Oom.Laws.L_leRow _ _ (Scale.M_upper c)) q372
                                                           have q374 := Oom.fuse_cancel _ _ _ _ _ _ q20 (Oom.L c.M) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                           have q375 := Oom.fuse_both _ _ _ _ _ _ q374 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                           have q376 := Oom.fuse_pos _ _ _ _ _ _ q375 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q373)
                                                           have q377 := Oom.fuse_left _ _ _ _ _ _ q9 (Oom.L c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           have q378 := Oom.fuse_cancel _ _ _ _ _ _ q377 q355 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                           have q379 := Oom.fuse_both _ _ _ _ _ _ q378 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q380 := Oom.fuse_neg _ _ _ _ _ _ q379 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q376
                                                           have q381 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q355 (Oom.dot (Int.ofNat 1) (Oom.L c.M) Oom.dotZ)))) _
                                                             (Oom.Laws.L_leRow _ _ (@Format.dirs c f)) q380
                                                           have q382 := Oom.fuse_cancel _ _ _ _ _ _ q20 q355 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                           have q383 := Oom.fuse_both _ _ _ _ _ _ q382 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                           have q384 := Oom.fuse_pos _ _ _ _ _ _ q383 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q381)
                                                           have q385 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ Oom.card_bool)
                                                           have q386 := Oom.fuse_left _ _ _ _ _ _ q7 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           have q387 := Oom.fuse_cancel _ _ _ _ _ _ q386 (Oom.L (Nat.card Bool)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                           have q388 := Oom.fuse_both _ _ _ _ _ _ q387 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                           have q389 := Oom.fuse_cancel _ _ _ _ _ _ q19 (Oom.L 2) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                           have q390 := Oom.fuse_both _ _ _ _ _ _ q389 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                           have q391 := Oom.fuse_pos _ _ _ _ _ _ q390 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 2 (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true)))
                                                           have q392 := Oom.fuse_neg _ _ _ _ _ _ q388 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q391
                                                           have q393 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card Bool)) (Oom.dot (Int.ofNat 1)
                                                             (Oom.L 2) Oom.dotZ)))) _ q385 q392
                                                           have q394 := Oom.fuse_left _ _ _ _ _ _ q26 q355 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           have q395 := Oom.fuse_cancel _ _ _ _ _ _ q394 (Oom.L (Nat.card Bool)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                           have q396 := Oom.fuse_both _ _ _ _ _ _ q395 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q397 := Oom.fuse_pos _ _ _ _ _ _ q396 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q384 (Oom.FM.Forward.toHolds _ _ q393)
                                                           have q398 := Oom.fuse_neg _ _ _ _ _ _ q363 rfl rfl rfl false false q397
                                                           have q399 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000002)
                                                           have q400 := Oom.fuse_cancel _ _ _ _ _ _ q399 q8 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                           have q401 := Oom.fuse_both _ _ _ _ _ _ q400 Oom.dotU (Int.negSucc 1) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                           have q402 := Oom.fuse_pos _ _ _ _ _ _ q401 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q49
                                                           have q403 := Oom.fuse_cancel _ _ _ _ _ _ q9 q354 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                           have q404 := Oom.fuse_both _ _ _ _ _ _ q403 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 1) rfl
                                                           have q405 := Oom.fuse_neg _ _ _ _ _ _ q404 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q402
                                                           have q406 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q359 q398 q405)
                                                           have q407 := Oom.fuse_cancel _ _ _ _ _ _ q20 q354 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                           have q408 := Oom.fuse_both _ _ _ _ _ _ q407 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                           have q409 := Oom.fuse_pos _ _ _ _ _ _ q408 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q406
                                                           have q410 := Oom.fuse_left _ _ _ _ _ _ q9 q354 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           have q411 := Oom.fuse_cancel _ _ _ _ _ _ q410 q339 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                           have q412 := Oom.fuse_both _ _ _ _ _ _ q411 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                           have q413 := Oom.fuse_neg _ _ _ _ _ _ q412 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q409
                                                           have q414 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q339 (Oom.dot (Int.ofNat 1) q354 Oom.dotZ)))) _ q352 q413
                                                           have q415 := Oom.fuse_cancel _ _ _ _ _ _ q20 q339 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                           have q416 := Oom.fuse_both _ _ _ _ _ _ q415 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                           have q417 := Oom.fuse_pos _ _ _ _ _ _ q416 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q414)
                                                           have q419 := fun (q418 : f.D.ty × Bool) => Nat.le_refl (Scale.innerFill c)
                                                           have q420 := Oom.fuse_right _ _ _ _ _ _ q7 q10 (Int.negSucc 1999) (Int.ofNat 2000) rfl
                                                           have q421 := Oom.fuse_right _ _ _ _ _ _ q420 q12 (Int.ofNat 2) (Int.negSucc 1) rfl
                                                           let q422 := Oom.L (Scale.innerFill c)
                                                           have q423 := Oom.fuse_left _ _ _ _ _ _ q421 q422 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           have q424 := Oom.fuse_cancel _ _ _ _ _ _ q423 q338 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q425 := Oom.fuse_both _ _ _ _ _ _ q424 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                           have q426 := Oom.fuse_cancel _ _ _ _ _ _ q19 q10 (Int.ofNat 2000) (Int.negSucc 1999) rfl
                                                           have q427 := Oom.fuse_cancel _ _ _ _ _ _ q426 q12 (Int.negSucc 1) (Int.ofNat 2) rfl
                                                           have q428 := Oom.fuse_cancel _ _ _ _ _ _ q427 q422 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                           have q429 := Oom.fuse_both _ _ _ _ _ _ q428 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           let q431 := c.r ^ shield 2000
                                                           let q432 := Oom.L (q2 / q431)
                                                           let q433 := Oom.L q431
                                                           have q436 := fun (q430 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q432 (Oom.dot (Int.negSucc 0) q433 q108)))) (q434 : Oom.Miss false (Oom.dot
                                                             (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q432 Oom.dotZ))) => And.left (@Oom.Laws.L_div_up q2 q431 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q432 _ _ _
                                                             (@Oom.Order.step _ _ q107 q433 _ q108 rfl) rfl) q430) q434
                                                           have q437 := Oom.fuse_left _ _ _ _ _ _ q421 q107 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           have q438 := Oom.fuse_left _ _ _ _ _ _ q437 q433 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                           have q439 := Oom.fuse_cancel _ _ _ _ _ _ q438 q432 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q440 := Oom.fuse_both _ _ _ _ _ _ q439 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q441 := Oom.fuse_left _ _ _ _ _ _ q426 q12 (Int.negSucc 1) (Int.negSucc 1) rfl
                                                           have q442 := Oom.fuse_left _ _ _ _ _ _ q441 q107 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           have q443 := Oom.fuse_cancel _ _ _ _ _ _ q442 q433 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q444 := Oom.fuse_both _ _ _ _ _ _ q443 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q445 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ q431) _ (shield_eq 2000) (@Eq.refl Bool true)
                                                           have q446 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2000)
                                                           have q447 := Oom.fuse_right _ _ _ _ _ _ q446 q10 (Int.negSucc 1999) (Int.ofNat 1) rfl
                                                           let q448 := Oom.L c.r
                                                           have q449 := Oom.fuse_left _ _ _ _ _ _ q447 q448 (Int.negSucc 1999) (Int.negSucc 0) rfl
                                                           have q450 := Oom.fuse_cancel _ _ _ _ _ _ q449 q433 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           have q451 := Oom.fuse_both _ _ _ _ _ _ q450 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                           let q453 := Oom.L (2 ^ c.R)
                                                           have q455 := fun (q452 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q448 (Oom.dot (Int.negSucc 0) q453 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                                                             (Oom.eq_bwd _ _ (Scale.r_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q453 q448 _ _ rfl) q452)
                                                           have q456 := Oom.fuse_right _ _ _ _ _ _ q7 q10 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                           have q457 := Oom.fuse_left _ _ _ _ _ _ q456 q453 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                           have q458 := Oom.fuse_cancel _ _ _ _ _ _ q457 q448 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           have q459 := Oom.fuse_both _ _ _ _ _ _ q458 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q460 := Oom.fuse_cancel _ _ _ _ _ _ q19 q10 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                           have q461 := Oom.fuse_cancel _ _ _ _ _ _ q460 q453 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                           have q462 := Oom.fuse_both _ _ _ _ _ _ q461 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                           have q463 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q453 (Oom.dot (Int.negSucc 0) q10 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ
                                                             (2 ^ c.R)))
                                                           have q464 := Oom.fuse_pos _ _ _ _ _ _ q462 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q463
                                                           have q465 := Oom.fuse_neg _ _ _ _ _ _ q459 rfl rfl rfl false false q464
                                                           have q466 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q455 q465)
                                                           have q467 := Oom.fuse_cancel _ _ _ _ _ _ q460 q448 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                           have q468 := Oom.fuse_both _ _ _ _ _ _ q467 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                           have q469 := Oom.fuse_pos _ _ _ _ _ _ q468 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q466
                                                           have q470 := Oom.fuse_neg _ _ _ _ _ _ q451 rfl rfl rfl false false q469
                                                           have q471 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q433 (Oom.dot (Int.negSucc 1999) q448 Oom.dotZ)))) _ q445 q470
                                                           have q472 := Oom.fuse_pos _ _ _ _ _ _ q444 rfl rfl rfl true _ q277 (Oom.FM.Forward.toHolds _ _ q471)
                                                           have q473 := Oom.fuse_neg _ _ _ _ _ _ q440 rfl rfl rfl false false q472
                                                           have q474 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1999999999999999999999999999999999999999999999999999999999999999999999999999999999999998000) (Int.ofNat 1)
                                                           have q475 := @Eq.refl ℤ (Int.negSucc 1999999999999999999999999999999999999999999999999999999999999999999999999999999999999997999999999999999999999999999999999999999)
                                                           have q476 := Oom.fuse_right _ _ _ _ _ _ q474 q8 (Int.negSucc 999999999999999999999999999999999999)
                                                             (Int.negSucc 1999999999999999999999999999999999999999999999999999999999999999999999999999999999999997999999999999999999999999999999999999999) q475
                                                           have q477 := Oom.fuse_cancel _ _ _ _ _ _ q476 q10 (Int.negSucc 1999999999999999999999999999999999999999999999999999999999999999999999999999999999999997999) (Int.ofNat 1) (@Eq.refl ℤ
                                                             (Int.ofNat 0))
                                                           have q478 := Oom.fuse_both _ _ _ _ _ _ q477 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                           have q479 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1999999999999999999999999999999999999999999999999999999999999999999999999999999999999998000000000000000000000000000000000000000)
                                                             (Int.ofNat 1999999999999999999999999999999999999999999999999999999999999999999999999999999999999998000000000000000000000000000000000000000000000000000000001)
                                                           have q480 := Oom.fuse_cancel _ _ _ _ _ _ q479 q8
                                                             (Int.negSucc 1999999999999999999999999999999999999999999999999999999999999999999999999999999999999997999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ
                                                             (Int.ofNat 0))
                                                           have q481 := @Eq.refl ℤ (Int.negSucc 1999999999999999999999999999999999999999999999999999999999999999999999999999999999999998000000000000000000000000000000000000000000000000000000000)
                                                           have q482 := Oom.fuse_both _ _ _ _ _ _ q480 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q481
                                                           have q483 := Oom.fuse_pos _ _ _ _ _ _ q482 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q49
                                                           have q484 := Oom.fuse_pos _ _ _ _ _ _ q478 rfl rfl rfl true _ q483 q93
                                                           have q485 := Oom.fuse_both _ _ _ _ _ _ q144 q10 (Int.ofNat 2000) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                             (Int.negSucc 1999999999999999999999999999999999999999999999999999999999999999999999999999999999999997999) rfl
                                                           have q486 := Oom.fuse_cancel _ _ _ _ _ _ q485 q12 (Int.negSucc 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q487 := Oom.fuse_both _ _ _ _ _ _ q486 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                           have q488 := Oom.fuse_pos _ _ _ _ _ _ q487 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q484 q266
                                                           have q489 := Oom.fuse_cancel _ _ _ _ _ _ q421 q432 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                           have q490 := Oom.fuse_both _ _ _ _ _ _ q489 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                           have q491 := Oom.fuse_neg _ _ _ _ _ _ q490 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q488
                                                           have q492 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q436 q473 q491)
                                                           have q493 := Oom.fuse_cancel _ _ _ _ _ _ q427 q432 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                           have q494 := Oom.fuse_both _ _ _ _ _ _ q493 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q495 := Oom.fuse_pos _ _ _ _ _ _ q494 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q492
                                                           have q496 := Oom.fuse_left _ _ _ _ _ _ q421 q432 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           have q497 := Oom.fuse_cancel _ _ _ _ _ _ q496 q422 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q498 := Oom.fuse_both _ _ _ _ _ _ q497 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q499 := Oom.fuse_neg _ _ _ _ _ _ q498 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q495
                                                           have q500 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q422 (Oom.dot (Int.ofNat 1) q432 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _
                                                             (@Oom.eq_le _ _ rfl)) q499
                                                           have q501 := Oom.fuse_pos _ _ _ _ _ _ q429 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q500)
                                                           have q502 := Oom.fuse_neg _ _ _ _ _ _ q425 rfl rfl rfl false false q501
                                                           have q503 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q338 (Oom.dot (Int.ofNat 1) q422 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
                                                             (peak_le q419)) q502
                                                           have q504 := Oom.fuse_pos _ _ _ _ _ _ q351 rfl rfl rfl true _ q417 (Oom.FM.Forward.toHolds _ _ q503)
                                                           have q505 := Oom.fuse_neg _ _ _ _ _ _ q346 rfl rfl rfl false false q504
                                                           have q506 := Oom.fuse_left _ _ _ _ _ _ q144 q8 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                           have q507 := Oom.fuse_both _ _ _ _ _ _ q506 q10 (Int.ofNat 2000) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                             (Int.negSucc 1999999999999999999999999999999999999999999999999999999999999999999999999999999999999997999) rfl
                                                           have q508 := Oom.fuse_cancel _ _ _ _ _ _ q507 q12 (Int.negSucc 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q509 := Oom.fuse_both _ _ _ _ _ _ q508 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                           have q510 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1999999999999999999999999999999999999999999999999999999999999999999999999999999999999998000000000000000000000000000000000000001)
                                                             (Int.ofNat 1999999999999999999999999999999999999999999999999999999999999999999999999999999999999998000000000000000000000000000000000000001000000000000000002)
                                                           have q511 := Oom.fuse_cancel _ _ _ _ _ _ q510 q8
                                                             (Int.negSucc 1999999999999999999999999999999999999999999999999999999999999999999999999999999999999998000000000000000000000000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ
                                                             (Int.ofNat 0))
                                                           have q512 := @Eq.refl ℤ (Int.negSucc 1999999999999999999999999999999999999999999999999999999999999999999999999999999999999998000000000000000000000000000000000000001000000000000000001)
                                                           have q513 := Oom.fuse_both _ _ _ _ _ _ q511 Oom.dotU (Int.negSucc 1) (Int.negSucc 999999999999999999) (Int.negSucc 0) q512
                                                           have q514 := Oom.fuse_pos _ _ _ _ _ _ q513 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q49
                                                           have q515 := Oom.fuse_both _ _ _ _ _ _ q474 q8 (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999)
                                                             (Int.negSucc 1999999999999999999999999999999999999999999999999999999999999999999999999999999999999998000000000000000000000000000000000000000) rfl
                                                           have q516 := Oom.fuse_cancel _ _ _ _ _ _ q515 q10 (Int.negSucc 1999999999999999999999999999999999999999999999999999999999999999999999999999999999999997999) (Int.ofNat 1) (@Eq.refl ℤ
                                                             (Int.ofNat 0))
                                                           have q517 := Oom.fuse_both _ _ _ _ _ _ q516 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                           have q518 := Oom.fuse_pos _ _ _ _ _ _ q517 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q514 q93
                                                           have q519 := Oom.fuse_pos _ _ _ _ _ _ q509 rfl rfl rfl true _ q518 q266
                                                           have q520 := Oom.fuse_cancel _ _ _ _ _ _ q13 q337 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                           have q521 := Oom.fuse_both _ _ _ _ _ _ q520 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                           have q522 := Oom.fuse_neg _ _ _ _ _ _ q521 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q519
                                                           have q523 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q342 q505 q522)
                                                           have q524 := Oom.fuse_cancel _ _ _ _ _ _ q22 q337 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                           have q525 := Oom.fuse_both _ _ _ _ _ _ q524 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q526 := Oom.fuse_pos _ _ _ _ _ _ q525 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q523
                                                           have q527 := Oom.fuse_left _ _ _ _ _ _ q13 q337 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           let q528 := Oom.L (∑ _s : f.D.ty × Bool, Scale.innerFill c)
                                                           have q529 := Oom.fuse_cancel _ _ _ _ _ _ q527 q528 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q530 := Oom.fuse_both _ _ _ _ _ _ q529 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                           have q531 := Oom.fuse_neg _ _ _ _ _ _ q530 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q526
                                                           have q532 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) q528 (Oom.dot (Int.ofNat
                                                             (nat_lit 1)) q337 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.sum_bound _ _ _)) q531
                                                           have q533 := Oom.fuse_cancel _ _ _ _ _ _ q22 q528 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                           have q534 := Oom.fuse_both _ _ _ _ _ _ q533 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q535 := Oom.fuse_pos _ _ _ _ _ _ q534 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q532)
                                                           have q536 := Oom.fuse_left _ _ _ _ _ _ q13 q528 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           have q537 := Oom.fuse_cancel _ _ _ _ _ _ q536 (Oom.L b) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q538 := Oom.fuse_both _ _ _ _ _ _ q537 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                           have q539 := Oom.fuse_neg _ _ _ _ _ _ q538 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q535
                                                           have q540 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) (Oom.L b) (Oom.dot (Int.ofNat
                                                             (nat_lit 1)) q528 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q335)) q539
                                                           have q541 := Oom.fuse_cancel _ _ _ _ _ _ q22 (Oom.L b) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                           have q542 := Oom.fuse_both _ _ _ _ _ _ q541 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q543 := Oom.fuse_pos _ _ _ _ _ _ q542 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q540)
                                                           have q544 := Oom.fuse_left _ _ _ _ _ _ q13 (Oom.L b) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           have q545 := Oom.fuse_cancel _ _ _ _ _ _ q544 q14 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q546 := Oom.fuse_both _ _ _ _ _ _ q545 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                           have q547 := Oom.fuse_neg _ _ _ _ _ _ q546 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q543
                                                           have q548 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q14 (Oom.dot (Int.ofNat 1) q29 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                             (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q14 (Oom.dot (Int.ofNat 1) (Oom.L b) Oom.dotZ)))) _ (And.left q25) q334 q547
                                                           have q549 := Oom.fuse_pos _ _ _ _ _ _ q24 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q548)
                                                           have q550 := Oom.fuse_neg _ _ _ _ _ _ q18 rfl rfl rfl false false q549
                                                           have q551 := Oom.fuse_left _ _ _ _ _ _ q19 q8 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           have q552 := Oom.fuse_both _ _ _ _ _ _ q551 q10 (Int.negSucc 1999) (Int.ofNat 1500) (Int.negSucc 499) rfl
                                                           have q553 := Oom.fuse_cancel _ _ _ _ _ _ q552 q12 (Int.ofNat 2) (Int.negSucc 1) rfl
                                                           have q554 := Oom.fuse_cancel _ _ _ _ _ _ q553 q16 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q555 := Oom.fuse_both _ _ _ _ _ _ q554 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) rfl
                                                           have q556 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 500) (Int.ofNat 1)
                                                           have q557 := Oom.fuse_both _ _ _ _ _ _ q556 q8 (Int.ofNat 1) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 499999999999999999999999999999999999998) rfl
                                                           have q558 := Oom.fuse_cancel _ _ _ _ _ _ q557 q10 (Int.negSucc 499) (Int.ofNat 1) rfl
                                                           have q559 := Oom.fuse_both _ _ _ _ _ _ q558 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
                                                           have q560 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 499999999999999999999999999999999999999) (Int.ofNat 499999999999999999999999999999999999998999999999999999997)
                                                           have q561 := Oom.fuse_cancel _ _ _ _ _ _ q560 q8 (Int.negSucc 499999999999999999999999999999999999998) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q562 := @Eq.refl ℤ (Int.negSucc 499999999999999999999999999999999999998999999999999999996)
                                                           have q563 := Oom.fuse_both _ _ _ _ _ _ q561 Oom.dotU (Int.ofNat 3) (Int.negSucc 999999999999999999) (Int.negSucc 0) q562
                                                           have q564 := Oom.fuse_pos _ _ _ _ _ _ q563 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q49
                                                           have q565 := Oom.fuse_pos _ _ _ _ _ _ q559 rfl rfl rfl true _ q564 q93
                                                           let q567 := Oom.L q4
                                                           have q570 := Oom.fuse_right _ _ _ _ _ _ q7 q10 (Int.ofNat 1500) (Int.negSucc 1499) rfl
                                                           have q571 := Oom.fuse_right _ _ _ _ _ _ q570 q12 (Int.negSucc 1) (Int.ofNat 2) rfl
                                                           have q572 := Oom.fuse_left _ _ _ _ _ _ q571 q567 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                           have q573 := Oom.fuse_cancel _ _ _ _ _ _ q572 q16 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q574 := Oom.fuse_both _ _ _ _ _ _ q573 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                           have q575 := Oom.fuse_cancel _ _ _ _ _ _ q19 q10 (Int.negSucc 1499) (Int.ofNat 1500) rfl
                                                           have q576 := Oom.fuse_cancel _ _ _ _ _ _ q575 q12 (Int.ofNat 2) (Int.negSucc 1) rfl
                                                           have q577 := Oom.fuse_cancel _ _ _ _ _ _ q576 q567 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                           have q578 := Oom.fuse_both _ _ _ _ _ _ q577 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           let q580 := Oom.L q3
                                                           let q582 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q580 Oom.dotZ)
                                                           have q583 := Oom.binary_num _ _ (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true)
                                                           have q584 := Oom.binary_eq _ _ (Scale.T_eq c) (Binary.pow c.dT q583)
                                                           have q585 := Oom.binary_eq _ _ (Scale.r_eq c) (Binary.pow c.R q583)
                                                           have q587 := fun (q579 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q567 (Oom.dot (Int.ofNat 1) q580 q272)))) (q581 : Oom.Miss false q582) =>
                                                             Oom.Laws.L_div_exact _ _ _ rfl (Binary.pow 2 q584) (Binary.pow (shield 1500) q585) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q567 _ _ _
                                                             (@Oom.Order.step _ _ q107 q580 _ q272 rfl) rfl) q579) q581
                                                           have q588 := Oom.fuse_left _ _ _ _ _ _ q571 q107 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                           have q589 := Oom.fuse_left _ _ _ _ _ _ q588 q580 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                           have q590 := Oom.fuse_cancel _ _ _ _ _ _ q589 q567 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q591 := Oom.fuse_both _ _ _ _ _ _ q590 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q592 := Oom.fuse_left _ _ _ _ _ _ q575 q12 (Int.ofNat 2) (Int.ofNat 2) rfl
                                                           have q593 := Oom.fuse_left _ _ _ _ _ _ q592 q107 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                           have q594 := Oom.fuse_cancel _ _ _ _ _ _ q593 q580 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q595 := Oom.fuse_both _ _ _ _ _ _ q594 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q596 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ q2) _ (@Eq.refl ℕ 2) (@Eq.refl Bool true)
                                                           have q597 := Oom.fuse_right _ _ _ _ _ _ q121 q12 (Int.negSucc 1) (Int.ofNat 1) rfl
                                                           have q598 := Oom.fuse_left _ _ _ _ _ _ q597 q123 (Int.negSucc 1) (Int.negSucc 0) rfl
                                                           have q599 := Oom.fuse_cancel _ _ _ _ _ _ q598 q107 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           have q600 := Oom.fuse_both _ _ _ _ _ _ q599 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q603 := fun (q601 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q123 (Oom.dot (Int.negSucc 0) q129 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                                                             (Oom.eq_bwd _ _ (Scale.T_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q129 q123 _ _ rfl) q601)
                                                           have q604 := Oom.fuse_right _ _ _ _ _ _ q7 q12 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                           have q605 := Oom.fuse_left _ _ _ _ _ _ q604 q129 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                           have q606 := Oom.fuse_cancel _ _ _ _ _ _ q605 q123 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           have q607 := Oom.fuse_both _ _ _ _ _ _ q606 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q608 := Oom.fuse_cancel _ _ _ _ _ _ q19 q12 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                           have q609 := Oom.fuse_cancel _ _ _ _ _ _ q608 q129 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                           have q610 := Oom.fuse_both _ _ _ _ _ _ q609 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                           have q611 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q129 (Oom.dot (Int.negSucc 0) q12 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ
                                                             (2 ^ c.dT)))
                                                           have q612 := Oom.fuse_pos _ _ _ _ _ _ q610 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q611
                                                           have q613 := Oom.fuse_neg _ _ _ _ _ _ q607 rfl rfl rfl false false q612
                                                           have q614 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q603 q613)
                                                           have q615 := Oom.fuse_cancel _ _ _ _ _ _ q608 q123 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                           have q616 := Oom.fuse_both _ _ _ _ _ _ q615 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                           have q617 := Oom.fuse_pos _ _ _ _ _ _ q616 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q614
                                                           have q618 := Oom.fuse_neg _ _ _ _ _ _ q600 rfl rfl rfl false false q617
                                                           have q619 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q107 (Oom.dot (Int.negSucc 1) q123 Oom.dotZ)))) _ q596 q618
                                                           have q620 := Oom.fuse_cancel _ _ _ _ _ _ q19 q12 (Int.ofNat 2) (Int.negSucc 1) rfl
                                                           have q621 := Oom.fuse_cancel _ _ _ _ _ _ q620 q107 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                           have q622 := Oom.fuse_both _ _ _ _ _ _ q621 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                           have q623 := Oom.fuse_pos _ _ _ _ _ _ q622 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q619)
                                                           have q624 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ q3) _ (shield_eq 1500) (@Eq.refl Bool true)
                                                           have q625 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1500)
                                                           have q626 := Oom.fuse_right _ _ _ _ _ _ q625 q10 (Int.ofNat 1500) (Int.negSucc 0) rfl
                                                           have q627 := Oom.fuse_left _ _ _ _ _ _ q626 q448 (Int.ofNat 1500) (Int.ofNat 1) rfl
                                                           have q628 := Oom.fuse_cancel _ _ _ _ _ _ q627 q580 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                           have q629 := Oom.fuse_both _ _ _ _ _ _ q628 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                           have q630 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.r_eq c))
                                                           have q631 := Oom.fuse_right _ _ _ _ _ _ q7 q10 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                           have q632 := Oom.fuse_left _ _ _ _ _ _ q631 q453 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           have q633 := Oom.fuse_cancel _ _ _ _ _ _ q632 q448 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                           have q634 := Oom.fuse_both _ _ _ _ _ _ q633 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q635 := Oom.fuse_cancel _ _ _ _ _ _ q19 q10 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                           have q636 := Oom.fuse_cancel _ _ _ _ _ _ q635 q453 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                           have q637 := Oom.fuse_both _ _ _ _ _ _ q636 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                           have q638 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q453 (Oom.dot (Int.ofNat 1) q10 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ
                                                             (2 ^ c.R)))
                                                           have q639 := Oom.fuse_pos _ _ _ _ _ _ q637 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q638
                                                           have q640 := Oom.fuse_neg _ _ _ _ _ _ q634 rfl rfl rfl false false q639
                                                           have q641 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q448 (Oom.dot (Int.ofNat 1) q453 Oom.dotZ)))) _ q630 q640
                                                           have q642 := Oom.fuse_cancel _ _ _ _ _ _ q635 q448 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                           have q643 := Oom.fuse_both _ _ _ _ _ _ q642 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                           have q644 := Oom.fuse_pos _ _ _ _ _ _ q643 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q641)
                                                           have q645 := Oom.fuse_neg _ _ _ _ _ _ q629 rfl rfl rfl false false q644
                                                           have q646 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1500) (Int.ofNat 1)
                                                           have q647 := Oom.fuse_right _ _ _ _ _ _ q646 q8 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 1499999999999999999999999999999999999999) rfl
                                                           have q648 := Oom.fuse_cancel _ _ _ _ _ _ q647 q10 (Int.negSucc 1499) (Int.ofNat 1) rfl
                                                           have q649 := Oom.fuse_both _ _ _ _ _ _ q648 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                           have q650 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1500000000000000000000000000000000000000) (Int.ofNat 1500000000000000000000000000000000000000000000000000000001)
                                                           have q651 := Oom.fuse_cancel _ _ _ _ _ _ q650 q8 (Int.negSucc 1499999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q652 := @Eq.refl ℤ (Int.negSucc 1500000000000000000000000000000000000000000000000000000000)
                                                           have q653 := Oom.fuse_both _ _ _ _ _ _ q651 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q652
                                                           have q654 := Oom.fuse_pos _ _ _ _ _ _ q653 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q49
                                                           have q655 := Oom.fuse_pos _ _ _ _ _ _ q649 rfl rfl rfl true _ q654 q93
                                                           have q656 := Oom.fuse_cancel _ _ _ _ _ _ q570 q580 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                           have q657 := Oom.fuse_both _ _ _ _ _ _ q656 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                           have q658 := Oom.fuse_neg _ _ _ _ _ _ q657 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q655
                                                           have q659 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q580 (Oom.dot (Int.ofNat 1500) q448 Oom.dotZ))))
                                                             (Oom.Miss false q582) _ q624 q645 q658
                                                           have q660 := Oom.fuse_pos _ _ _ _ _ _ q595 rfl rfl rfl true _ q623 (Oom.FM.Forward.toHolds _ _ q659)
                                                           have q661 := Oom.fuse_neg _ _ _ _ _ _ q591 rfl rfl rfl false false q660
                                                           have q662 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ q3) _ (shield_eq 1500) (@Eq.refl Bool true)
                                                           have q663 := Oom.fuse_right _ _ _ _ _ _ q625 q10 (Int.negSucc 1499) (Int.ofNat 1) rfl
                                                           have q664 := Oom.fuse_left _ _ _ _ _ _ q663 q448 (Int.negSucc 1499) (Int.negSucc 0) rfl
                                                           have q665 := Oom.fuse_cancel _ _ _ _ _ _ q664 q580 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           have q666 := Oom.fuse_both _ _ _ _ _ _ q665 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q667 := Oom.fuse_neg _ _ _ _ _ _ q666 rfl rfl rfl false false q469
                                                           have q668 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q580 (Oom.dot (Int.negSucc 1499) q448 Oom.dotZ)))) _ q662 q667
                                                           have q669 := Oom.fuse_right _ _ _ _ _ _ q19 q10 (Int.negSucc 1499) (Int.negSucc 1499) rfl
                                                           have q670 := Oom.fuse_cancel _ _ _ _ _ _ q669 q580 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                           have q671 := Oom.fuse_both _ _ _ _ _ _ q670 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                           have q672 := Oom.fuse_pos _ _ _ _ _ _ q649 rfl rfl rfl false _ (@Oom.fuse_pos _ _ _ _ _ _ q653 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (@Oom.miss_neg _ _
                                                             (@Eq.refl Bool true)) q49) q93
                                                           have q673 := Oom.fuse_pos _ _ _ _ _ _ q671 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q672 (Oom.FM.Forward.toHolds _ _ q668)
                                                           have q674 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q567 (Oom.dot (Int.negSucc 1) q12 (Oom.dot
                                                             (Int.ofNat 1500) q10 Oom.dotZ))))) _ q673
                                                           have q675 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q587 q661 q674)
                                                           have q676 := Oom.fuse_pos _ _ _ _ _ _ q578 rfl rfl rfl true _ Oom.miss_zero q675
                                                           have q677 := Oom.fuse_neg _ _ _ _ _ _ q574 rfl rfl rfl true true q676
                                                           have q680 := Oom.fuse_cancel _ _ _ _ _ _ q544 q16 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                           have q681 := Oom.fuse_both _ _ _ _ _ _ q680 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                           have q682 := Oom.fuse_both _ _ _ _ _ _ q541 Oom.dotU (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                           have q683 := Oom.fuse_pos _ _ _ _ _ _ q682 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl)
                                                             (Oom.FM.Forward.toHolds _ _ q540)
                                                           have q684 := Oom.fuse_neg _ _ _ _ _ _ q681 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q683
                                                           have q686 := fun (q1 : Nat.lt q4 q5) => have q569 := (fun (q566 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q16 (Oom.dot
                                                             (Int.negSucc 0) q567 Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q567 q16 _ _ rfl) q566) :);
                                                             have q678 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q569 q677) :); have q679 := (Oom.fuse_pos _ _ _ _ _ _ q555 rfl rfl rfl false _ q565 q678 :);
                                                             (Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q16 (Oom.dot (Int.ofNat 1) q14 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                                (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q16 (Oom.dot (Int.ofNat 1) (Oom.L b) Oom.dotZ)))) _ q6 q550 q684 q679 :)
                                                           exact Nat.le_of_not_gt q686)
    omega
  apply le_trans _ h
  simp only [job, Ports.uses, Panel.sum, sum_add_distrib]
  refine add_le_add (add_le_add (add_le_add (k.s.p.charge _) ?_) (x.hits_line _)) ?_
  · rw [sum_comm]
    exact sum_le_sum fun s _ => hits univ
      (fun v => k.p.loc (arc x.front v s).1)
      ((k.p.loc.injective.comp (x.arc_inj s)).injOn) p
  · rw [sum_comm]
    exact sum_le_sum fun s _ => x.hits_plug p s

end OAI.NumberTheory.HeckeWeil.Flats.Press.Index.Point
