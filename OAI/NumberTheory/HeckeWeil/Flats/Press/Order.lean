-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Stage
public import OAI.NumberTheory.HeckeWeil.Flats.Deploy.Code

/-! Forming tasks from circuit-generated orders. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

open Finset

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

open scoped Circuit Classical

/-- Exponent, public filter, jobs. -/
abbrev Order (c : Scale) (I : Type) :=
  Signed c.shellExp × Prop × (I → c.Job)

variable {c : Scale} {I : Type} [Fintype I]

/-- Contribution of one order and scratch. -/
def assess (d : c.Dictionary) (x : c.Exterior) (a : Order c I) (u : c.Scratch) :=
  2 ^ a.1.val * audit d x u a.2

namespace Order

variable (d : c.Dictionary) (x : c.Exterior) (a : Order c I)

/-- Enumerate jobs for roster. -/
def list : c.Roster (Nat.card I) :=
  ⟨fun i => a.2.2 ((Finite.equivFin I).symm i), a.1⟩

/-- Output after filter. -/
def output : Option (c.Roster (Nat.card I)) :=
  if a.2.1 then some a.list else none

lemma value : a.output.elim 0 (fun r => r.eval d x) = ∑ u, assess d x a u := by
  by_cases h : a.2.1
  · simp only [output, if_pos h, Option.elim_some, Scale.Roster.eval, list,
      assess, audit, mul_sum]
    refine sum_congr rfl fun u _ => congrArg (_ * ·) ?_
    exact Fintype.prod_equiv (Finite.equivFin I).symm _ _ (fun _ => rfl)
  · simp [output, h, assess, audit]

/-- Planning budget before final encoding. -/
def budget (c : Scale) := toll c ⌜2000000000⌝

set_option maxHeartbeats 4000000 in
/-- Implement a sum over letters of a typed seed alphabet: encode/decode, convert to
optional roster. For quota it suffices to handle one scratch with nonzero assessment. -/
lemma tasks {A : Type} [Fintype A] [Bus A] [Finite (Pin A)] [Ready A]
    (order : A → Order c I)
    (short : width A ≤ budget c)
    (count : Nat.card I ≤ budget c)
    (gates : Gates order (budget c))
    (load : ∀ b x u p, assess d x (order b) u ≠ 0 →
      (∑ i, ((order b).2.2 i).uses p) ≤ c.quota) :
    ∃ t : c.Tasks, ∀ x, t.eval x = ∑ b, ∑ u, assess d x (order b) u := by
  let emit := fun z : Option A =>
    if h : z.isSome then (let a := order (z.get h); a.output) else none
  refine ⟨{
    dictionary := d
    n := Nat.card I
    small := by (set_option backward.isDefEq.respectTransparency false in
                 let q2 := Scale.taskCost c
                 have q3 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                 let q4 := Oom.V c.S
                 have q5 := Oom.fuse_right _ _ _ _ _ _ q3 q4 (Int.negSucc 3) (Int.ofNat 4) rfl
                 let q6 := Oom.V c.dp
                 have q7 := Oom.fuse_right _ _ _ _ _ _ q5 q6 (Int.ofNat 2000010000) (Int.negSucc 2000009999) rfl
                 let q8 := Oom.V c.dJ
                 have q9 := Oom.fuse_right _ _ _ _ _ _ q7 q8 (Int.negSucc 9) (Int.ofNat 10) rfl
                 let q10 := Oom.V c.dT
                 have q11 := Oom.fuse_right _ _ _ _ _ _ q9 q10 (Int.ofNat 1) (Int.negSucc 0) rfl
                 let q12 := Oom.V c.h
                 have q13 := Oom.fuse_right _ _ _ _ _ _ q11 q12 (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q14 := Oom.fuse_left _ _ _ _ _ _ q13 (Oom.L (budget c)) (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q15 := Oom.fuse_cancel _ _ _ _ _ _ q14 (Oom.L (Nat.card I)) (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q16 := Oom.fuse_both _ _ _ _ _ _ q15 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q17 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                 have q18 := Oom.fuse_cancel _ _ _ _ _ _ q17 q4 (Int.ofNat 4) (Int.negSucc 3) rfl
                 have q19 := Oom.fuse_cancel _ _ _ _ _ _ q18 q6 (Int.negSucc 2000009999) (Int.ofNat 2000010000) rfl
                 have q20 := Oom.fuse_cancel _ _ _ _ _ _ q19 q8 (Int.ofNat 10) (Int.negSucc 9) rfl
                 have q21 := Oom.fuse_cancel _ _ _ _ _ _ q20 q10 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q22 := Oom.fuse_cancel _ _ _ _ _ _ q21 q12 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q23 := Oom.fuse_cancel _ _ _ _ _ _ q22 (Oom.L (budget c)) (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q24 := Oom.fuse_both _ _ _ _ _ _ q23 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q25 := Oom.eq_le (budget c) _ (@Eq.refl ℕ (toll c (shield 2000000000)))
                 let q27 := 2 ^ (shield 2000000000 * c.dp)
                 let q28 := Oom.L (c.E / c.H * q27)
                 let q29 := Oom.L q27
                 let q30 := Oom.L (c.E / c.H)
                 have q33 := fun (q26 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q28 (Oom.dot (Int.ofNat 1) q29 (Oom.dot (Int.ofNat 1) q30 Oom.dotZ))))) (q31 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
                   (Oom.dot (Int.negSucc 0) q28 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ q27 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q28 _ _ _ (@Oom.Order.step _ _ q30 q29 _ _ rfl) rfl) q26) q31
                 have q34 := Oom.fuse_left _ _ _ _ _ _ q13 q30 (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q35 := Oom.fuse_left _ _ _ _ _ _ q34 q29 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                 have q36 := Oom.fuse_cancel _ _ _ _ _ _ q35 q28 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q37 := Oom.fuse_both _ _ _ _ _ _ q36 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q38 := Oom.fuse_left _ _ _ _ _ _ q17 q4 (Int.ofNat 4) (Int.ofNat 4) rfl
                 have q39 := Oom.fuse_both _ _ _ _ _ _ q38 q6 (Int.negSucc 2000009999) (Int.ofNat 2000000000) (Int.negSucc 9999) rfl
                 have q40 := Oom.fuse_left _ _ _ _ _ _ q39 q8 (Int.ofNat 10) (Int.ofNat 10) rfl
                 have q41 := Oom.fuse_left _ _ _ _ _ _ q40 q10 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q42 := Oom.fuse_left _ _ _ _ _ _ q41 q12 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q43 := Oom.fuse_left _ _ _ _ _ _ q42 q30 (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q44 := Oom.fuse_cancel _ _ _ _ _ _ q43 q29 (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q45 := Oom.fuse_both _ _ _ _ _ _ q44 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q46 := Oom.fuse_cancel _ _ _ _ _ _ q18 q6 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                 have q47 := Oom.fuse_cancel _ _ _ _ _ _ q46 q8 (Int.ofNat 10) (Int.negSucc 9) rfl
                 have q48 := Oom.fuse_cancel _ _ _ _ _ _ q47 q10 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q49 := Oom.fuse_cancel _ _ _ _ _ _ q48 q12 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q50 := Oom.fuse_cancel _ _ _ _ _ _ q49 q30 (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q51 := Oom.fuse_both _ _ _ _ _ _ q50 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 let q53 := Oom.L c.E
                 have q56 := fun (q52 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q30 (Oom.dot (Int.negSucc 0) (Oom.L c.H) (Oom.dot (Int.ofNat 1) q53 Oom.dotZ))))) (q54 : Oom.Miss false (Oom.dot
                   (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q30 Oom.dotZ))) => And.left (Oom.Laws.L_div_up _ _ _ (@Eq.refl ℕ (c.E / c.H))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q30 _ _ _
                   (@Oom.Order.step _ _ q53 _ _ _ rfl) rfl) q52) q54
                 have q57 := Oom.fuse_right _ _ _ _ _ _ q5 q6 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                 have q58 := Oom.fuse_right _ _ _ _ _ _ q57 q8 (Int.negSucc 9) (Int.ofNat 10) rfl
                 have q59 := Oom.fuse_right _ _ _ _ _ _ q58 q10 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q60 := Oom.fuse_right _ _ _ _ _ _ q59 q12 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q61 := Oom.fuse_left _ _ _ _ _ _ q60 q53 (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q62 := Oom.fuse_left _ _ _ _ _ _ q61 (Oom.L c.H) (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q63 := Oom.fuse_cancel _ _ _ _ _ _ q62 q30 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q64 := Oom.fuse_both _ _ _ _ _ _ q63 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q65 := Oom.fuse_left _ _ _ _ _ _ q38 q6 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                 have q66 := Oom.fuse_cancel _ _ _ _ _ _ q65 q8 (Int.ofNat 10) (Int.negSucc 9) rfl
                 have q67 := Oom.fuse_left _ _ _ _ _ _ q66 q10 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q68 := Oom.fuse_left _ _ _ _ _ _ q67 q12 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q69 := Oom.fuse_left _ _ _ _ _ _ q68 q53 (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q70 := Oom.fuse_cancel _ _ _ _ _ _ q69 (Oom.L c.H) (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q71 := Oom.fuse_both _ _ _ _ _ _ q70 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q72 := Oom.fuse_cancel _ _ _ _ _ _ q46 q10 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q73 := Oom.fuse_cancel _ _ _ _ _ _ q72 q12 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q74 := Oom.fuse_cancel _ _ _ _ _ _ q73 q53 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q75 := Oom.fuse_both _ _ _ _ _ _ q74 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q76 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.E_eq c))
                 let q77 := Oom.L (c.T * c.P)
                 have q78 := Oom.fuse_right _ _ _ _ _ _ q57 q10 (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q79 := Oom.fuse_right _ _ _ _ _ _ q78 q12 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q80 := Oom.fuse_left _ _ _ _ _ _ q79 q77 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                 have q81 := Oom.fuse_cancel _ _ _ _ _ _ q80 q53 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q82 := Oom.fuse_both _ _ _ _ _ _ q81 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 let q84 := Oom.L c.P
                 let q85 := Oom.L c.T
                 let q87 := Oom.dot (Int.negSucc 0) q77 Oom.dotZ
                 have q88 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (c.T * c.P))
                 have q90 := fun (q83 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q77 (Oom.dot (Int.ofNat 1) q84 (Oom.dot (Int.ofNat 1) q85 Oom.dotZ))))) (q86 : Oom.Miss false (Oom.dot
                   (Int.negSucc 0) Oom.dotU q87)) => And.left q88 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q77 _ _ _ (@Oom.Order.step _ _ q85 q84 _ _ rfl) rfl) q83) q86
                 have q91 := Oom.fuse_left _ _ _ _ _ _ q78 q85 (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q92 := Oom.fuse_right _ _ _ _ _ _ q91 q12 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q93 := Oom.fuse_left _ _ _ _ _ _ q92 q84 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                 have q94 := Oom.fuse_cancel _ _ _ _ _ _ q93 q77 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q95 := Oom.fuse_both _ _ _ _ _ _ q94 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q96 := Oom.fuse_left _ _ _ _ _ _ q46 q10 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q97 := Oom.fuse_left _ _ _ _ _ _ q96 q85 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                 have q98 := Oom.fuse_cancel _ _ _ _ _ _ q97 q12 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q99 := Oom.fuse_cancel _ _ _ _ _ _ q98 q84 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q100 := Oom.fuse_both _ _ _ _ _ _ q99 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q101 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.T_eq c))
                 have q102 := Oom.fuse_right _ _ _ _ _ _ q3 q10 (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q103 := Oom.fuse_left _ _ _ _ _ _ q102 (Oom.L (2 ^ c.dT) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q104 := Oom.fuse_cancel _ _ _ _ _ _ q103 q85 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q105 := Oom.fuse_both _ _ _ _ _ _ q104 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q106 := Oom.fuse_cancel _ _ _ _ _ _ q17 q10 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q107 := Oom.fuse_cancel _ _ _ _ _ _ q106 (Oom.L (2 ^ c.dT) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q108 := Oom.fuse_both _ _ _ _ _ _ q107 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q109 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dT :))
                 have q110 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dT)) (Oom.dot (Int.ofNat 1) q10 Oom.dotZ)) :) q109
                 have q111 := Oom.fuse_pos _ _ _ _ _ _ q108 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q110
                 have q112 := Oom.fuse_neg _ _ _ _ _ _ q105 rfl rfl rfl false false q111
                 have q113 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q85 (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dT)) Oom.dotZ))) :) _ q101 q112
                 have q114 := Oom.fuse_cancel _ _ _ _ _ _ q106 q85 (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q115 := Oom.fuse_both _ _ _ _ _ _ q114 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q116 := Oom.fuse_pos _ _ _ _ _ _ q115 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q113)
                 let q117 := 2 ^ c.h
                 let q118 := Oom.L (q117 * c.h / c.s ^ 4)
                 have q119 := Oom.fuse_right _ _ _ _ _ _ q57 q12 (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q120 := Oom.fuse_left _ _ _ _ _ _ q119 q118 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                 have q121 := Oom.fuse_cancel _ _ _ _ _ _ q120 q84 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q122 := Oom.fuse_both _ _ _ _ _ _ q121 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 let q124 := Oom.L (c.s ^ 4)
                 let q125 := Oom.L (q117 * c.h)
                 let q127 := Oom.dot (Int.negSucc 0) q118 Oom.dotZ
                 have q129 := fun (q123 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q118 (Oom.dot (Int.negSucc 0) q124 (Oom.dot (Int.ofNat 1) q125 Oom.dotZ))))) (q126 : Oom.Miss false (Oom.dot
                   (Int.negSucc 0) Oom.dotU q127)) => And.left (@Oom.Laws.L_div_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q118 _ _ _ (@Oom.Order.step _ _ q125 q124 _ _ rfl) rfl) q123) q126
                 have q130 := Oom.fuse_left _ _ _ _ _ _ q119 q125 (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q131 := Oom.fuse_left _ _ _ _ _ _ q130 q124 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q132 := Oom.fuse_cancel _ _ _ _ _ _ q131 q118 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q133 := Oom.fuse_both _ _ _ _ _ _ q132 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q134 := Oom.fuse_left _ _ _ _ _ _ q18 q6 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                 have q135 := Oom.fuse_left _ _ _ _ _ _ q134 q12 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q136 := Oom.fuse_left _ _ _ _ _ _ q135 q125 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                 have q137 := Oom.fuse_cancel _ _ _ _ _ _ q136 q124 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q138 := Oom.fuse_both _ _ _ _ _ _ q137 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q139 := Oom.fuse_cancel _ _ _ _ _ _ q17 q6 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                 have q140 := Oom.fuse_cancel _ _ _ _ _ _ q139 q12 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q141 := Oom.fuse_cancel _ _ _ _ _ _ q140 q125 (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q142 := Oom.fuse_both _ _ _ _ _ _ q141 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 let q144 := Oom.L c.h
                 let q146 := Oom.dot (Int.negSucc 0) q125 Oom.dotZ
                 have q147 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (q117 * c.h))
                 have q149 := fun (q143 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q125 (Oom.dot (Int.ofNat 1) q144 (Oom.dot (Int.ofNat 1) (Oom.L q117) Oom.dotZ))))) (q145 : Oom.Miss false (Oom.dot
                   (Int.negSucc 0) Oom.dotU q146)) => And.left q147 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q125 _ _ _ (@Oom.Order.step _ _ _ q144 _ _ rfl) rfl) q143) q145
                 have q150 := Oom.fuse_right _ _ _ _ _ _ q3 q6 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                 have q151 := Oom.fuse_right _ _ _ _ _ _ q150 q12 (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q152 := Oom.fuse_left _ _ _ _ _ _ q151 (Oom.L q117) (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q153 := Oom.fuse_left _ _ _ _ _ _ q152 q144 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                 have q154 := Oom.fuse_cancel _ _ _ _ _ _ q153 q125 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q155 := Oom.fuse_both _ _ _ _ _ _ q154 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q156 := Oom.fuse_left _ _ _ _ _ _ q139 q12 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q157 := Oom.fuse_left _ _ _ _ _ _ q156 (Oom.L q117) (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q158 := Oom.fuse_cancel _ _ _ _ _ _ q157 q144 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q159 := Oom.fuse_both _ _ _ _ _ _ q158 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q160 := Oom.fuse_cancel _ _ _ _ _ _ q17 q12 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q161 := Oom.fuse_cancel _ _ _ _ _ _ q160 (Oom.L q117) (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q162 := Oom.fuse_both _ _ _ _ _ _ q161 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q163 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q117) (Oom.dot (Int.ofNat 1) q12 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ q117))
                 have q164 := Oom.fuse_pos _ _ _ _ _ _ q162 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q163
                 have q165 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.h_eq c))
                 have q166 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.p ^ shield 10000 :)) _ (shield_eq 10000) (@Eq.refl Bool true)
                 have q167 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 10000)
                 have q168 := Oom.fuse_right _ _ _ _ _ _ q167 q6 (Int.ofNat 10000) (Int.negSucc 0) rfl
                 have q169 := Oom.fuse_left _ _ _ _ _ _ q168 (Oom.L c.p) (Int.ofNat 10000) (Int.ofNat 1) rfl
                 let q170 := Oom.L (c.p ^ shield 10000)
                 have q171 := Oom.fuse_cancel _ _ _ _ _ _ q169 q170 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q172 := Oom.fuse_both _ _ _ _ _ _ q171 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q173 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.p_eq c))
                 have q174 := Oom.fuse_right _ _ _ _ _ _ q3 q6 (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q175 := Oom.fuse_left _ _ _ _ _ _ q174 (Oom.L (2 ^ c.dp) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q176 := Oom.fuse_cancel _ _ _ _ _ _ q175 (Oom.L c.p) (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q177 := Oom.fuse_both _ _ _ _ _ _ q176 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q178 := Oom.fuse_cancel _ _ _ _ _ _ q17 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q179 := Oom.fuse_cancel _ _ _ _ _ _ q178 (Oom.L (2 ^ c.dp) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q180 := Oom.fuse_both _ _ _ _ _ _ q179 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q181 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dp :))
                 have q182 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dp)) (Oom.dot (Int.ofNat 1) q6 Oom.dotZ)) :) q181
                 have q183 := Oom.fuse_pos _ _ _ _ _ _ q180 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q182
                 have q184 := Oom.fuse_neg _ _ _ _ _ _ q177 rfl rfl rfl false false q183
                 have q185 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.p) (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dp)) Oom.dotZ))) :) _ q173 q184
                 have q186 := Oom.fuse_cancel _ _ _ _ _ _ q178 (Oom.L c.p) (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q187 := Oom.fuse_both _ _ _ _ _ _ q186 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q188 := Oom.fuse_pos _ _ _ _ _ _ q187 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q185)
                 have q189 := Oom.fuse_neg _ _ _ _ _ _ q172 rfl rfl rfl false false q188
                 have q190 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000) (Int.ofNat 1)
                 have q191 := Oom.fuse_right _ _ _ _ _ _ q190 q4 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999) rfl
                 have q192 := Oom.fuse_cancel _ _ _ _ _ _ q191 q6 (Int.negSucc 9999) (Int.ofNat 1) rfl
                 have q193 := Oom.fuse_both _ _ _ _ _ _ q192 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 let q195 := Oom.V (shield 1000000000000000000 * c.dS)
                 have q197 := fun (q194 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q4 (Oom.dot (Int.negSucc 0) q195 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.S_lower c) (@Oom.Order.restore _ _ _ _
                   (@Oom.Order.step _ _ q195 q4 _ _ rfl) q194)
                 have q198 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                 have q199 := Oom.fuse_left _ _ _ _ _ _ q198 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                 have q200 := Oom.fuse_cancel _ _ _ _ _ _ q199 q195 (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q201 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                 have q202 := Oom.fuse_both _ _ _ _ _ _ q200 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                   (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q201
                 let q204 := Oom.V (shield 1000000000000000000 * c.R)
                 have q206 := fun (q203 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) q204 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dS_lower c) (@Oom.Order.restore _ _ _ _
                   (@Oom.Order.step _ _ q204 _ _ _ rfl) q203)
                 let q208 := Oom.V (shield 1000000000000000000 * c.R0)
                 have q210 := fun (q207 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) q208 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R_lower c) (@Oom.Order.restore _ _ _ _
                   (@Oom.Order.step _ _ q208 _ _ _ rfl) q207)
                 have q211 := Oom.fuse_cancel _ _ _ _ _ _ q17 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q212 := Oom.fuse_both _ _ _ _ _ _ q211 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                 let q214 := Oom.V (shield 1000000000000000000 * c.M)
                 have q216 := fun (q213 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) q214 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R0_lower c) (@Oom.Order.restore _ _ _ _
                   (@Oom.Order.step _ _ q214 _ _ _ rfl) q213)
                 have q217 := Oom.fuse_cancel _ _ _ _ _ _ q17 (Oom.V c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q218 := Oom.fuse_both _ _ _ _ _ _ q217 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                 have q221 := fun (q219 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.M) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.M_lower c)
                   (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q219)
                 have q222 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                 have q223 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q222)
                 have q224 := Oom.fuse_cancel _ _ _ _ _ _ q17 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q225 := Oom.fuse_both _ _ _ _ _ _ q224 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                 have q226 := Oom.fuse_pos _ _ _ _ _ _ q225 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q223
                 have q227 := Oom.fuse_left _ _ _ _ _ _ q3 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q228 := Oom.fuse_cancel _ _ _ _ _ _ q227 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q229 := Oom.fuse_both _ _ _ _ _ _ q228 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
                 have q230 := Oom.fuse_neg _ _ _ _ _ _ q229 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q226
                 have q231 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q221 q230)
                 have q232 := Oom.fuse_pos _ _ _ _ _ _ q218 rfl rfl rfl true _ Oom.miss_zero q231
                 have q233 := Oom.fuse_left _ _ _ _ _ _ q198 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                 have q234 := Oom.fuse_cancel _ _ _ _ _ _ q233 q214 (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q235 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000)
                 have q236 := Oom.fuse_both _ _ _ _ _ _ q234 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) q235
                 have q237 := Oom.fuse_neg _ _ _ _ _ _ q236 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q232
                 have q238 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q214 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.M) Oom.dotZ)))) _
                   (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q237
                 have q239 := Oom.fuse_cancel _ _ _ _ _ _ q17 q214 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q240 := Oom.fuse_both _ _ _ _ _ _ q239 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                 have q241 := Oom.fuse_pos _ _ _ _ _ _ q240 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q238)
                 have q242 := Oom.fuse_left _ _ _ _ _ _ q3 q214 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q243 := Oom.fuse_cancel _ _ _ _ _ _ q242 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q244 := Oom.fuse_both _ _ _ _ _ _ q243 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q235
                 have q245 := Oom.fuse_neg _ _ _ _ _ _ q244 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q241
                 have q246 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q216 q245)
                 have q247 := Oom.fuse_pos _ _ _ _ _ _ q212 rfl rfl rfl true _ Oom.miss_zero q246
                 have q248 := Oom.fuse_left _ _ _ _ _ _ q198 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                 have q249 := Oom.fuse_cancel _ _ _ _ _ _ q248 q208 (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q250 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                 have q251 := Oom.fuse_both _ _ _ _ _ _ q249 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q250
                 have q252 := Oom.fuse_neg _ _ _ _ _ _ q251 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q247
                 have q253 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q208 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R0) Oom.dotZ)))) _
                   (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q252
                 have q254 := Oom.fuse_cancel _ _ _ _ _ _ q17 q208 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q255 := Oom.fuse_both _ _ _ _ _ _ q254 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                 have q256 := Oom.fuse_pos _ _ _ _ _ _ q255 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q253)
                 have q257 := Oom.fuse_left _ _ _ _ _ _ q3 q208 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q258 := Oom.fuse_cancel _ _ _ _ _ _ q257 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q259 := Oom.fuse_both _ _ _ _ _ _ q258 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q250
                 have q260 := Oom.fuse_neg _ _ _ _ _ _ q259 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q256
                 have q261 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q210 q260)
                 have q262 := Oom.fuse_cancel _ _ _ _ _ _ q17 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q263 := Oom.fuse_both _ _ _ _ _ _ q262 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                 have q264 := Oom.fuse_pos _ _ _ _ _ _ q263 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q261
                 have q265 := Oom.fuse_left _ _ _ _ _ _ q198 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                 have q266 := Oom.fuse_cancel _ _ _ _ _ _ q265 q204 (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q267 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                 have q268 := Oom.fuse_both _ _ _ _ _ _ q266 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                   (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q267
                 have q269 := Oom.fuse_neg _ _ _ _ _ _ q268 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q264
                 have q270 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q204 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R) Oom.dotZ)))) _
                   (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q269
                 have q271 := Oom.fuse_cancel _ _ _ _ _ _ q17 q204 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q272 := Oom.fuse_both _ _ _ _ _ _ q271 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                   (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                 have q273 := Oom.fuse_pos _ _ _ _ _ _ q272 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q270)
                 have q274 := Oom.fuse_left _ _ _ _ _ _ q3 q204 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q275 := Oom.fuse_cancel _ _ _ _ _ _ q274 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q276 := Oom.fuse_both _ _ _ _ _ _ q275 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                   (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q267
                 have q277 := Oom.fuse_neg _ _ _ _ _ _ q276 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q273
                 have q278 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q206 q277)
                 have q279 := Oom.fuse_cancel _ _ _ _ _ _ q17 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q280 := Oom.fuse_both _ _ _ _ _ _ q279 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                   (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                 have q281 := Oom.fuse_pos _ _ _ _ _ _ q280 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q278
                 have q282 := Oom.fuse_neg _ _ _ _ _ _ q202 rfl rfl rfl false false q281
                 have q283 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q195 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dS) Oom.dotZ)))) _
                   (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q282
                 have q284 := Oom.fuse_cancel _ _ _ _ _ _ q17 q195 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q285 := Oom.fuse_both _ _ _ _ _ _ q284 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                   (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                 have q286 := Oom.fuse_pos _ _ _ _ _ _ q285 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q283)
                 have q287 := Oom.fuse_left _ _ _ _ _ _ q3 q195 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q288 := Oom.fuse_cancel _ _ _ _ _ _ q287 q4 (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q289 := Oom.fuse_both _ _ _ _ _ _ q288 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                   (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q201
                 have q290 := Oom.fuse_neg _ _ _ _ _ _ q289 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q286
                 have q291 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q197 q290)
                 have q292 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000) (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                 have q293 := Oom.fuse_cancel _ _ _ _ _ _ q292 q4 (Int.negSucc 9999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q294 := @Eq.refl ℤ (Int.negSucc 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                 have q295 := Oom.fuse_both _ _ _ _ _ _ q293 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q294
                 have q296 := Oom.fuse_pos _ _ _ _ _ _ q295 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q291
                 have q299 := fun (q297 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q6 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.S)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dp_lower c)
                   (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q6 _ _ rfl) q297)
                 have q300 := Oom.fuse_right _ _ _ _ _ _ q3 q4 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                 have q301 := Oom.fuse_left _ _ _ _ _ _ q300 (Oom.V (shield 1000000000000000000 * c.S)) (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q302 := Oom.fuse_cancel _ _ _ _ _ _ q301 q6 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q303 := Oom.fuse_both _ _ _ _ _ _ q302 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q304 := Oom.fuse_cancel _ _ _ _ _ _ q17 q4 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                 have q305 := Oom.fuse_cancel _ _ _ _ _ _ q304 (Oom.V (shield 1000000000000000000 * c.S)) (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q306 := Oom.fuse_both _ _ _ _ _ _ q305 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q307 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.S)) (Oom.dot (Int.negSucc 999999999999999999) q4 Oom.dotZ)))
                   (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                 have q308 := Oom.fuse_pos _ _ _ _ _ _ q306 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q307
                 have q309 := Oom.fuse_neg _ _ _ _ _ _ q303 rfl rfl rfl false false q308
                 have q310 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q299 q309)
                 have q311 := Oom.fuse_pos _ _ _ _ _ _ q193 rfl rfl rfl true _ q296 q310
                 have q312 := Oom.fuse_cancel _ _ _ _ _ _ q150 q170 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q313 := Oom.fuse_both _ _ _ _ _ _ q312 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                 have q314 := Oom.fuse_neg _ _ _ _ _ _ q313 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q311
                 let q315 := Oom.dot (Int.negSucc 0) q170 Oom.dotZ
                 have q316 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q170 (Oom.dot (Int.ofNat 10000) (Oom.L c.p) Oom.dotZ)))) (Oom.Miss false (Oom.dot
                   (Int.negSucc 0) Oom.dotU q315)) _ q166 q189 q314
                 have q317 := Oom.fuse_cancel _ _ _ _ _ _ q139 q170 (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q318 := Oom.fuse_both _ _ _ _ _ _ q317 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q319 := Oom.fuse_pos _ _ _ _ _ _ q318 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q316)
                 have q320 := Oom.fuse_left _ _ _ _ _ _ q150 q170 (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q321 := Oom.fuse_cancel _ _ _ _ _ _ q320 q144 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q322 := Oom.fuse_both _ _ _ _ _ _ q321 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q323 := Oom.fuse_neg _ _ _ _ _ _ q322 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q319
                 have q324 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q144 (Oom.dot (Int.ofNat 1) q170 Oom.dotZ)))) _ q165 q323
                 have q325 := Oom.fuse_pos _ _ _ _ _ _ q159 rfl rfl rfl true _ q164 (Oom.FM.Forward.toHolds _ _ q324)
                 have q326 := Oom.fuse_neg _ _ _ _ _ _ q155 rfl rfl rfl false false q325
                 have q327 := Oom.fuse_left _ _ _ _ _ _ q17 q6 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                 have q328 := Oom.fuse_right _ _ _ _ _ _ q327 q10 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                 have q329 := Oom.fuse_cancel _ _ _ _ _ _ q328 q12 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q330 := Oom.fuse_both _ _ _ _ _ _ q329 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q331 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000) (Int.ofNat 1)
                 have q332 := Oom.fuse_left _ _ _ _ _ _ q331 q6 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                 have q333 := Oom.fuse_right _ _ _ _ _ _ q332 q8 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
                 have q334 := Oom.fuse_cancel _ _ _ _ _ _ q333 q10 (Int.negSucc 999999999999999999) (Int.ofNat 1) rfl
                 have q335 := Oom.fuse_both _ _ _ _ _ _ q334 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                 have q336 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000) (Int.ofNat 1)
                 have q337 := Oom.fuse_both _ _ _ _ _ _ q336 q6 (Int.negSucc 9999) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999) rfl
                 have q338 := Oom.fuse_cancel _ _ _ _ _ _ q337 q8 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q339 := Oom.fuse_both _ _ _ _ _ _ q338 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q340 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000010000) (Int.ofNat 1)
                 have q341 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999)
                 have q342 := Oom.fuse_right _ _ _ _ _ _ q340 q4 (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999) q341
                 have q343 := Oom.fuse_cancel _ _ _ _ _ _ q342 q6 (Int.negSucc 1000000000000000000000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q344 := Oom.fuse_both _ _ _ _ _ _ q343 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q345 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000010000000000000000000000)
                   (Int.ofNat 1000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                 have q346 := Oom.fuse_cancel _ _ _ _ _ _ q345 q4 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q347 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                 have q348 := Oom.fuse_both _ _ _ _ _ _ q346 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q347
                 have q349 := Oom.fuse_pos _ _ _ _ _ _ q348 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q291
                 have q350 := Oom.fuse_pos _ _ _ _ _ _ q344 rfl rfl rfl true _ q349 q310
                 have q353 := fun (q351 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q8 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.dp)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dJ_lower c)
                   (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q8 _ _ rfl) q351)
                 have q354 := Oom.fuse_right _ _ _ _ _ _ q3 q6 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                 have q355 := Oom.fuse_left _ _ _ _ _ _ q354 (Oom.V (shield 1000000000000000000 * c.dp)) (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q356 := Oom.fuse_cancel _ _ _ _ _ _ q355 q8 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q357 := Oom.fuse_both _ _ _ _ _ _ q356 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q358 := Oom.fuse_cancel _ _ _ _ _ _ q17 q6 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                 have q359 := Oom.fuse_cancel _ _ _ _ _ _ q358 (Oom.V (shield 1000000000000000000 * c.dp)) (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q360 := Oom.fuse_both _ _ _ _ _ _ q359 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q361 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.dp)) (Oom.dot (Int.negSucc 999999999999999999) q6 Oom.dotZ)))
                   (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                 have q362 := Oom.fuse_pos _ _ _ _ _ _ q360 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q361
                 have q363 := Oom.fuse_neg _ _ _ _ _ _ q357 rfl rfl rfl false false q362
                 have q364 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q353 q363)
                 have q365 := Oom.fuse_pos _ _ _ _ _ _ q339 rfl rfl rfl true _ q350 q364
                 have q368 := fun (q366 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q10 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.dJ)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dT_lower c)
                   (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q10 _ _ rfl) q366)
                 have q369 := Oom.fuse_right _ _ _ _ _ _ q3 q8 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                 have q370 := Oom.fuse_left _ _ _ _ _ _ q369 (Oom.V (shield 1000000000000000000 * c.dJ)) (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q371 := Oom.fuse_cancel _ _ _ _ _ _ q370 q10 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q372 := Oom.fuse_both _ _ _ _ _ _ q371 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q373 := Oom.fuse_cancel _ _ _ _ _ _ q17 q8 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                 have q374 := Oom.fuse_cancel _ _ _ _ _ _ q373 (Oom.V (shield 1000000000000000000 * c.dJ)) (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q375 := Oom.fuse_both _ _ _ _ _ _ q374 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q376 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.dJ)) (Oom.dot (Int.negSucc 999999999999999999) q8 Oom.dotZ)))
                   (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                 have q377 := Oom.fuse_pos _ _ _ _ _ _ q375 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q376
                 have q378 := Oom.fuse_neg _ _ _ _ _ _ q372 rfl rfl rfl false false q377
                 have q379 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q368 q378)
                 have q380 := Oom.fuse_pos _ _ _ _ _ _ q335 rfl rfl rfl true _ q365 q379
                 have q383 := fun (q381 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q12 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.dT)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.h_lower c)
                   (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q12 _ _ rfl) q381)
                 have q384 := Oom.fuse_right _ _ _ _ _ _ q3 q10 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                 have q385 := Oom.fuse_left _ _ _ _ _ _ q384 (Oom.V (shield 1000000000000000000 * c.dT)) (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q386 := Oom.fuse_cancel _ _ _ _ _ _ q385 q12 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q387 := Oom.fuse_both _ _ _ _ _ _ q386 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q388 := Oom.fuse_cancel _ _ _ _ _ _ q17 q10 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                 have q389 := Oom.fuse_cancel _ _ _ _ _ _ q388 (Oom.V (shield 1000000000000000000 * c.dT)) (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q390 := Oom.fuse_both _ _ _ _ _ _ q389 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q391 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.dT)) (Oom.dot (Int.negSucc 999999999999999999) q10 Oom.dotZ)))
                   (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                 have q392 := Oom.fuse_pos _ _ _ _ _ _ q390 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q391
                 have q393 := Oom.fuse_neg _ _ _ _ _ _ q387 rfl rfl rfl false false q392
                 have q394 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q383 q393)
                 have q395 := Oom.fuse_pos _ _ _ _ _ _ q330 rfl rfl rfl true _ q380 q394
                 have q396 := Oom.fuse_cancel _ _ _ _ _ _ q151 q125 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q397 := Oom.fuse_both _ _ _ _ _ _ q396 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q398 := Oom.fuse_neg _ _ _ _ _ _ q397 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q395
                 have q399 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q149 q326 q398)
                 have q400 := Oom.fuse_pos _ _ _ _ _ _ q142 rfl rfl rfl true _ Oom.miss_zero q399
                 have q401 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.s ^ 4 :)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
                 have q402 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 4)
                 have q403 := Oom.fuse_right _ _ _ _ _ _ q402 q4 (Int.negSucc 3) (Int.ofNat 1) rfl
                 have q404 := Oom.fuse_left _ _ _ _ _ _ q403 (Oom.L c.s) (Int.negSucc 3) (Int.negSucc 0) rfl
                 have q405 := Oom.fuse_cancel _ _ _ _ _ _ q404 q124 (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q406 := Oom.fuse_both _ _ _ _ _ _ q405 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q409 := fun (q407 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.s) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.S)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _
                   (Scale.s_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q407)
                 have q410 := Oom.fuse_right _ _ _ _ _ _ q3 q4 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q411 := Oom.fuse_left _ _ _ _ _ _ q410 (Oom.L (2 ^ c.S) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q412 := Oom.fuse_cancel _ _ _ _ _ _ q411 (Oom.L c.s) (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q413 := Oom.fuse_both _ _ _ _ _ _ q412 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q414 := Oom.fuse_cancel _ _ _ _ _ _ q17 q4 (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q415 := Oom.fuse_cancel _ _ _ _ _ _ q414 (Oom.L (2 ^ c.S) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q416 := Oom.fuse_both _ _ _ _ _ _ q415 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q417 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.S :))
                 have q418 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.S)) (Oom.dot (Int.negSucc 0) q4 Oom.dotZ)) :) q417
                 have q419 := Oom.fuse_pos _ _ _ _ _ _ q416 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q418
                 have q420 := Oom.fuse_neg _ _ _ _ _ _ q413 rfl rfl rfl false false q419
                 have q421 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q409 q420)
                 have q422 := Oom.fuse_cancel _ _ _ _ _ _ q414 (Oom.L c.s) (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q423 := Oom.fuse_both _ _ _ _ _ _ q422 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q424 := Oom.fuse_pos _ _ _ _ _ _ q423 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q421
                 have q425 := Oom.fuse_neg _ _ _ _ _ _ q406 rfl rfl rfl false false q424
                 have q426 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q124 (Oom.dot (Int.negSucc 3) (Oom.L c.s) Oom.dotZ)))) _ q401 q425
                 have q427 := Oom.fuse_pos _ _ _ _ _ _ q138 rfl rfl rfl true _ q400 (Oom.FM.Forward.toHolds _ _ q426)
                 have q428 := Oom.fuse_neg _ _ _ _ _ _ q133 rfl rfl rfl false false q427
                 have q429 := Oom.fuse_left _ _ _ _ _ _ q331 q4 (Int.ofNat 4) (Int.ofNat 4) rfl
                 have q430 := Oom.fuse_left _ _ _ _ _ _ q429 q6 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                 have q431 := Oom.fuse_right _ _ _ _ _ _ q430 q8 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
                 have q432 := Oom.fuse_cancel _ _ _ _ _ _ q431 q10 (Int.negSucc 999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q433 := Oom.fuse_both _ _ _ _ _ _ q432 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                 have q434 := Oom.fuse_left _ _ _ _ _ _ q336 q4 (Int.ofNat 4) (Int.ofNat 4) rfl
                 have q435 := Oom.fuse_both _ _ _ _ _ _ q434 q6 (Int.negSucc 9999) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999) rfl
                 have q436 := Oom.fuse_cancel _ _ _ _ _ _ q435 q8 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q437 := Oom.fuse_both _ _ _ _ _ _ q436 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q438 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996)
                   (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                 have q439 := Oom.fuse_cancel _ _ _ _ _ _ q438 q4 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q440 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                 have q441 := Oom.fuse_both _ _ _ _ _ _ q439 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q440
                 have q442 := Oom.fuse_pos _ _ _ _ _ _ q441 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q291
                 have q443 := Oom.fuse_both _ _ _ _ _ _ q340 q4 (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995) rfl
                 have q444 := Oom.fuse_cancel _ _ _ _ _ _ q443 q6 (Int.negSucc 1000000000000000000000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q445 := Oom.fuse_both _ _ _ _ _ _ q444 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q446 := Oom.fuse_pos _ _ _ _ _ _ q445 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q442 q310
                 have q447 := Oom.fuse_pos _ _ _ _ _ _ q437 rfl rfl rfl true _ q446 q364
                 have q448 := Oom.fuse_pos _ _ _ _ _ _ q433 rfl rfl rfl true _ q447 q379
                 have q449 := Oom.fuse_right _ _ _ _ _ _ q65 q10 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                 have q450 := Oom.fuse_cancel _ _ _ _ _ _ q449 q12 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q451 := Oom.fuse_both _ _ _ _ _ _ q450 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q452 := Oom.fuse_pos _ _ _ _ _ _ q451 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q448 q394
                 have q453 := Oom.fuse_cancel _ _ _ _ _ _ q119 q118 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q454 := Oom.fuse_both _ _ _ _ _ _ q453 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q455 := Oom.fuse_neg _ _ _ _ _ _ q454 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q452
                 have q456 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q129 q428 q455)
                 have q457 := Oom.fuse_cancel _ _ _ _ _ _ q46 q12 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q458 := Oom.fuse_cancel _ _ _ _ _ _ q457 q118 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q459 := Oom.fuse_both _ _ _ _ _ _ q458 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q460 := Oom.fuse_pos _ _ _ _ _ _ q459 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q456
                 have q461 := Oom.fuse_neg _ _ _ _ _ _ q122 rfl rfl rfl false false q460
                 have q462 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q84 (Oom.dot (Int.ofNat 1) q118 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@Scale.P_eq c))) q461
                 have q463 := Oom.fuse_pos _ _ _ _ _ _ q100 rfl rfl rfl true _ q116 (Oom.FM.Forward.toHolds _ _ q462)
                 have q464 := Oom.fuse_neg _ _ _ _ _ _ q95 rfl rfl rfl false false q463
                 have q465 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001) (Int.ofNat 1)
                 have q466 := Oom.fuse_left _ _ _ _ _ _ q465 q4 (Int.ofNat 4) (Int.ofNat 4) rfl
                 have q467 := Oom.fuse_left _ _ _ _ _ _ q466 q6 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                 have q468 := Oom.fuse_right _ _ _ _ _ _ q467 q8 (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999999) rfl
                 have q469 := Oom.fuse_cancel _ _ _ _ _ _ q468 q10 (Int.negSucc 1000000000000000000) (Int.ofNat 1) rfl
                 have q470 := Oom.fuse_both _ _ _ _ _ _ q469 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                 have q471 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000) (Int.ofNat 1)
                 have q472 := Oom.fuse_left _ _ _ _ _ _ q471 q4 (Int.ofNat 4) (Int.ofNat 4) rfl
                 have q473 := Oom.fuse_both _ _ _ _ _ _ q472 q6 (Int.negSucc 9999) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000001000000000000000000000000000000009999) rfl
                 have q474 := Oom.fuse_cancel _ _ _ _ _ _ q473 q8 (Int.negSucc 1000000000000000000999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q475 := Oom.fuse_both _ _ _ _ _ _ q474 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                 have q476 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000010000) (Int.ofNat 1)
                 have q477 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995)
                 have q478 := Oom.fuse_both _ _ _ _ _ _ q476 q4 (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) q477
                 have q479 := Oom.fuse_cancel _ _ _ _ _ _ q478 q6 (Int.negSucc 1000000000000000001000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q480 := Oom.fuse_both _ _ _ _ _ _ q479 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q481 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996)
                   (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                 have q482 := Oom.fuse_cancel _ _ _ _ _ _ q481 q4 (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q483 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                 have q484 := Oom.fuse_both _ _ _ _ _ _ q482 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q483
                 have q485 := Oom.fuse_pos _ _ _ _ _ _ q484 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q291
                 have q486 := Oom.fuse_pos _ _ _ _ _ _ q480 rfl rfl rfl true _ q485 q310
                 have q487 := Oom.fuse_pos _ _ _ _ _ _ q475 rfl rfl rfl true _ q486 q364
                 have q488 := Oom.fuse_pos _ _ _ _ _ _ q470 rfl rfl rfl true _ q487 q379
                 have q489 := Oom.fuse_both _ _ _ _ _ _ q65 q10 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000) rfl
                 have q490 := Oom.fuse_cancel _ _ _ _ _ _ q489 q12 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q491 := Oom.fuse_both _ _ _ _ _ _ q490 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q492 := Oom.fuse_pos _ _ _ _ _ _ q491 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q488 q394
                 have q493 := Oom.fuse_cancel _ _ _ _ _ _ q79 q77 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q494 := Oom.fuse_both _ _ _ _ _ _ q493 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q495 := Oom.fuse_neg _ _ _ _ _ _ q494 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q492
                 have q496 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q90 q464 q495)
                 have q497 := Oom.fuse_cancel _ _ _ _ _ _ q73 q77 (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q498 := Oom.fuse_both _ _ _ _ _ _ q497 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q499 := Oom.fuse_pos _ _ _ _ _ _ q498 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q496
                 have q500 := Oom.fuse_neg _ _ _ _ _ _ q82 rfl rfl rfl false false q499
                 have q501 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q53 (Oom.dot (Int.ofNat 1) q77 Oom.dotZ)))) _ q76 q500
                 have q502 := Oom.fuse_pos _ _ _ _ _ _ q75 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q501)
                 have q505 := fun (q503 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.H) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dH)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _
                   (Scale.H_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q503)
                 have q506 := Oom.fuse_right _ _ _ _ _ _ q3 q8 (Int.negSucc 9) (Int.ofNat 10) rfl
                 have q507 := Oom.fuse_left _ _ _ _ _ _ q506 (Oom.L (2 ^ c.dH) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q508 := Oom.fuse_cancel _ _ _ _ _ _ q507 (Oom.L c.H) (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q509 := Oom.fuse_both _ _ _ _ _ _ q508 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q510 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dH :))
                 have q513 := fun (q511 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dH) (Oom.dot (Int.negSucc 0) (Oom.V (10 * c.dJ)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _
                   (Scale.dH_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q511)
                 have q514 := Oom.fuse_cancel _ _ _ _ _ _ q17 q8 (Int.ofNat 10) (Int.negSucc 9) rfl
                 have q515 := Oom.fuse_cancel _ _ _ _ _ _ q514 (Oom.V (10 * c.dJ)) (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q516 := Oom.fuse_both _ _ _ _ _ _ q515 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q517 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ (10 * c.dJ)) _ (@Eq.refl ℕ 10)
                 have q518 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (10 * c.dJ)) (Oom.dot (Int.negSucc 9) q8 Oom.dotZ))) q517
                 have q519 := Oom.fuse_pos _ _ _ _ _ _ q516 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q518
                 have q520 := Oom.fuse_left _ _ _ _ _ _ q506 (Oom.V (10 * c.dJ)) (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q521 := Oom.fuse_cancel _ _ _ _ _ _ q520 (Oom.V c.dH) (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q522 := Oom.fuse_both _ _ _ _ _ _ q521 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q523 := Oom.fuse_neg _ _ _ _ _ _ q522 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q519
                 have q524 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q513 q523)
                 have q525 := Oom.fuse_cancel _ _ _ _ _ _ q514 (Oom.V c.dH) (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q526 := Oom.fuse_both _ _ _ _ _ _ q525 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q527 := Oom.fuse_pos _ _ _ _ _ _ q526 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q524
                 have q528 := Oom.fuse_left _ _ _ _ _ _ q506 (Oom.V c.dH) (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q529 := Oom.fuse_cancel _ _ _ _ _ _ q528 (Oom.L (2 ^ c.dH) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q530 := Oom.fuse_both _ _ _ _ _ _ q529 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q531 := Oom.fuse_neg _ _ _ _ _ _ q530 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q527
                 have q532 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dH)) (Oom.dot (Int.negSucc 0) (Oom.V c.dH) Oom.dotZ))) :) _ q510 q531
                 have q533 := Oom.fuse_cancel _ _ _ _ _ _ q514 (Oom.L (2 ^ c.dH) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q534 := Oom.fuse_both _ _ _ _ _ _ q533 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q535 := Oom.fuse_pos _ _ _ _ _ _ q534 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q532)
                 have q536 := Oom.fuse_neg _ _ _ _ _ _ q509 rfl rfl rfl false false q535
                 have q537 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q505 q536)
                 have q538 := Oom.fuse_pos _ _ _ _ _ _ q71 rfl rfl rfl true _ q502 q537
                 have q539 := Oom.fuse_neg _ _ _ _ _ _ q64 rfl rfl rfl false false q538
                 have q540 := Oom.fuse_left _ _ _ _ _ _ q65 q8 (Int.ofNat 10) (Int.ofNat 10) rfl
                 have q541 := Oom.fuse_both _ _ _ _ _ _ q540 q10 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000) (@Eq.refl ℤ (Int.negSucc 1000000000000000000))
                 have q542 := Oom.fuse_cancel _ _ _ _ _ _ q541 q12 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q543 := Oom.fuse_both _ _ _ _ _ _ q542 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q544 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990) (Int.ofNat 1)
                 have q545 := Oom.fuse_left _ _ _ _ _ _ q544 q4 (Int.ofNat 4) (Int.ofNat 4) rfl
                 have q546 := Oom.fuse_both _ _ _ _ _ _ q545 q6 (Int.negSucc 9999) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999990000000000000009999) rfl
                 have q547 := Oom.fuse_cancel _ _ _ _ _ _ q546 q8 (Int.negSucc 1000000000000000000999999999999999989) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q548 := Oom.fuse_both _ _ _ _ _ _ q547 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                 have q549 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990000000000000010000) (Int.ofNat 1)
                 have q550 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999990000000000000009999999999999999999995)
                 have q551 := Oom.fuse_both _ _ _ _ _ _ q549 q4 (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999990000000000000009999999999999999999995) q550
                 have q552 := Oom.fuse_cancel _ _ _ _ _ _ q551 q6 (Int.negSucc 1000000000000000000999999999999999990000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q553 := Oom.fuse_both _ _ _ _ _ _ q552 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q554 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990000000000000009999999999999999999996)
                   (Int.ofNat 1000000000000000000999999999999999990000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                 have q555 := Oom.fuse_cancel _ _ _ _ _ _ q554 q4 (Int.negSucc 1000000000000000000999999999999999990000000000000009999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q556 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999990000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                 have q557 := Oom.fuse_both _ _ _ _ _ _ q555 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q556
                 have q558 := Oom.fuse_pos _ _ _ _ _ _ q557 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q291
                 have q559 := Oom.fuse_pos _ _ _ _ _ _ q553 rfl rfl rfl true _ q558 q310
                 have q560 := Oom.fuse_pos _ _ _ _ _ _ q548 rfl rfl rfl true _ q559 q364
                 have q561 := Oom.fuse_both _ _ _ _ _ _ q467 q8 (Int.ofNat 10) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999989) rfl
                 have q562 := Oom.fuse_cancel _ _ _ _ _ _ q561 q10 (Int.negSucc 1000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q563 := Oom.fuse_both _ _ _ _ _ _ q562 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q564 := Oom.fuse_pos _ _ _ _ _ _ q563 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q560 q379
                 have q565 := Oom.fuse_pos _ _ _ _ _ _ q543 rfl rfl rfl true _ q564 q394
                 have q566 := Oom.fuse_cancel _ _ _ _ _ _ q60 q30 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q567 := Oom.fuse_both _ _ _ _ _ _ q566 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q568 := Oom.fuse_neg _ _ _ _ _ _ q567 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q565
                 have q569 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q56 q539 q568)
                 have q570 := Oom.fuse_pos _ _ _ _ _ _ q51 rfl rfl rfl true _ Oom.miss_zero q569
                 have q571 := Oom.fuse_right _ _ _ _ _ _ q3 q6 (Int.ofNat 2000000000) (Int.negSucc 1999999999) rfl
                 have q572 := Oom.fuse_left _ _ _ _ _ _ q571 (Oom.V (shield 2000000000 * c.dp)) (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q573 := Oom.fuse_cancel _ _ _ _ _ _ q572 q29 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q574 := Oom.fuse_both _ _ _ _ _ _ q573 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q575 := Oom.fuse_cancel _ _ _ _ _ _ q17 q6 (Int.negSucc 1999999999) (Int.ofNat 2000000000) rfl
                 have q576 := Oom.fuse_cancel _ _ _ _ _ _ q575 (Oom.V (shield 2000000000 * c.dp)) (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q577 := Oom.fuse_both _ _ _ _ _ _ q576 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q578 := Oom.Laws.V_mul_l_up _ _ _ (@Eq.refl ℕ (shield 2000000000 * c.dp)) _ (shield_eq 2000000000)
                 have q579 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (shield 2000000000 * c.dp)) (Oom.dot (Int.ofNat 2000000000) q6 Oom.dotZ))) q578
                 have q580 := Oom.fuse_pos _ _ _ _ _ _ q577 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q579
                 have q581 := Oom.fuse_neg _ _ _ _ _ _ q574 rfl rfl rfl false false q580
                 have q582 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q29 (Oom.dot (Int.ofNat 1) (Oom.V (shield 2000000000 * c.dp)) Oom.dotZ)))) _ (Oom.Laws.L_powTwo_up _ _
                   (@Eq.refl ℕ q27)) q581
                 have q583 := Oom.fuse_pos _ _ _ _ _ _ q45 rfl rfl rfl true _ q570 (Oom.FM.Forward.toHolds _ _ q582)
                 have q584 := Oom.fuse_neg _ _ _ _ _ _ q37 rfl rfl rfl false false q583
                 have q585 := Oom.fuse_left _ _ _ _ _ _ q38 q6 (Int.negSucc 2000009999) (Int.negSucc 2000009999) rfl
                 have q586 := Oom.fuse_left _ _ _ _ _ _ q585 q8 (Int.ofNat 10) (Int.ofNat 10) rfl
                 have q587 := Oom.fuse_both _ _ _ _ _ _ q586 q10 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000) (@Eq.refl ℤ (Int.negSucc 1000000000000000000))
                 have q588 := Oom.fuse_cancel _ _ _ _ _ _ q587 q12 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q589 := Oom.fuse_both _ _ _ _ _ _ q588 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                 have q590 := Oom.fuse_left _ _ _ _ _ _ q466 q6 (Int.negSucc 2000009999) (Int.negSucc 2000009999) rfl
                 have q591 := Oom.fuse_both _ _ _ _ _ _ q590 q8 (Int.ofNat 10) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999989) rfl
                 have q592 := Oom.fuse_cancel _ _ _ _ _ _ q591 q10 (Int.negSucc 1000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q593 := Oom.fuse_both _ _ _ _ _ _ q592 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q594 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990000000002000010000) (Int.ofNat 1)
                 have q595 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999990000000002000009999999999999999999995)
                 have q596 := Oom.fuse_both _ _ _ _ _ _ q594 q4 (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999990000000002000009999999999999999999995) q595
                 have q597 := Oom.fuse_cancel _ _ _ _ _ _ q596 q6 (Int.negSucc 1000000000000000000999999999999999990000000002000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q598 := Oom.fuse_both _ _ _ _ _ _ q597 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q599 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990000000002000009999999999999999999996)
                   (Int.ofNat 1000000000000000000999999999999999990000000002000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                 have q600 := Oom.fuse_cancel _ _ _ _ _ _ q599 q4 (Int.negSucc 1000000000000000000999999999999999990000000002000009999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q601 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999990000000002000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                 have q602 := Oom.fuse_both _ _ _ _ _ _ q600 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q601
                 have q603 := Oom.fuse_pos _ _ _ _ _ _ q602 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q291
                 have q604 := Oom.fuse_pos _ _ _ _ _ _ q598 rfl rfl rfl true _ q603 q310
                 have q605 := Oom.fuse_both _ _ _ _ _ _ q545 q6 (Int.negSucc 2000009999) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999990000000002000009999) rfl
                 have q606 := Oom.fuse_cancel _ _ _ _ _ _ q605 q8 (Int.negSucc 1000000000000000000999999999999999989) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q607 := Oom.fuse_both _ _ _ _ _ _ q606 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q608 := Oom.fuse_pos _ _ _ _ _ _ q607 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q604 q364
                 have q609 := Oom.fuse_pos _ _ _ _ _ _ q593 rfl rfl rfl true _ q608 q379
                 have q610 := Oom.fuse_pos _ _ _ _ _ _ q589 rfl rfl rfl true _ q609 q394
                 have q611 := Oom.fuse_cancel _ _ _ _ _ _ q13 q28 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q612 := Oom.fuse_both _ _ _ _ _ _ q611 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q613 := Oom.fuse_neg _ _ _ _ _ _ q612 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q610
                 have q614 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q33 q584 q613)
                 have q615 := Oom.fuse_cancel _ _ _ _ _ _ q22 q28 (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q616 := Oom.fuse_both _ _ _ _ _ _ q615 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q617 := Oom.fuse_pos _ _ _ _ _ _ q616 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q614
                 have q618 := Oom.fuse_left _ _ _ _ _ _ q13 q28 (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q619 := Oom.fuse_cancel _ _ _ _ _ _ q618 (Oom.L (toll c (shield 2000000000))) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q620 := Oom.fuse_both _ _ _ _ _ _ q619 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q621 := Oom.fuse_neg _ _ _ _ _ _ q620 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q617
                 have q622 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (toll c (shield 2000000000))) (Oom.dot (Int.ofNat 1) q28 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _
                   (@Oom.eq_le _ _ rfl)) q621
                 have q623 := Oom.fuse_cancel _ _ _ _ _ _ q22 (Oom.L (toll c (shield 2000000000))) (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q624 := Oom.fuse_both _ _ _ _ _ _ q623 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q625 := Oom.fuse_pos _ _ _ _ _ _ q624 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q622)
                 have q626 := Oom.fuse_left _ _ _ _ _ _ q13 (Oom.L (toll c (shield 2000000000))) (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q627 := Oom.fuse_cancel _ _ _ _ _ _ q626 (Oom.L (budget c)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q628 := Oom.fuse_both _ _ _ _ _ _ q627 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q629 := Oom.fuse_neg _ _ _ _ _ _ q628 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q625
                 have q630 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (budget c)) (Oom.dot (Int.ofNat 1) (Oom.L (toll c (shield 2000000000))) Oom.dotZ)))) _
                   (Oom.Laws.L_leRow _ _ q25) q629
                 have q631 := Oom.fuse_pos _ _ _ _ _ _ q24 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q630)
                 have q632 := Oom.fuse_neg _ _ _ _ _ _ q16 rfl rfl rfl false false q631
                 have q633 := Oom.fuse_cancel _ _ _ _ _ _ q17 q4 (Int.negSucc 3) (Int.ofNat 4) rfl
                 have q634 := Oom.fuse_both _ _ _ _ _ _ q633 q6 (Int.ofNat 2000010000) (Int.negSucc 9999) (Int.ofNat 2000000000) rfl
                 have q635 := Oom.fuse_both _ _ _ _ _ _ q634 q8 (Int.negSucc 9) (Int.ofNat 9) (Int.negSucc 0) rfl
                 have q636 := Oom.fuse_cancel _ _ _ _ _ _ q635 q10 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q637 := Oom.fuse_cancel _ _ _ _ _ _ q636 q12 (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q638 := Oom.fuse_cancel _ _ _ _ _ _ q637 (Oom.L (Nat.card I)) (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q639 := Oom.fuse_both _ _ _ _ _ _ q638 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q640 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 999999998000000000)
                 have q641 := Oom.fuse_both _ _ _ _ _ _ q640 q6 (Int.ofNat 2000000000) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                 have q642 := Oom.fuse_cancel _ _ _ _ _ _ q641 q8 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q643 := Oom.fuse_both _ _ _ _ _ _ q642 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q644 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000)
                 have q645 := Oom.fuse_right _ _ _ _ _ _ q644 q4 (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                 have q646 := Oom.fuse_cancel _ _ _ _ _ _ q645 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q647 := Oom.fuse_both _ _ _ _ _ _ q646 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q648 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                 have q649 := Oom.fuse_cancel _ _ _ _ _ _ q648 q4 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q650 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                 have q651 := Oom.fuse_both _ _ _ _ _ _ q649 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q650
                 have q652 := Oom.fuse_pos _ _ _ _ _ _ q651 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q291
                 have q653 := Oom.fuse_pos _ _ _ _ _ _ q647 rfl rfl rfl true _ q652 q310
                 have q654 := Oom.fuse_pos _ _ _ _ _ _ q643 rfl rfl rfl true _ q653 q364
                 have q658 := Oom.fuse_right _ _ _ _ _ _ q3 q4 (Int.ofNat 4) (Int.negSucc 3) rfl
                 have q659 := Oom.fuse_right _ _ _ _ _ _ q658 q6 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                 have q660 := Oom.fuse_right _ _ _ _ _ _ q659 q8 (Int.ofNat 9) (Int.negSucc 8) rfl
                 have q661 := Oom.fuse_right _ _ _ _ _ _ q660 q10 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                 have q662 := Oom.fuse_right _ _ _ _ _ _ q661 q12 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q663 := Oom.fuse_left _ _ _ _ _ _ q662 (Oom.L q2) (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q664 := Oom.fuse_cancel _ _ _ _ _ _ q663 (Oom.L (Nat.card I)) (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q665 := Oom.fuse_both _ _ _ _ _ _ q664 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q666 := Oom.fuse_cancel _ _ _ _ _ _ q633 q6 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                 have q667 := Oom.fuse_cancel _ _ _ _ _ _ q666 q8 (Int.negSucc 8) (Int.ofNat 9) rfl
                 have q668 := Oom.fuse_cancel _ _ _ _ _ _ q667 q10 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q669 := Oom.fuse_cancel _ _ _ _ _ _ q668 q12 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q670 := Oom.fuse_cancel _ _ _ _ _ _ q669 (Oom.L q2) (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q671 := Oom.fuse_both _ _ _ _ _ _ q670 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 let q673 := Oom.L (c.E / c.J ^ 9)
                 have q675 := fun (q672 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q2) (Oom.dot (Int.negSucc 0) q673 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ q2 (@Eq.refl ℕ (c.E / c.J ^ 9 :)))
                   (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q673 _ _ _ rfl) q672)
                 let q677 := Oom.L (c.J ^ 9)
                 let q679 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q677 Oom.dotZ)
                 have q680 := Oom.binary_num _ _ (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true)
                 have q681 := Oom.binary_eq _ _ (Scale.T_eq c) (Binary.pow c.dT q680)
                 have q682 := Oom.binary_eq _ _ (Scale.p_eq c) (Binary.pow c.dp q680)
                 have q683 := Oom.binary_eq _ _ (Scale.h_eq c) (Binary.pow (shield 10000) q682)
                 have q684 := Oom.binary_eq _ _ (Scale.s_eq c) (Binary.pow c.S q680)
                 have q685 := Binary.div (Binary.mul (Binary.pow c.h q680) q683) (Binary.pow 4 q684)
                 have q686 := Binary.mul q681 (Oom.binary_eq _ _ (Scale.P_eq c) q685)
                 have q687 := Oom.binary_eq _ _ (Scale.J_eq c) (Binary.pow c.dJ q680)
                 have q689 := fun (q676 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q673 (Oom.dot (Int.ofNat 1) q677 (Oom.dot (Int.negSucc 0) q53 Oom.dotZ))))) (q678 : Oom.Miss false q679) =>
                   Oom.Laws.L_div_exact _ _ _ rfl (Oom.binary_eq _ _ (Scale.E_eq c) q686) (Binary.pow 9 q687) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q673 _ _ _ (@Oom.Order.step _ _ q53 q677 _ _ rfl) rfl) q676) q678
                 have q690 := Oom.fuse_left _ _ _ _ _ _ q662 q53 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q691 := Oom.fuse_left _ _ _ _ _ _ q690 q677 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                 have q692 := Oom.fuse_cancel _ _ _ _ _ _ q691 q673 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q693 := Oom.fuse_both _ _ _ _ _ _ q692 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q694 := Oom.fuse_left _ _ _ _ _ _ q17 q4 (Int.negSucc 3) (Int.negSucc 3) rfl
                 have q695 := Oom.fuse_left _ _ _ _ _ _ q694 q6 (Int.ofNat 10000) (Int.ofNat 10000) rfl
                 have q696 := Oom.fuse_cancel _ _ _ _ _ _ q695 q8 (Int.negSucc 8) (Int.ofNat 9) rfl
                 have q697 := Oom.fuse_left _ _ _ _ _ _ q696 q10 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                 have q698 := Oom.fuse_left _ _ _ _ _ _ q697 q12 (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q699 := Oom.fuse_left _ _ _ _ _ _ q698 q53 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q700 := Oom.fuse_cancel _ _ _ _ _ _ q699 q677 (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q701 := Oom.fuse_both _ _ _ _ _ _ q700 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q702 := Oom.fuse_cancel _ _ _ _ _ _ q666 q10 (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q703 := Oom.fuse_cancel _ _ _ _ _ _ q702 q12 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q704 := Oom.fuse_cancel _ _ _ _ _ _ q703 q53 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q705 := Oom.fuse_both _ _ _ _ _ _ q704 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q708 := fun (q706 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q53 q87))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.E_eq c))) (@Oom.Order.restore _ _ _ _
                   (@Oom.Order.step _ _ q77 q53 _ q87 rfl) q706)
                 have q709 := Oom.fuse_right _ _ _ _ _ _ q659 q10 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q710 := Oom.fuse_right _ _ _ _ _ _ q709 q12 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                 have q711 := Oom.fuse_left _ _ _ _ _ _ q710 q77 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q712 := Oom.fuse_cancel _ _ _ _ _ _ q711 q53 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q713 := Oom.fuse_both _ _ _ _ _ _ q712 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q718 := fun (q714 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q77 (Oom.dot (Int.negSucc 0) q84 (Oom.dot (Int.negSucc 0) q85 Oom.dotZ))))) (q715 : Oom.Miss false (Oom.dot
                   (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q85 Oom.dotZ))) (q716 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q84 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl
                   (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q77 _ _ _ (@Oom.Order.step _ _ q85 q84 _ _ rfl) rfl) q714) q715 q716
                 have q719 := Oom.fuse_left _ _ _ _ _ _ q709 q85 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q720 := Oom.fuse_right _ _ _ _ _ _ q719 q12 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                 have q721 := Oom.fuse_left _ _ _ _ _ _ q720 q84 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q722 := Oom.fuse_cancel _ _ _ _ _ _ q721 q77 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q723 := Oom.fuse_both _ _ _ _ _ _ q722 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q724 := Oom.fuse_left _ _ _ _ _ _ q666 q10 (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q725 := Oom.fuse_left _ _ _ _ _ _ q724 q85 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q726 := Oom.fuse_cancel _ _ _ _ _ _ q725 q12 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q727 := Oom.fuse_cancel _ _ _ _ _ _ q726 q84 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q728 := Oom.fuse_both _ _ _ _ _ _ q727 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q731 := fun (q729 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q85 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dT)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _
                   (Scale.T_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q85 _ _ rfl) q729)
                 have q732 := Oom.fuse_right _ _ _ _ _ _ q3 q10 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q733 := Oom.fuse_left _ _ _ _ _ _ q732 (Oom.L (2 ^ c.dT) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q734 := Oom.fuse_cancel _ _ _ _ _ _ q733 q85 (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q735 := Oom.fuse_both _ _ _ _ _ _ q734 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q736 := Oom.fuse_cancel _ _ _ _ _ _ q17 q10 (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q737 := Oom.fuse_cancel _ _ _ _ _ _ q736 (Oom.L (2 ^ c.dT) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q738 := Oom.fuse_both _ _ _ _ _ _ q737 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q739 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dT :))
                 have q740 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dT)) (Oom.dot (Int.negSucc 0) q10 Oom.dotZ)) :) q739
                 have q741 := Oom.fuse_pos _ _ _ _ _ _ q738 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q740
                 have q742 := Oom.fuse_neg _ _ _ _ _ _ q735 rfl rfl rfl false false q741
                 have q743 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q731 q742)
                 have q744 := Oom.fuse_cancel _ _ _ _ _ _ q736 q85 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q745 := Oom.fuse_both _ _ _ _ _ _ q744 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q746 := Oom.fuse_pos _ _ _ _ _ _ q745 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q743
                 have q749 := fun (q747 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q84 q127))) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@Oom.eq_bwd _ _ (Scale.P_eq c))) (@Oom.Order.restore _ _ _ _
                   (@Oom.Order.step _ _ q118 q84 _ q127 rfl) q747)
                 have q750 := Oom.fuse_right _ _ _ _ _ _ q659 q12 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q751 := Oom.fuse_left _ _ _ _ _ _ q750 q118 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q752 := Oom.fuse_cancel _ _ _ _ _ _ q751 q84 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q753 := Oom.fuse_both _ _ _ _ _ _ q752 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 let q756 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q124 Oom.dotZ)
                 have q758 := fun (q754 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q118 (Oom.dot (Int.ofNat 1) q124 q146)))) (q755 : Oom.Miss false q756) => Oom.Laws.L_div_exact _ _ _ rfl (Binary.mul
                   (Binary.pow c.h q680) q683) (Binary.pow 4 q684) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q118 _ _ _ (@Oom.Order.step _ _ q125 q124 _ q146 rfl) rfl) q754) q755
                 have q759 := Oom.fuse_left _ _ _ _ _ _ q750 q125 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q760 := Oom.fuse_left _ _ _ _ _ _ q759 q124 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                 have q761 := Oom.fuse_cancel _ _ _ _ _ _ q760 q118 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q762 := Oom.fuse_both _ _ _ _ _ _ q761 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q763 := Oom.fuse_left _ _ _ _ _ _ q633 q6 (Int.ofNat 10000) (Int.ofNat 10000) rfl
                 have q764 := Oom.fuse_left _ _ _ _ _ _ q763 q12 (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q765 := Oom.fuse_left _ _ _ _ _ _ q764 q125 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q766 := Oom.fuse_cancel _ _ _ _ _ _ q765 q124 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q767 := Oom.fuse_both _ _ _ _ _ _ q766 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q768 := Oom.fuse_cancel _ _ _ _ _ _ q17 q6 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                 have q769 := Oom.fuse_cancel _ _ _ _ _ _ q768 q12 (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q770 := Oom.fuse_cancel _ _ _ _ _ _ q769 q125 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q771 := Oom.fuse_both _ _ _ _ _ _ q770 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 let q773 := Oom.dot (Int.negSucc 0) (Oom.L q117) Oom.dotZ
                 have q777 := fun (q772 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q125 (Oom.dot (Int.negSucc 0) q144 q773)))) (q774 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q773))
                   (q775 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q144 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q125 _ _ _
                   (@Oom.Order.step _ _ _ q144 _ q773 rfl) rfl) q772) q774 q775
                 have q778 := Oom.fuse_right _ _ _ _ _ _ q3 q6 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                 have q779 := Oom.fuse_right _ _ _ _ _ _ q778 q12 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q780 := Oom.fuse_left _ _ _ _ _ _ q779 (Oom.L q117) (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q781 := Oom.fuse_left _ _ _ _ _ _ q780 q144 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q782 := Oom.fuse_cancel _ _ _ _ _ _ q781 q125 (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q783 := Oom.fuse_both _ _ _ _ _ _ q782 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q784 := Oom.fuse_left _ _ _ _ _ _ q768 q12 (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q785 := Oom.fuse_left _ _ _ _ _ _ q784 (Oom.L q117) (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q786 := Oom.fuse_cancel _ _ _ _ _ _ q785 q144 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q787 := Oom.fuse_both _ _ _ _ _ _ q786 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q788 := Oom.fuse_cancel _ _ _ _ _ _ q17 q12 (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q789 := Oom.fuse_cancel _ _ _ _ _ _ q788 (Oom.L q117) (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q790 := Oom.fuse_both _ _ _ _ _ _ q789 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q791 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q117) (Oom.dot (Int.negSucc 0) q12 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ q117))
                 have q792 := Oom.fuse_pos _ _ _ _ _ _ q790 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q791
                 have q795 := fun (q793 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q144 q315))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.h_eq c))) (@Oom.Order.restore _ _ _ _
                   (@Oom.Order.step _ _ q170 q144 _ q315 rfl) q793)
                 have q796 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.p ^ shield 10000 :)) _ (shield_eq 10000) (@Eq.refl Bool true)
                 have q797 := Oom.fuse_right _ _ _ _ _ _ q167 q6 (Int.negSucc 9999) (Int.ofNat 1) rfl
                 have q798 := Oom.fuse_left _ _ _ _ _ _ q797 (Oom.L c.p) (Int.negSucc 9999) (Int.negSucc 0) rfl
                 have q799 := Oom.fuse_cancel _ _ _ _ _ _ q798 q170 (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q800 := Oom.fuse_both _ _ _ _ _ _ q799 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q803 := fun (q801 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.p) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dp)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _
                   (Scale.p_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q801)
                 have q804 := Oom.fuse_right _ _ _ _ _ _ q3 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q805 := Oom.fuse_left _ _ _ _ _ _ q804 (Oom.L (2 ^ c.dp) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q806 := Oom.fuse_cancel _ _ _ _ _ _ q805 (Oom.L c.p) (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q807 := Oom.fuse_both _ _ _ _ _ _ q806 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q808 := Oom.fuse_cancel _ _ _ _ _ _ q17 q6 (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q809 := Oom.fuse_cancel _ _ _ _ _ _ q808 (Oom.L (2 ^ c.dp) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q810 := Oom.fuse_both _ _ _ _ _ _ q809 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q811 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dp :))
                 have q812 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dp)) (Oom.dot (Int.negSucc 0) q6 Oom.dotZ)) :) q811
                 have q813 := Oom.fuse_pos _ _ _ _ _ _ q810 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q812
                 have q814 := Oom.fuse_neg _ _ _ _ _ _ q807 rfl rfl rfl false false q813
                 have q815 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q803 q814)
                 have q816 := Oom.fuse_cancel _ _ _ _ _ _ q808 (Oom.L c.p) (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q817 := Oom.fuse_both _ _ _ _ _ _ q816 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q818 := Oom.fuse_pos _ _ _ _ _ _ q817 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q815
                 have q819 := Oom.fuse_neg _ _ _ _ _ _ q800 rfl rfl rfl false false q818
                 have q820 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q170 (Oom.dot (Int.negSucc 9999) (Oom.L c.p) Oom.dotZ)))) _ q796 q819
                 have q821 := Oom.fuse_cancel _ _ _ _ _ _ q768 q170 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q822 := Oom.fuse_both _ _ _ _ _ _ q821 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q823 := Oom.fuse_pos _ _ _ _ _ _ q822 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q820)
                 have q824 := Oom.fuse_left _ _ _ _ _ _ q778 q170 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q825 := Oom.fuse_cancel _ _ _ _ _ _ q824 q144 (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q826 := Oom.fuse_both _ _ _ _ _ _ q825 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q827 := Oom.fuse_neg _ _ _ _ _ _ q826 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q823
                 have q828 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q795 q827)
                 have q829 := Oom.fuse_pos _ _ _ _ _ _ q787 rfl rfl rfl true _ q792 q828
                 have q830 := Oom.fuse_neg _ _ _ _ _ _ q783 rfl rfl rfl false false q829
                 have q831 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                 have q832 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                 have q833 := Oom.fuse_right _ _ _ _ _ _ q831 q4 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) q832
                 have q834 := Oom.fuse_cancel _ _ _ _ _ _ q833 q6 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q835 := Oom.fuse_both _ _ _ _ _ _ q834 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q836 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                   (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                 have q837 := Oom.fuse_cancel _ _ _ _ _ _ q836 q4 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q838 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                 have q839 := Oom.fuse_both _ _ _ _ _ _ q837 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q838
                 have q840 := Oom.fuse_pos _ _ _ _ _ _ q839 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q291
                 have q841 := Oom.fuse_pos _ _ _ _ _ _ q835 rfl rfl rfl false _ q840 q310
                 have q842 := Oom.fuse_right _ _ _ _ _ _ q336 q6 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                 have q843 := Oom.fuse_cancel _ _ _ _ _ _ q842 q8 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q844 := Oom.fuse_both _ _ _ _ _ _ q843 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q845 := Oom.fuse_pos _ _ _ _ _ _ q844 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q841 q364
                 have q846 := Oom.fuse_right _ _ _ _ _ _ q331 q8 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
                 have q847 := Oom.fuse_cancel _ _ _ _ _ _ q846 q10 (Int.negSucc 999999999999999999) (Int.ofNat 1) rfl
                 have q848 := Oom.fuse_both _ _ _ _ _ _ q847 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q849 := Oom.fuse_pos _ _ _ _ _ _ q848 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q845 q379
                 have q850 := Oom.fuse_right _ _ _ _ _ _ q17 q10 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                 have q851 := Oom.fuse_cancel _ _ _ _ _ _ q850 q12 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q852 := Oom.fuse_both _ _ _ _ _ _ q851 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q853 := Oom.fuse_pos _ _ _ _ _ _ q852 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q849 q394
                 have q854 := Oom.fuse_right _ _ _ _ _ _ q17 q12 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q855 := Oom.fuse_cancel _ _ _ _ _ _ q854 (Oom.L q117) (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q856 := Oom.fuse_both _ _ _ _ _ _ q855 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                 have q857 := Oom.fuse_pos _ _ _ _ _ _ q856 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q853 q791
                 let q858 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q125 (Oom.dot (Int.negSucc 0) q12 (Oom.dot (Int.negSucc 9999) q6 Oom.dotZ)))
                 have q859 := Oom.FM.Forward.constImp (Oom.Miss false q858) _ q857
                 have q860 := Oom.fuse_right _ _ _ _ _ _ q17 q6 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                 have q861 := Oom.fuse_cancel _ _ _ _ _ _ q860 q144 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q862 := Oom.fuse_both _ _ _ _ _ _ q861 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                 have q863 := Oom.fuse_pos _ _ _ _ _ _ q295 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q291
                 have q864 := Oom.fuse_pos _ _ _ _ _ _ q193 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q863 q310
                 have q865 := Oom.fuse_pos _ _ _ _ _ _ q862 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q864 q828
                 have q866 := Oom.FM.Forward.constImp (Oom.Miss false q858) _ q865
                 have q867 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q777 q830 q859 q866)
                 have q868 := Oom.fuse_pos _ _ _ _ _ _ q771 rfl rfl rfl true _ Oom.miss_zero q867
                 have q869 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.s ^ 4 :)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
                 have q870 := Oom.fuse_right _ _ _ _ _ _ q402 q4 (Int.ofNat 4) (Int.negSucc 0) rfl
                 have q871 := Oom.fuse_left _ _ _ _ _ _ q870 (Oom.L c.s) (Int.ofNat 4) (Int.ofNat 1) rfl
                 have q872 := Oom.fuse_cancel _ _ _ _ _ _ q871 q124 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q873 := Oom.fuse_both _ _ _ _ _ _ q872 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q874 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.s_eq c))
                 have q875 := Oom.fuse_right _ _ _ _ _ _ q3 q4 (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q876 := Oom.fuse_left _ _ _ _ _ _ q875 (Oom.L (2 ^ c.S) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q877 := Oom.fuse_cancel _ _ _ _ _ _ q876 (Oom.L c.s) (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q878 := Oom.fuse_both _ _ _ _ _ _ q877 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q879 := Oom.fuse_cancel _ _ _ _ _ _ q17 q4 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q880 := Oom.fuse_cancel _ _ _ _ _ _ q879 (Oom.L (2 ^ c.S) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q881 := Oom.fuse_both _ _ _ _ _ _ q880 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q882 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.S :))
                 have q883 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.S)) (Oom.dot (Int.ofNat 1) q4 Oom.dotZ)) :) q882
                 have q884 := Oom.fuse_pos _ _ _ _ _ _ q881 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q883
                 have q885 := Oom.fuse_neg _ _ _ _ _ _ q878 rfl rfl rfl false false q884
                 have q886 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.s) (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.S)) Oom.dotZ))) :) _ q874 q885
                 have q887 := Oom.fuse_cancel _ _ _ _ _ _ q879 (Oom.L c.s) (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q888 := Oom.fuse_both _ _ _ _ _ _ q887 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q889 := Oom.fuse_pos _ _ _ _ _ _ q888 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q886)
                 have q890 := Oom.fuse_neg _ _ _ _ _ _ q873 rfl rfl rfl false false q889
                 have q891 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                 have q892 := Oom.fuse_cancel _ _ _ _ _ _ q891 q4 (Int.negSucc 3) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q893 := @Eq.refl ℤ (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                 have q894 := Oom.fuse_both _ _ _ _ _ _ q892 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q893
                 have q895 := Oom.fuse_pos _ _ _ _ _ _ q894 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q291
                 have q896 := Oom.fuse_cancel _ _ _ _ _ _ q658 q124 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q897 := Oom.fuse_both _ _ _ _ _ _ q896 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                 have q898 := Oom.fuse_neg _ _ _ _ _ _ q897 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q895
                 have q899 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q124 (Oom.dot (Int.ofNat 4) (Oom.L c.s) Oom.dotZ)))) (Oom.Miss false q756) _ q869 q890 q898
                 have q900 := Oom.fuse_pos _ _ _ _ _ _ q767 rfl rfl rfl true _ q868 (Oom.FM.Forward.toHolds _ _ q899)
                 have q901 := Oom.fuse_neg _ _ _ _ _ _ q762 rfl rfl rfl false false q900
                 have q902 := Oom.fuse_right _ _ _ _ _ _ q17 q4 (Int.negSucc 3) (Int.negSucc 3) rfl
                 have q903 := Oom.fuse_cancel _ _ _ _ _ _ q902 q124 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q904 := Oom.fuse_both _ _ _ _ _ _ q903 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                 have q905 := Oom.fuse_pos _ _ _ _ _ _ q894 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q291
                 have q906 := Oom.fuse_pos _ _ _ _ _ _ q904 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q905 (Oom.FM.Forward.toHolds _ _ q426)
                 let q907 := Oom.dot (Int.negSucc 9999) q6 (Oom.dot (Int.ofNat 4) q4 Oom.dotZ)
                 have q908 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q118 (Oom.dot (Int.negSucc 0) q12 q907)))) _ q906
                 have q909 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q758 q901 q908)
                 have q910 := Oom.fuse_cancel _ _ _ _ _ _ q666 q12 (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q911 := Oom.fuse_cancel _ _ _ _ _ _ q910 q118 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q912 := Oom.fuse_both _ _ _ _ _ _ q911 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q913 := Oom.fuse_pos _ _ _ _ _ _ q912 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q909
                 have q914 := Oom.fuse_neg _ _ _ _ _ _ q753 rfl rfl rfl false false q913
                 have q915 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q749 q914)
                 have q916 := Oom.fuse_pos _ _ _ _ _ _ q728 rfl rfl rfl true _ q746 q915
                 have q917 := Oom.fuse_neg _ _ _ _ _ _ q723 rfl rfl rfl false false q916
                 have q918 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                   (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                 have q919 := Oom.fuse_cancel _ _ _ _ _ _ q918 q4 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q920 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                 have q921 := Oom.fuse_both _ _ _ _ _ _ q919 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q920
                 have q922 := Oom.fuse_pos _ _ _ _ _ _ q921 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q291
                 have q923 := Oom.fuse_right _ _ _ _ _ _ q336 q4 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                 have q924 := Oom.fuse_cancel _ _ _ _ _ _ q923 q6 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q925 := Oom.fuse_both _ _ _ _ _ _ q924 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q926 := Oom.fuse_pos _ _ _ _ _ _ q925 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q922 q310
                 have q927 := Oom.fuse_right _ _ _ _ _ _ q331 q6 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
                 have q928 := Oom.fuse_cancel _ _ _ _ _ _ q927 q8 (Int.negSucc 999999999999999999) (Int.ofNat 1) rfl
                 have q929 := Oom.fuse_both _ _ _ _ _ _ q928 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q930 := Oom.fuse_pos _ _ _ _ _ _ q929 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q926 q364
                 have q931 := Oom.fuse_right _ _ _ _ _ _ q17 q8 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                 have q932 := Oom.fuse_cancel _ _ _ _ _ _ q931 q10 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q933 := Oom.fuse_both _ _ _ _ _ _ q932 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q934 := Oom.fuse_pos _ _ _ _ _ _ q933 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q930 q379
                 have q935 := Oom.fuse_right _ _ _ _ _ _ q17 q10 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q936 := Oom.fuse_cancel _ _ _ _ _ _ q935 q85 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q937 := Oom.fuse_both _ _ _ _ _ _ q936 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                 have q938 := Oom.fuse_pos _ _ _ _ _ _ q937 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q934 q743
                 let q939 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q77 (Oom.dot (Int.negSucc 0) q12 (Oom.dot (Int.negSucc 0) q10 q907)))
                 have q940 := Oom.FM.Forward.constImp (Oom.Miss false q939) _ q938
                 have q941 := Oom.fuse_right _ _ _ _ _ _ q17 q4 (Int.ofNat 4) (Int.ofNat 4) rfl
                 have q942 := Oom.fuse_right _ _ _ _ _ _ q941 q6 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                 have q943 := Oom.fuse_right _ _ _ _ _ _ q942 q12 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q944 := Oom.fuse_cancel _ _ _ _ _ _ q943 q84 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q945 := Oom.fuse_both _ _ _ _ _ _ q944 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                 have q946 := Oom.fuse_pos _ _ _ _ _ _ q441 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q291
                 have q947 := Oom.fuse_pos _ _ _ _ _ _ q445 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q946 q310
                 have q948 := Oom.fuse_pos _ _ _ _ _ _ q437 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q947 q364
                 have q949 := Oom.fuse_pos _ _ _ _ _ _ q433 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q948 q379
                 have q950 := Oom.fuse_pos _ _ _ _ _ _ q451 rfl rfl rfl false _ q949 q394
                 have q951 := Oom.fuse_pos _ _ _ _ _ _ q945 rfl rfl rfl false _ q950 q915
                 have q952 := Oom.FM.Forward.constImp (Oom.Miss false q939) _ q951
                 have q953 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q718 q917 q940 q952)
                 have q954 := Oom.fuse_cancel _ _ _ _ _ _ q703 q77 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q955 := Oom.fuse_both _ _ _ _ _ _ q954 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q956 := Oom.fuse_pos _ _ _ _ _ _ q955 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q953
                 have q957 := Oom.fuse_neg _ _ _ _ _ _ q713 rfl rfl rfl false false q956
                 have q958 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q708 q957)
                 have q959 := Oom.fuse_pos _ _ _ _ _ _ q705 rfl rfl rfl true _ Oom.miss_zero q958
                 have q960 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.J ^ 9 :)) _ (@Eq.refl ℕ 9) (@Eq.refl Bool true)
                 have q961 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 9)
                 have q962 := Oom.fuse_right _ _ _ _ _ _ q961 q8 (Int.ofNat 9) (Int.negSucc 0) rfl
                 have q963 := Oom.fuse_left _ _ _ _ _ _ q962 (Oom.L c.J) (Int.ofNat 9) (Int.ofNat 1) rfl
                 have q964 := Oom.fuse_cancel _ _ _ _ _ _ q963 q677 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q965 := Oom.fuse_both _ _ _ _ _ _ q964 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q966 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.J_eq c))
                 have q967 := Oom.fuse_right _ _ _ _ _ _ q3 q8 (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q968 := Oom.fuse_left _ _ _ _ _ _ q967 (Oom.L (2 ^ c.dJ) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q969 := Oom.fuse_cancel _ _ _ _ _ _ q968 (Oom.L c.J) (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q970 := Oom.fuse_both _ _ _ _ _ _ q969 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q971 := Oom.fuse_cancel _ _ _ _ _ _ q17 q8 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q972 := Oom.fuse_cancel _ _ _ _ _ _ q971 (Oom.L (2 ^ c.dJ) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q973 := Oom.fuse_both _ _ _ _ _ _ q972 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q974 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dJ :))
                 have q975 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dJ)) (Oom.dot (Int.ofNat 1) q8 Oom.dotZ)) :) q974
                 have q976 := Oom.fuse_pos _ _ _ _ _ _ q973 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q975
                 have q977 := Oom.fuse_neg _ _ _ _ _ _ q970 rfl rfl rfl false false q976
                 have q978 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.J) (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dJ)) Oom.dotZ))) :) _ q966 q977
                 have q979 := Oom.fuse_cancel _ _ _ _ _ _ q971 (Oom.L c.J) (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q980 := Oom.fuse_both _ _ _ _ _ _ q979 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q981 := Oom.fuse_pos _ _ _ _ _ _ q980 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q978)
                 have q982 := Oom.fuse_neg _ _ _ _ _ _ q965 rfl rfl rfl false false q981
                 have q983 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9) (Int.ofNat 1)
                 have q984 := Oom.fuse_right _ _ _ _ _ _ q983 q6 (Int.negSucc 999999999999999999) (Int.negSucc 8999999999999999999) rfl
                 have q985 := Oom.fuse_cancel _ _ _ _ _ _ q984 q8 (Int.negSucc 8) (Int.ofNat 1) rfl
                 have q986 := Oom.fuse_both _ _ _ _ _ _ q985 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q987 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9000000000000000000) (Int.ofNat 1)
                 have q988 := Oom.fuse_right _ _ _ _ _ _ q987 q4 (Int.negSucc 999999999999999999) (Int.negSucc 8999999999999999999999999999999999999) rfl
                 have q989 := Oom.fuse_cancel _ _ _ _ _ _ q988 q6 (Int.negSucc 8999999999999999999) (Int.ofNat 1) rfl
                 have q990 := Oom.fuse_both _ _ _ _ _ _ q989 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q991 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9000000000000000000000000000000000000)
                   (Int.ofNat 9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                 have q992 := Oom.fuse_cancel _ _ _ _ _ _ q991 q4 (Int.negSucc 8999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q993 := @Eq.refl ℤ (Int.negSucc 9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                 have q994 := Oom.fuse_both _ _ _ _ _ _ q992 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q993
                 have q995 := Oom.fuse_pos _ _ _ _ _ _ q994 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q291
                 have q996 := Oom.fuse_pos _ _ _ _ _ _ q990 rfl rfl rfl true _ q995 q310
                 have q997 := Oom.fuse_pos _ _ _ _ _ _ q986 rfl rfl rfl true _ q996 q364
                 have q998 := Oom.fuse_right _ _ _ _ _ _ q3 q8 (Int.ofNat 9) (Int.negSucc 8) rfl
                 have q999 := Oom.fuse_cancel _ _ _ _ _ _ q998 q677 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q1000 := Oom.fuse_both _ _ _ _ _ _ q999 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                 have q1001 := Oom.fuse_neg _ _ _ _ _ _ q1000 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q997
                 have q1002 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q677 (Oom.dot (Int.ofNat 9) (Oom.L c.J) Oom.dotZ)))) (Oom.Miss false q679) _ q960 q982 q1001
                 have q1003 := Oom.fuse_pos _ _ _ _ _ _ q701 rfl rfl rfl true _ q959 (Oom.FM.Forward.toHolds _ _ q1002)
                 have q1004 := Oom.fuse_neg _ _ _ _ _ _ q693 rfl rfl rfl false false q1003
                 have q1005 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.J ^ 9 :)) _ (@Eq.refl ℕ 9) (@Eq.refl Bool true)
                 have q1006 := Oom.fuse_right _ _ _ _ _ _ q961 q8 (Int.negSucc 8) (Int.ofNat 1) rfl
                 have q1007 := Oom.fuse_left _ _ _ _ _ _ q1006 (Oom.L c.J) (Int.negSucc 8) (Int.negSucc 0) rfl
                 have q1008 := Oom.fuse_cancel _ _ _ _ _ _ q1007 q677 (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q1009 := Oom.fuse_both _ _ _ _ _ _ q1008 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q1012 := fun (q1010 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.J) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dJ)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                   (Oom.eq_bwd _ _ (Scale.J_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q1010)
                 have q1013 := Oom.fuse_right _ _ _ _ _ _ q3 q8 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q1014 := Oom.fuse_left _ _ _ _ _ _ q1013 (Oom.L (2 ^ c.dJ) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q1015 := Oom.fuse_cancel _ _ _ _ _ _ q1014 (Oom.L c.J) (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q1016 := Oom.fuse_both _ _ _ _ _ _ q1015 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q1017 := Oom.fuse_cancel _ _ _ _ _ _ q17 q8 (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q1018 := Oom.fuse_cancel _ _ _ _ _ _ q1017 (Oom.L (2 ^ c.dJ) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q1019 := Oom.fuse_both _ _ _ _ _ _ q1018 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q1020 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dJ :))
                 have q1021 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dJ)) (Oom.dot (Int.negSucc 0) q8 Oom.dotZ)) :) q1020
                 have q1022 := Oom.fuse_pos _ _ _ _ _ _ q1019 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1021
                 have q1023 := Oom.fuse_neg _ _ _ _ _ _ q1016 rfl rfl rfl false false q1022
                 have q1024 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1012 q1023)
                 have q1025 := Oom.fuse_cancel _ _ _ _ _ _ q1017 (Oom.L c.J) (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q1026 := Oom.fuse_both _ _ _ _ _ _ q1025 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q1027 := Oom.fuse_pos _ _ _ _ _ _ q1026 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1024
                 have q1028 := Oom.fuse_neg _ _ _ _ _ _ q1009 rfl rfl rfl false false q1027
                 have q1029 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q677 (Oom.dot (Int.negSucc 8) (Oom.L c.J) Oom.dotZ)))) _ q1005 q1028
                 have q1030 := Oom.fuse_right _ _ _ _ _ _ q17 q8 (Int.negSucc 8) (Int.negSucc 8) rfl
                 have q1031 := Oom.fuse_cancel _ _ _ _ _ _ q1030 q677 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q1032 := Oom.fuse_both _ _ _ _ _ _ q1031 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                 have q1033 := Oom.fuse_pos _ _ _ _ _ _ q994 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q291
                 have q1034 := Oom.fuse_pos _ _ _ _ _ _ q990 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1033 q310
                 have q1035 := Oom.fuse_pos _ _ _ _ _ _ q986 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1034 q364
                 have q1036 := Oom.fuse_pos _ _ _ _ _ _ q1032 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1035 (Oom.FM.Forward.toHolds _ _ q1029)
                 have q1037 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q673 (Oom.dot (Int.negSucc 0) q12 (Oom.dot (Int.negSucc 0) q10 (Oom.dot (Int.ofNat 9) q8 q907)))))) _ q1036
                 have q1038 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q689 q1004 q1037)
                 have q1039 := Oom.fuse_cancel _ _ _ _ _ _ q669 q673 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q1040 := Oom.fuse_both _ _ _ _ _ _ q1039 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q1041 := Oom.fuse_pos _ _ _ _ _ _ q1040 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1038
                 have q1042 := Oom.fuse_left _ _ _ _ _ _ q662 q673 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q1043 := Oom.fuse_cancel _ _ _ _ _ _ q1042 (Oom.L q2) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q1044 := Oom.fuse_both _ _ _ _ _ _ q1043 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q1045 := Oom.fuse_neg _ _ _ _ _ _ q1044 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1041
                 have q1046 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q675 q1045)
                 have q1047 := Oom.fuse_pos _ _ _ _ _ _ q671 rfl rfl rfl true _ Oom.miss_zero q1046
                 have q1048 := Oom.fuse_neg _ _ _ _ _ _ q665 rfl rfl rfl true true q1047
                 have q1052 := fun (q1 : Nat.lt q2 (Nat.card I)) => have q657 := (fun (q655 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card I)) (Oom.dot (Int.negSucc 0) (Oom.L q2) Oom.dotZ)))) =>
                   And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q655) :); have q1049 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q657 q1048) :);
                   have q1050 := (Oom.fuse_pos _ _ _ _ _ _ q639 rfl rfl rfl false _ q654 q1049 :); (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card I)) (Oom.dot (Int.ofNat 1)
                                                                                                      (Oom.L (budget c)) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ count) q632 q1050 :)
                 exact Nat.le_of_not_gt q1052)
    bits := budget c
    short := by (set_option backward.isDefEq.respectTransparency false in
                 let q2 := Scale.taskCost c
                 have q3 := Oom.eq_le (budget c) _ (@Eq.refl ℕ (toll c (shield 2000000000)))
                 have q4 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                 let q5 := Oom.V c.S
                 have q6 := Oom.fuse_right _ _ _ _ _ _ q4 q5 (Int.negSucc 3) (Int.ofNat 4) rfl
                 let q7 := Oom.V c.dp
                 have q8 := Oom.fuse_right _ _ _ _ _ _ q6 q7 (Int.ofNat 2000010000) (Int.negSucc 2000009999) rfl
                 let q9 := Oom.V c.dJ
                 have q10 := Oom.fuse_right _ _ _ _ _ _ q8 q9 (Int.negSucc 9) (Int.ofNat 10) rfl
                 let q11 := Oom.V c.dT
                 have q12 := Oom.fuse_right _ _ _ _ _ _ q10 q11 (Int.ofNat 1) (Int.negSucc 0) rfl
                 let q13 := Oom.V c.h
                 have q14 := Oom.fuse_right _ _ _ _ _ _ q12 q13 (Int.ofNat 1) (Int.negSucc 0) rfl
                 let q15 := Oom.L (toll c (shield 2000000000))
                 have q16 := Oom.fuse_left _ _ _ _ _ _ q14 q15 (Int.ofNat 1) (Int.ofNat 1) rfl
                 let q17 := Oom.L (budget c)
                 have q18 := Oom.fuse_cancel _ _ _ _ _ _ q16 q17 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q19 := Oom.fuse_both _ _ _ _ _ _ q18 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q20 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                 have q21 := Oom.fuse_cancel _ _ _ _ _ _ q20 q5 (Int.ofNat 4) (Int.negSucc 3) rfl
                 have q22 := Oom.fuse_cancel _ _ _ _ _ _ q21 q7 (Int.negSucc 2000009999) (Int.ofNat 2000010000) rfl
                 have q23 := Oom.fuse_cancel _ _ _ _ _ _ q22 q9 (Int.ofNat 10) (Int.negSucc 9) rfl
                 have q24 := Oom.fuse_cancel _ _ _ _ _ _ q23 q11 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q25 := Oom.fuse_cancel _ _ _ _ _ _ q24 q13 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q26 := Oom.fuse_cancel _ _ _ _ _ _ q25 q15 (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q27 := Oom.fuse_both _ _ _ _ _ _ q26 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 let q29 := 2 ^ (shield 2000000000 * c.dp)
                 let q30 := Oom.L (c.E / c.H * q29)
                 let q31 := Oom.L q29
                 let q32 := Oom.L (c.E / c.H)
                 have q35 := fun (q28 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q30 (Oom.dot (Int.ofNat 1) q31 (Oom.dot (Int.ofNat 1) q32 Oom.dotZ))))) (q33 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
                   (Oom.dot (Int.negSucc 0) q30 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ q29 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q30 _ _ _ (@Oom.Order.step _ _ q32 q31 _ _ rfl) rfl) q28) q33
                 have q36 := Oom.fuse_left _ _ _ _ _ _ q14 q32 (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q37 := Oom.fuse_left _ _ _ _ _ _ q36 q31 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                 have q38 := Oom.fuse_cancel _ _ _ _ _ _ q37 q30 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q39 := Oom.fuse_both _ _ _ _ _ _ q38 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q40 := Oom.fuse_left _ _ _ _ _ _ q20 q5 (Int.ofNat 4) (Int.ofNat 4) rfl
                 have q41 := Oom.fuse_both _ _ _ _ _ _ q40 q7 (Int.negSucc 2000009999) (Int.ofNat 2000000000) (Int.negSucc 9999) rfl
                 have q42 := Oom.fuse_left _ _ _ _ _ _ q41 q9 (Int.ofNat 10) (Int.ofNat 10) rfl
                 have q43 := Oom.fuse_left _ _ _ _ _ _ q42 q11 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q44 := Oom.fuse_left _ _ _ _ _ _ q43 q13 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q45 := Oom.fuse_left _ _ _ _ _ _ q44 q32 (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q46 := Oom.fuse_cancel _ _ _ _ _ _ q45 q31 (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q47 := Oom.fuse_both _ _ _ _ _ _ q46 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q48 := Oom.fuse_cancel _ _ _ _ _ _ q21 q7 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                 have q49 := Oom.fuse_cancel _ _ _ _ _ _ q48 q9 (Int.ofNat 10) (Int.negSucc 9) rfl
                 have q50 := Oom.fuse_cancel _ _ _ _ _ _ q49 q11 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q51 := Oom.fuse_cancel _ _ _ _ _ _ q50 q13 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q52 := Oom.fuse_cancel _ _ _ _ _ _ q51 q32 (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q53 := Oom.fuse_both _ _ _ _ _ _ q52 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 let q55 := Oom.L c.E
                 have q58 := fun (q54 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q32 (Oom.dot (Int.negSucc 0) (Oom.L c.H) (Oom.dot (Int.ofNat 1) q55 Oom.dotZ))))) (q56 : Oom.Miss false (Oom.dot
                   (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q32 Oom.dotZ))) => And.left (Oom.Laws.L_div_up _ _ _ (@Eq.refl ℕ (c.E / c.H))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q32 _ _ _
                   (@Oom.Order.step _ _ q55 _ _ _ rfl) rfl) q54) q56
                 have q59 := Oom.fuse_right _ _ _ _ _ _ q6 q7 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                 have q60 := Oom.fuse_right _ _ _ _ _ _ q59 q9 (Int.negSucc 9) (Int.ofNat 10) rfl
                 have q61 := Oom.fuse_right _ _ _ _ _ _ q60 q11 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q62 := Oom.fuse_right _ _ _ _ _ _ q61 q13 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q63 := Oom.fuse_left _ _ _ _ _ _ q62 q55 (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q64 := Oom.fuse_left _ _ _ _ _ _ q63 (Oom.L c.H) (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q65 := Oom.fuse_cancel _ _ _ _ _ _ q64 q32 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q66 := Oom.fuse_both _ _ _ _ _ _ q65 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q67 := Oom.fuse_left _ _ _ _ _ _ q40 q7 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                 have q68 := Oom.fuse_cancel _ _ _ _ _ _ q67 q9 (Int.ofNat 10) (Int.negSucc 9) rfl
                 have q69 := Oom.fuse_left _ _ _ _ _ _ q68 q11 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q70 := Oom.fuse_left _ _ _ _ _ _ q69 q13 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q71 := Oom.fuse_left _ _ _ _ _ _ q70 q55 (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q72 := Oom.fuse_cancel _ _ _ _ _ _ q71 (Oom.L c.H) (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q73 := Oom.fuse_both _ _ _ _ _ _ q72 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q74 := Oom.fuse_cancel _ _ _ _ _ _ q48 q11 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q75 := Oom.fuse_cancel _ _ _ _ _ _ q74 q13 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q76 := Oom.fuse_cancel _ _ _ _ _ _ q75 q55 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q77 := Oom.fuse_both _ _ _ _ _ _ q76 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q78 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.E_eq c))
                 let q79 := Oom.L (c.T * c.P)
                 have q80 := Oom.fuse_right _ _ _ _ _ _ q59 q11 (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q81 := Oom.fuse_right _ _ _ _ _ _ q80 q13 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q82 := Oom.fuse_left _ _ _ _ _ _ q81 q79 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                 have q83 := Oom.fuse_cancel _ _ _ _ _ _ q82 q55 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q84 := Oom.fuse_both _ _ _ _ _ _ q83 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 let q86 := Oom.L c.P
                 let q87 := Oom.L c.T
                 let q89 := Oom.dot (Int.negSucc 0) q79 Oom.dotZ
                 have q90 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (c.T * c.P))
                 have q92 := fun (q85 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q79 (Oom.dot (Int.ofNat 1) q86 (Oom.dot (Int.ofNat 1) q87 Oom.dotZ))))) (q88 : Oom.Miss false (Oom.dot
                   (Int.negSucc 0) Oom.dotU q89)) => And.left q90 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q79 _ _ _ (@Oom.Order.step _ _ q87 q86 _ _ rfl) rfl) q85) q88
                 have q93 := Oom.fuse_left _ _ _ _ _ _ q80 q87 (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q94 := Oom.fuse_right _ _ _ _ _ _ q93 q13 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q95 := Oom.fuse_left _ _ _ _ _ _ q94 q86 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                 have q96 := Oom.fuse_cancel _ _ _ _ _ _ q95 q79 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q97 := Oom.fuse_both _ _ _ _ _ _ q96 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q98 := Oom.fuse_left _ _ _ _ _ _ q48 q11 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q99 := Oom.fuse_left _ _ _ _ _ _ q98 q87 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                 have q100 := Oom.fuse_cancel _ _ _ _ _ _ q99 q13 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q101 := Oom.fuse_cancel _ _ _ _ _ _ q100 q86 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q102 := Oom.fuse_both _ _ _ _ _ _ q101 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q103 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.T_eq c))
                 have q104 := Oom.fuse_right _ _ _ _ _ _ q4 q11 (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q105 := Oom.fuse_left _ _ _ _ _ _ q104 (Oom.L (2 ^ c.dT) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q106 := Oom.fuse_cancel _ _ _ _ _ _ q105 q87 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q107 := Oom.fuse_both _ _ _ _ _ _ q106 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q108 := Oom.fuse_cancel _ _ _ _ _ _ q20 q11 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q109 := Oom.fuse_cancel _ _ _ _ _ _ q108 (Oom.L (2 ^ c.dT) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q110 := Oom.fuse_both _ _ _ _ _ _ q109 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q111 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dT :))
                 have q112 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dT)) (Oom.dot (Int.ofNat 1) q11 Oom.dotZ)) :) q111
                 have q113 := Oom.fuse_pos _ _ _ _ _ _ q110 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q112
                 have q114 := Oom.fuse_neg _ _ _ _ _ _ q107 rfl rfl rfl false false q113
                 have q115 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q87 (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dT)) Oom.dotZ))) :) _ q103 q114
                 have q116 := Oom.fuse_cancel _ _ _ _ _ _ q108 q87 (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q117 := Oom.fuse_both _ _ _ _ _ _ q116 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q118 := Oom.fuse_pos _ _ _ _ _ _ q117 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q115)
                 let q119 := 2 ^ c.h
                 let q120 := Oom.L (q119 * c.h / c.s ^ 4)
                 have q121 := Oom.fuse_right _ _ _ _ _ _ q59 q13 (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q122 := Oom.fuse_left _ _ _ _ _ _ q121 q120 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                 have q123 := Oom.fuse_cancel _ _ _ _ _ _ q122 q86 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q124 := Oom.fuse_both _ _ _ _ _ _ q123 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 let q126 := Oom.L (c.s ^ 4)
                 let q127 := Oom.L (q119 * c.h)
                 let q129 := Oom.dot (Int.negSucc 0) q120 Oom.dotZ
                 have q131 := fun (q125 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q120 (Oom.dot (Int.negSucc 0) q126 (Oom.dot (Int.ofNat 1) q127 Oom.dotZ))))) (q128 : Oom.Miss false (Oom.dot
                   (Int.negSucc 0) Oom.dotU q129)) => And.left (@Oom.Laws.L_div_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q120 _ _ _ (@Oom.Order.step _ _ q127 q126 _ _ rfl) rfl) q125) q128
                 have q132 := Oom.fuse_left _ _ _ _ _ _ q121 q127 (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q133 := Oom.fuse_left _ _ _ _ _ _ q132 q126 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q134 := Oom.fuse_cancel _ _ _ _ _ _ q133 q120 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q135 := Oom.fuse_both _ _ _ _ _ _ q134 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q136 := Oom.fuse_left _ _ _ _ _ _ q21 q7 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                 have q137 := Oom.fuse_left _ _ _ _ _ _ q136 q13 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q138 := Oom.fuse_left _ _ _ _ _ _ q137 q127 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                 have q139 := Oom.fuse_cancel _ _ _ _ _ _ q138 q126 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q140 := Oom.fuse_both _ _ _ _ _ _ q139 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q141 := Oom.fuse_cancel _ _ _ _ _ _ q20 q7 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                 have q142 := Oom.fuse_cancel _ _ _ _ _ _ q141 q13 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q143 := Oom.fuse_cancel _ _ _ _ _ _ q142 q127 (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q144 := Oom.fuse_both _ _ _ _ _ _ q143 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 let q146 := Oom.L c.h
                 let q148 := Oom.dot (Int.negSucc 0) q127 Oom.dotZ
                 have q149 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (q119 * c.h))
                 have q151 := fun (q145 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q127 (Oom.dot (Int.ofNat 1) q146 (Oom.dot (Int.ofNat 1) (Oom.L q119) Oom.dotZ))))) (q147 : Oom.Miss false (Oom.dot
                   (Int.negSucc 0) Oom.dotU q148)) => And.left q149 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q127 _ _ _ (@Oom.Order.step _ _ _ q146 _ _ rfl) rfl) q145) q147
                 have q152 := Oom.fuse_right _ _ _ _ _ _ q4 q7 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                 have q153 := Oom.fuse_right _ _ _ _ _ _ q152 q13 (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q154 := Oom.fuse_left _ _ _ _ _ _ q153 (Oom.L q119) (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q155 := Oom.fuse_left _ _ _ _ _ _ q154 q146 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                 have q156 := Oom.fuse_cancel _ _ _ _ _ _ q155 q127 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q157 := Oom.fuse_both _ _ _ _ _ _ q156 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q158 := Oom.fuse_left _ _ _ _ _ _ q141 q13 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q159 := Oom.fuse_left _ _ _ _ _ _ q158 (Oom.L q119) (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q160 := Oom.fuse_cancel _ _ _ _ _ _ q159 q146 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q161 := Oom.fuse_both _ _ _ _ _ _ q160 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q162 := Oom.fuse_cancel _ _ _ _ _ _ q20 q13 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q163 := Oom.fuse_cancel _ _ _ _ _ _ q162 (Oom.L q119) (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q164 := Oom.fuse_both _ _ _ _ _ _ q163 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q165 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q119) (Oom.dot (Int.ofNat 1) q13 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ q119))
                 have q166 := Oom.fuse_pos _ _ _ _ _ _ q164 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q165
                 have q167 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.h_eq c))
                 have q168 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.p ^ shield 10000 :)) _ (shield_eq 10000) (@Eq.refl Bool true)
                 have q169 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 10000)
                 have q170 := Oom.fuse_right _ _ _ _ _ _ q169 q7 (Int.ofNat 10000) (Int.negSucc 0) rfl
                 have q171 := Oom.fuse_left _ _ _ _ _ _ q170 (Oom.L c.p) (Int.ofNat 10000) (Int.ofNat 1) rfl
                 let q172 := Oom.L (c.p ^ shield 10000)
                 have q173 := Oom.fuse_cancel _ _ _ _ _ _ q171 q172 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q174 := Oom.fuse_both _ _ _ _ _ _ q173 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q175 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.p_eq c))
                 have q176 := Oom.fuse_right _ _ _ _ _ _ q4 q7 (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q177 := Oom.fuse_left _ _ _ _ _ _ q176 (Oom.L (2 ^ c.dp) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q178 := Oom.fuse_cancel _ _ _ _ _ _ q177 (Oom.L c.p) (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q179 := Oom.fuse_both _ _ _ _ _ _ q178 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q180 := Oom.fuse_cancel _ _ _ _ _ _ q20 q7 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q181 := Oom.fuse_cancel _ _ _ _ _ _ q180 (Oom.L (2 ^ c.dp) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q182 := Oom.fuse_both _ _ _ _ _ _ q181 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q183 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dp :))
                 have q184 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dp)) (Oom.dot (Int.ofNat 1) q7 Oom.dotZ)) :) q183
                 have q185 := Oom.fuse_pos _ _ _ _ _ _ q182 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q184
                 have q186 := Oom.fuse_neg _ _ _ _ _ _ q179 rfl rfl rfl false false q185
                 have q187 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.p) (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dp)) Oom.dotZ))) :) _ q175 q186
                 have q188 := Oom.fuse_cancel _ _ _ _ _ _ q180 (Oom.L c.p) (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q189 := Oom.fuse_both _ _ _ _ _ _ q188 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q190 := Oom.fuse_pos _ _ _ _ _ _ q189 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q187)
                 have q191 := Oom.fuse_neg _ _ _ _ _ _ q174 rfl rfl rfl false false q190
                 have q192 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000) (Int.ofNat 1)
                 have q193 := Oom.fuse_right _ _ _ _ _ _ q192 q5 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999) rfl
                 have q194 := Oom.fuse_cancel _ _ _ _ _ _ q193 q7 (Int.negSucc 9999) (Int.ofNat 1) rfl
                 have q195 := Oom.fuse_both _ _ _ _ _ _ q194 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 let q197 := Oom.V (shield 1000000000000000000 * c.dS)
                 have q199 := fun (q196 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q5 (Oom.dot (Int.negSucc 0) q197 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.S_lower c) (@Oom.Order.restore _ _ _ _
                   (@Oom.Order.step _ _ q197 q5 _ _ rfl) q196)
                 have q200 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                 have q201 := Oom.fuse_left _ _ _ _ _ _ q200 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                 have q202 := Oom.fuse_cancel _ _ _ _ _ _ q201 q197 (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q203 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                 have q204 := Oom.fuse_both _ _ _ _ _ _ q202 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                   (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q203
                 let q206 := Oom.V (shield 1000000000000000000 * c.R)
                 have q208 := fun (q205 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) q206 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dS_lower c) (@Oom.Order.restore _ _ _ _
                   (@Oom.Order.step _ _ q206 _ _ _ rfl) q205)
                 let q210 := Oom.V (shield 1000000000000000000 * c.R0)
                 have q212 := fun (q209 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) q210 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R_lower c) (@Oom.Order.restore _ _ _ _
                   (@Oom.Order.step _ _ q210 _ _ _ rfl) q209)
                 have q213 := Oom.fuse_cancel _ _ _ _ _ _ q20 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q214 := Oom.fuse_both _ _ _ _ _ _ q213 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                 let q216 := Oom.V (shield 1000000000000000000 * c.M)
                 have q218 := fun (q215 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) q216 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R0_lower c) (@Oom.Order.restore _ _ _ _
                   (@Oom.Order.step _ _ q216 _ _ _ rfl) q215)
                 have q219 := Oom.fuse_cancel _ _ _ _ _ _ q20 (Oom.V c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q220 := Oom.fuse_both _ _ _ _ _ _ q219 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                 have q223 := fun (q221 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.M) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.M_lower c)
                   (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q221)
                 have q224 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                 have q225 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q224)
                 have q226 := Oom.fuse_cancel _ _ _ _ _ _ q20 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q227 := Oom.fuse_both _ _ _ _ _ _ q226 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                 have q228 := Oom.fuse_pos _ _ _ _ _ _ q227 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q225
                 have q229 := Oom.fuse_left _ _ _ _ _ _ q4 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q230 := Oom.fuse_cancel _ _ _ _ _ _ q229 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q231 := Oom.fuse_both _ _ _ _ _ _ q230 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
                 have q232 := Oom.fuse_neg _ _ _ _ _ _ q231 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q228
                 have q233 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q223 q232)
                 have q234 := Oom.fuse_pos _ _ _ _ _ _ q220 rfl rfl rfl true _ Oom.miss_zero q233
                 have q235 := Oom.fuse_left _ _ _ _ _ _ q200 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                 have q236 := Oom.fuse_cancel _ _ _ _ _ _ q235 q216 (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q237 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000)
                 have q238 := Oom.fuse_both _ _ _ _ _ _ q236 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) q237
                 have q239 := Oom.fuse_neg _ _ _ _ _ _ q238 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q234
                 have q240 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q216 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.M) Oom.dotZ)))) _
                   (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q239
                 have q241 := Oom.fuse_cancel _ _ _ _ _ _ q20 q216 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q242 := Oom.fuse_both _ _ _ _ _ _ q241 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                 have q243 := Oom.fuse_pos _ _ _ _ _ _ q242 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q240)
                 have q244 := Oom.fuse_left _ _ _ _ _ _ q4 q216 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q245 := Oom.fuse_cancel _ _ _ _ _ _ q244 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q246 := Oom.fuse_both _ _ _ _ _ _ q245 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q237
                 have q247 := Oom.fuse_neg _ _ _ _ _ _ q246 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q243
                 have q248 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q218 q247)
                 have q249 := Oom.fuse_pos _ _ _ _ _ _ q214 rfl rfl rfl true _ Oom.miss_zero q248
                 have q250 := Oom.fuse_left _ _ _ _ _ _ q200 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                 have q251 := Oom.fuse_cancel _ _ _ _ _ _ q250 q210 (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q252 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                 have q253 := Oom.fuse_both _ _ _ _ _ _ q251 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q252
                 have q254 := Oom.fuse_neg _ _ _ _ _ _ q253 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q249
                 have q255 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q210 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R0) Oom.dotZ)))) _
                   (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q254
                 have q256 := Oom.fuse_cancel _ _ _ _ _ _ q20 q210 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q257 := Oom.fuse_both _ _ _ _ _ _ q256 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                 have q258 := Oom.fuse_pos _ _ _ _ _ _ q257 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q255)
                 have q259 := Oom.fuse_left _ _ _ _ _ _ q4 q210 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q260 := Oom.fuse_cancel _ _ _ _ _ _ q259 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q261 := Oom.fuse_both _ _ _ _ _ _ q260 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q252
                 have q262 := Oom.fuse_neg _ _ _ _ _ _ q261 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q258
                 have q263 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q212 q262)
                 have q264 := Oom.fuse_cancel _ _ _ _ _ _ q20 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q265 := Oom.fuse_both _ _ _ _ _ _ q264 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                 have q266 := Oom.fuse_pos _ _ _ _ _ _ q265 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q263
                 have q267 := Oom.fuse_left _ _ _ _ _ _ q200 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                 have q268 := Oom.fuse_cancel _ _ _ _ _ _ q267 q206 (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q269 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                 have q270 := Oom.fuse_both _ _ _ _ _ _ q268 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                   (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q269
                 have q271 := Oom.fuse_neg _ _ _ _ _ _ q270 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q266
                 have q272 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q206 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R) Oom.dotZ)))) _
                   (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q271
                 have q273 := Oom.fuse_cancel _ _ _ _ _ _ q20 q206 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q274 := Oom.fuse_both _ _ _ _ _ _ q273 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                   (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                 have q275 := Oom.fuse_pos _ _ _ _ _ _ q274 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q272)
                 have q276 := Oom.fuse_left _ _ _ _ _ _ q4 q206 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q277 := Oom.fuse_cancel _ _ _ _ _ _ q276 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q278 := Oom.fuse_both _ _ _ _ _ _ q277 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                   (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q269
                 have q279 := Oom.fuse_neg _ _ _ _ _ _ q278 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q275
                 have q280 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q208 q279)
                 have q281 := Oom.fuse_cancel _ _ _ _ _ _ q20 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q282 := Oom.fuse_both _ _ _ _ _ _ q281 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                   (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                 have q283 := Oom.fuse_pos _ _ _ _ _ _ q282 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q280
                 have q284 := Oom.fuse_neg _ _ _ _ _ _ q204 rfl rfl rfl false false q283
                 have q285 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q197 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dS) Oom.dotZ)))) _
                   (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q284
                 have q286 := Oom.fuse_cancel _ _ _ _ _ _ q20 q197 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q287 := Oom.fuse_both _ _ _ _ _ _ q286 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                   (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                 have q288 := Oom.fuse_pos _ _ _ _ _ _ q287 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q285)
                 have q289 := Oom.fuse_left _ _ _ _ _ _ q4 q197 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q290 := Oom.fuse_cancel _ _ _ _ _ _ q289 q5 (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q291 := Oom.fuse_both _ _ _ _ _ _ q290 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                   (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q203
                 have q292 := Oom.fuse_neg _ _ _ _ _ _ q291 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q288
                 have q293 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q199 q292)
                 have q294 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000) (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                 have q295 := Oom.fuse_cancel _ _ _ _ _ _ q294 q5 (Int.negSucc 9999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q296 := @Eq.refl ℤ (Int.negSucc 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                 have q297 := Oom.fuse_both _ _ _ _ _ _ q295 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q296
                 have q298 := Oom.fuse_pos _ _ _ _ _ _ q297 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q293
                 have q301 := fun (q299 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q7 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.S)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dp_lower c)
                   (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q7 _ _ rfl) q299)
                 have q302 := Oom.fuse_right _ _ _ _ _ _ q4 q5 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                 have q303 := Oom.fuse_left _ _ _ _ _ _ q302 (Oom.V (shield 1000000000000000000 * c.S)) (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q304 := Oom.fuse_cancel _ _ _ _ _ _ q303 q7 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q305 := Oom.fuse_both _ _ _ _ _ _ q304 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q306 := Oom.fuse_cancel _ _ _ _ _ _ q20 q5 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                 have q307 := Oom.fuse_cancel _ _ _ _ _ _ q306 (Oom.V (shield 1000000000000000000 * c.S)) (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q308 := Oom.fuse_both _ _ _ _ _ _ q307 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q309 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.S)) (Oom.dot (Int.negSucc 999999999999999999) q5 Oom.dotZ)))
                   (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                 have q310 := Oom.fuse_pos _ _ _ _ _ _ q308 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q309
                 have q311 := Oom.fuse_neg _ _ _ _ _ _ q305 rfl rfl rfl false false q310
                 have q312 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q301 q311)
                 have q313 := Oom.fuse_pos _ _ _ _ _ _ q195 rfl rfl rfl true _ q298 q312
                 have q314 := Oom.fuse_cancel _ _ _ _ _ _ q152 q172 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q315 := Oom.fuse_both _ _ _ _ _ _ q314 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                 have q316 := Oom.fuse_neg _ _ _ _ _ _ q315 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q313
                 let q317 := Oom.dot (Int.negSucc 0) q172 Oom.dotZ
                 have q318 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q172 (Oom.dot (Int.ofNat 10000) (Oom.L c.p) Oom.dotZ)))) (Oom.Miss false (Oom.dot
                   (Int.negSucc 0) Oom.dotU q317)) _ q168 q191 q316
                 have q319 := Oom.fuse_cancel _ _ _ _ _ _ q141 q172 (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q320 := Oom.fuse_both _ _ _ _ _ _ q319 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q321 := Oom.fuse_pos _ _ _ _ _ _ q320 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q318)
                 have q322 := Oom.fuse_left _ _ _ _ _ _ q152 q172 (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q323 := Oom.fuse_cancel _ _ _ _ _ _ q322 q146 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q324 := Oom.fuse_both _ _ _ _ _ _ q323 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q325 := Oom.fuse_neg _ _ _ _ _ _ q324 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q321
                 have q326 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q146 (Oom.dot (Int.ofNat 1) q172 Oom.dotZ)))) _ q167 q325
                 have q327 := Oom.fuse_pos _ _ _ _ _ _ q161 rfl rfl rfl true _ q166 (Oom.FM.Forward.toHolds _ _ q326)
                 have q328 := Oom.fuse_neg _ _ _ _ _ _ q157 rfl rfl rfl false false q327
                 have q329 := Oom.fuse_left _ _ _ _ _ _ q20 q7 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                 have q330 := Oom.fuse_right _ _ _ _ _ _ q329 q11 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                 have q331 := Oom.fuse_cancel _ _ _ _ _ _ q330 q13 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q332 := Oom.fuse_both _ _ _ _ _ _ q331 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q333 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000) (Int.ofNat 1)
                 have q334 := Oom.fuse_left _ _ _ _ _ _ q333 q7 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                 have q335 := Oom.fuse_right _ _ _ _ _ _ q334 q9 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
                 have q336 := Oom.fuse_cancel _ _ _ _ _ _ q335 q11 (Int.negSucc 999999999999999999) (Int.ofNat 1) rfl
                 have q337 := Oom.fuse_both _ _ _ _ _ _ q336 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                 have q338 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000) (Int.ofNat 1)
                 have q339 := Oom.fuse_both _ _ _ _ _ _ q338 q7 (Int.negSucc 9999) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999) rfl
                 have q340 := Oom.fuse_cancel _ _ _ _ _ _ q339 q9 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q341 := Oom.fuse_both _ _ _ _ _ _ q340 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q342 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000010000) (Int.ofNat 1)
                 have q343 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999)
                 have q344 := Oom.fuse_right _ _ _ _ _ _ q342 q5 (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999) q343
                 have q345 := Oom.fuse_cancel _ _ _ _ _ _ q344 q7 (Int.negSucc 1000000000000000000000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q346 := Oom.fuse_both _ _ _ _ _ _ q345 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q347 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000010000000000000000000000)
                   (Int.ofNat 1000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                 have q348 := Oom.fuse_cancel _ _ _ _ _ _ q347 q5 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q349 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                 have q350 := Oom.fuse_both _ _ _ _ _ _ q348 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q349
                 have q351 := Oom.fuse_pos _ _ _ _ _ _ q350 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q293
                 have q352 := Oom.fuse_pos _ _ _ _ _ _ q346 rfl rfl rfl true _ q351 q312
                 have q355 := fun (q353 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q9 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.dp)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dJ_lower c)
                   (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q9 _ _ rfl) q353)
                 have q356 := Oom.fuse_right _ _ _ _ _ _ q4 q7 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                 have q357 := Oom.fuse_left _ _ _ _ _ _ q356 (Oom.V (shield 1000000000000000000 * c.dp)) (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q358 := Oom.fuse_cancel _ _ _ _ _ _ q357 q9 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q359 := Oom.fuse_both _ _ _ _ _ _ q358 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q360 := Oom.fuse_cancel _ _ _ _ _ _ q20 q7 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                 have q361 := Oom.fuse_cancel _ _ _ _ _ _ q360 (Oom.V (shield 1000000000000000000 * c.dp)) (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q362 := Oom.fuse_both _ _ _ _ _ _ q361 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q363 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.dp)) (Oom.dot (Int.negSucc 999999999999999999) q7 Oom.dotZ)))
                   (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                 have q364 := Oom.fuse_pos _ _ _ _ _ _ q362 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q363
                 have q365 := Oom.fuse_neg _ _ _ _ _ _ q359 rfl rfl rfl false false q364
                 have q366 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q355 q365)
                 have q367 := Oom.fuse_pos _ _ _ _ _ _ q341 rfl rfl rfl true _ q352 q366
                 have q370 := fun (q368 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q11 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.dJ)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dT_lower c)
                   (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q11 _ _ rfl) q368)
                 have q371 := Oom.fuse_right _ _ _ _ _ _ q4 q9 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                 have q372 := Oom.fuse_left _ _ _ _ _ _ q371 (Oom.V (shield 1000000000000000000 * c.dJ)) (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q373 := Oom.fuse_cancel _ _ _ _ _ _ q372 q11 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q374 := Oom.fuse_both _ _ _ _ _ _ q373 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q375 := Oom.fuse_cancel _ _ _ _ _ _ q20 q9 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                 have q376 := Oom.fuse_cancel _ _ _ _ _ _ q375 (Oom.V (shield 1000000000000000000 * c.dJ)) (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q377 := Oom.fuse_both _ _ _ _ _ _ q376 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q378 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.dJ)) (Oom.dot (Int.negSucc 999999999999999999) q9 Oom.dotZ)))
                   (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                 have q379 := Oom.fuse_pos _ _ _ _ _ _ q377 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q378
                 have q380 := Oom.fuse_neg _ _ _ _ _ _ q374 rfl rfl rfl false false q379
                 have q381 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q370 q380)
                 have q382 := Oom.fuse_pos _ _ _ _ _ _ q337 rfl rfl rfl true _ q367 q381
                 have q385 := fun (q383 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q13 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.dT)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.h_lower c)
                   (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q13 _ _ rfl) q383)
                 have q386 := Oom.fuse_right _ _ _ _ _ _ q4 q11 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                 have q387 := Oom.fuse_left _ _ _ _ _ _ q386 (Oom.V (shield 1000000000000000000 * c.dT)) (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q388 := Oom.fuse_cancel _ _ _ _ _ _ q387 q13 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q389 := Oom.fuse_both _ _ _ _ _ _ q388 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q390 := Oom.fuse_cancel _ _ _ _ _ _ q20 q11 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                 have q391 := Oom.fuse_cancel _ _ _ _ _ _ q390 (Oom.V (shield 1000000000000000000 * c.dT)) (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q392 := Oom.fuse_both _ _ _ _ _ _ q391 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q393 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.dT)) (Oom.dot (Int.negSucc 999999999999999999) q11 Oom.dotZ)))
                   (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                 have q394 := Oom.fuse_pos _ _ _ _ _ _ q392 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q393
                 have q395 := Oom.fuse_neg _ _ _ _ _ _ q389 rfl rfl rfl false false q394
                 have q396 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q385 q395)
                 have q397 := Oom.fuse_pos _ _ _ _ _ _ q332 rfl rfl rfl true _ q382 q396
                 have q398 := Oom.fuse_cancel _ _ _ _ _ _ q153 q127 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q399 := Oom.fuse_both _ _ _ _ _ _ q398 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q400 := Oom.fuse_neg _ _ _ _ _ _ q399 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q397
                 have q401 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q151 q328 q400)
                 have q402 := Oom.fuse_pos _ _ _ _ _ _ q144 rfl rfl rfl true _ Oom.miss_zero q401
                 have q403 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.s ^ 4 :)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
                 have q404 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 4)
                 have q405 := Oom.fuse_right _ _ _ _ _ _ q404 q5 (Int.negSucc 3) (Int.ofNat 1) rfl
                 have q406 := Oom.fuse_left _ _ _ _ _ _ q405 (Oom.L c.s) (Int.negSucc 3) (Int.negSucc 0) rfl
                 have q407 := Oom.fuse_cancel _ _ _ _ _ _ q406 q126 (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q408 := Oom.fuse_both _ _ _ _ _ _ q407 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q411 := fun (q409 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.s) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.S)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _
                   (Scale.s_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q409)
                 have q412 := Oom.fuse_right _ _ _ _ _ _ q4 q5 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q413 := Oom.fuse_left _ _ _ _ _ _ q412 (Oom.L (2 ^ c.S) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q414 := Oom.fuse_cancel _ _ _ _ _ _ q413 (Oom.L c.s) (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q415 := Oom.fuse_both _ _ _ _ _ _ q414 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q416 := Oom.fuse_cancel _ _ _ _ _ _ q20 q5 (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q417 := Oom.fuse_cancel _ _ _ _ _ _ q416 (Oom.L (2 ^ c.S) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q418 := Oom.fuse_both _ _ _ _ _ _ q417 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q419 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.S :))
                 have q420 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.S)) (Oom.dot (Int.negSucc 0) q5 Oom.dotZ)) :) q419
                 have q421 := Oom.fuse_pos _ _ _ _ _ _ q418 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q420
                 have q422 := Oom.fuse_neg _ _ _ _ _ _ q415 rfl rfl rfl false false q421
                 have q423 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q411 q422)
                 have q424 := Oom.fuse_cancel _ _ _ _ _ _ q416 (Oom.L c.s) (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q425 := Oom.fuse_both _ _ _ _ _ _ q424 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q426 := Oom.fuse_pos _ _ _ _ _ _ q425 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q423
                 have q427 := Oom.fuse_neg _ _ _ _ _ _ q408 rfl rfl rfl false false q426
                 have q428 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q126 (Oom.dot (Int.negSucc 3) (Oom.L c.s) Oom.dotZ)))) _ q403 q427
                 have q429 := Oom.fuse_pos _ _ _ _ _ _ q140 rfl rfl rfl true _ q402 (Oom.FM.Forward.toHolds _ _ q428)
                 have q430 := Oom.fuse_neg _ _ _ _ _ _ q135 rfl rfl rfl false false q429
                 have q431 := Oom.fuse_left _ _ _ _ _ _ q333 q5 (Int.ofNat 4) (Int.ofNat 4) rfl
                 have q432 := Oom.fuse_left _ _ _ _ _ _ q431 q7 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                 have q433 := Oom.fuse_right _ _ _ _ _ _ q432 q9 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
                 have q434 := Oom.fuse_cancel _ _ _ _ _ _ q433 q11 (Int.negSucc 999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q435 := Oom.fuse_both _ _ _ _ _ _ q434 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                 have q436 := Oom.fuse_left _ _ _ _ _ _ q338 q5 (Int.ofNat 4) (Int.ofNat 4) rfl
                 have q437 := Oom.fuse_both _ _ _ _ _ _ q436 q7 (Int.negSucc 9999) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999) rfl
                 have q438 := Oom.fuse_cancel _ _ _ _ _ _ q437 q9 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q439 := Oom.fuse_both _ _ _ _ _ _ q438 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q440 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996)
                   (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                 have q441 := Oom.fuse_cancel _ _ _ _ _ _ q440 q5 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q442 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                 have q443 := Oom.fuse_both _ _ _ _ _ _ q441 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q442
                 have q444 := Oom.fuse_pos _ _ _ _ _ _ q443 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q293
                 have q445 := Oom.fuse_both _ _ _ _ _ _ q342 q5 (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995) rfl
                 have q446 := Oom.fuse_cancel _ _ _ _ _ _ q445 q7 (Int.negSucc 1000000000000000000000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q447 := Oom.fuse_both _ _ _ _ _ _ q446 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q448 := Oom.fuse_pos _ _ _ _ _ _ q447 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q444 q312
                 have q449 := Oom.fuse_pos _ _ _ _ _ _ q439 rfl rfl rfl true _ q448 q366
                 have q450 := Oom.fuse_pos _ _ _ _ _ _ q435 rfl rfl rfl true _ q449 q381
                 have q451 := Oom.fuse_right _ _ _ _ _ _ q67 q11 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                 have q452 := Oom.fuse_cancel _ _ _ _ _ _ q451 q13 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q453 := Oom.fuse_both _ _ _ _ _ _ q452 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q454 := Oom.fuse_pos _ _ _ _ _ _ q453 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q450 q396
                 have q455 := Oom.fuse_cancel _ _ _ _ _ _ q121 q120 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q456 := Oom.fuse_both _ _ _ _ _ _ q455 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q457 := Oom.fuse_neg _ _ _ _ _ _ q456 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q454
                 have q458 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q131 q430 q457)
                 have q459 := Oom.fuse_cancel _ _ _ _ _ _ q48 q13 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q460 := Oom.fuse_cancel _ _ _ _ _ _ q459 q120 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q461 := Oom.fuse_both _ _ _ _ _ _ q460 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q462 := Oom.fuse_pos _ _ _ _ _ _ q461 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q458
                 have q463 := Oom.fuse_neg _ _ _ _ _ _ q124 rfl rfl rfl false false q462
                 have q464 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q86 (Oom.dot (Int.ofNat 1) q120 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@Scale.P_eq c))) q463
                 have q465 := Oom.fuse_pos _ _ _ _ _ _ q102 rfl rfl rfl true _ q118 (Oom.FM.Forward.toHolds _ _ q464)
                 have q466 := Oom.fuse_neg _ _ _ _ _ _ q97 rfl rfl rfl false false q465
                 have q467 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001) (Int.ofNat 1)
                 have q468 := Oom.fuse_left _ _ _ _ _ _ q467 q5 (Int.ofNat 4) (Int.ofNat 4) rfl
                 have q469 := Oom.fuse_left _ _ _ _ _ _ q468 q7 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                 have q470 := Oom.fuse_right _ _ _ _ _ _ q469 q9 (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999999) rfl
                 have q471 := Oom.fuse_cancel _ _ _ _ _ _ q470 q11 (Int.negSucc 1000000000000000000) (Int.ofNat 1) rfl
                 have q472 := Oom.fuse_both _ _ _ _ _ _ q471 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                 have q473 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000) (Int.ofNat 1)
                 have q474 := Oom.fuse_left _ _ _ _ _ _ q473 q5 (Int.ofNat 4) (Int.ofNat 4) rfl
                 have q475 := Oom.fuse_both _ _ _ _ _ _ q474 q7 (Int.negSucc 9999) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000001000000000000000000000000000000009999) rfl
                 have q476 := Oom.fuse_cancel _ _ _ _ _ _ q475 q9 (Int.negSucc 1000000000000000000999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q477 := Oom.fuse_both _ _ _ _ _ _ q476 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                 have q478 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000010000) (Int.ofNat 1)
                 have q479 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995)
                 have q480 := Oom.fuse_both _ _ _ _ _ _ q478 q5 (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) q479
                 have q481 := Oom.fuse_cancel _ _ _ _ _ _ q480 q7 (Int.negSucc 1000000000000000001000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q482 := Oom.fuse_both _ _ _ _ _ _ q481 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q483 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996)
                   (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                 have q484 := Oom.fuse_cancel _ _ _ _ _ _ q483 q5 (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q485 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                 have q486 := Oom.fuse_both _ _ _ _ _ _ q484 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q485
                 have q487 := Oom.fuse_pos _ _ _ _ _ _ q486 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q293
                 have q488 := Oom.fuse_pos _ _ _ _ _ _ q482 rfl rfl rfl true _ q487 q312
                 have q489 := Oom.fuse_pos _ _ _ _ _ _ q477 rfl rfl rfl true _ q488 q366
                 have q490 := Oom.fuse_pos _ _ _ _ _ _ q472 rfl rfl rfl true _ q489 q381
                 have q491 := Oom.fuse_both _ _ _ _ _ _ q67 q11 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000) rfl
                 have q492 := Oom.fuse_cancel _ _ _ _ _ _ q491 q13 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q493 := Oom.fuse_both _ _ _ _ _ _ q492 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q494 := Oom.fuse_pos _ _ _ _ _ _ q493 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q490 q396
                 have q495 := Oom.fuse_cancel _ _ _ _ _ _ q81 q79 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q496 := Oom.fuse_both _ _ _ _ _ _ q495 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q497 := Oom.fuse_neg _ _ _ _ _ _ q496 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q494
                 have q498 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q92 q466 q497)
                 have q499 := Oom.fuse_cancel _ _ _ _ _ _ q75 q79 (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q500 := Oom.fuse_both _ _ _ _ _ _ q499 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q501 := Oom.fuse_pos _ _ _ _ _ _ q500 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q498
                 have q502 := Oom.fuse_neg _ _ _ _ _ _ q84 rfl rfl rfl false false q501
                 have q503 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q55 (Oom.dot (Int.ofNat 1) q79 Oom.dotZ)))) _ q78 q502
                 have q504 := Oom.fuse_pos _ _ _ _ _ _ q77 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q503)
                 have q507 := fun (q505 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.H) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dH)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _
                   (Scale.H_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q505)
                 have q508 := Oom.fuse_right _ _ _ _ _ _ q4 q9 (Int.negSucc 9) (Int.ofNat 10) rfl
                 have q509 := Oom.fuse_left _ _ _ _ _ _ q508 (Oom.L (2 ^ c.dH) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q510 := Oom.fuse_cancel _ _ _ _ _ _ q509 (Oom.L c.H) (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q511 := Oom.fuse_both _ _ _ _ _ _ q510 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q512 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dH :))
                 have q515 := fun (q513 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dH) (Oom.dot (Int.negSucc 0) (Oom.V (10 * c.dJ)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _
                   (Scale.dH_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q513)
                 have q516 := Oom.fuse_cancel _ _ _ _ _ _ q20 q9 (Int.ofNat 10) (Int.negSucc 9) rfl
                 have q517 := Oom.fuse_cancel _ _ _ _ _ _ q516 (Oom.V (10 * c.dJ)) (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q518 := Oom.fuse_both _ _ _ _ _ _ q517 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q519 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ (10 * c.dJ)) _ (@Eq.refl ℕ 10)
                 have q520 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (10 * c.dJ)) (Oom.dot (Int.negSucc 9) q9 Oom.dotZ))) q519
                 have q521 := Oom.fuse_pos _ _ _ _ _ _ q518 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q520
                 have q522 := Oom.fuse_left _ _ _ _ _ _ q508 (Oom.V (10 * c.dJ)) (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q523 := Oom.fuse_cancel _ _ _ _ _ _ q522 (Oom.V c.dH) (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q524 := Oom.fuse_both _ _ _ _ _ _ q523 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q525 := Oom.fuse_neg _ _ _ _ _ _ q524 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q521
                 have q526 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q515 q525)
                 have q527 := Oom.fuse_cancel _ _ _ _ _ _ q516 (Oom.V c.dH) (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q528 := Oom.fuse_both _ _ _ _ _ _ q527 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q529 := Oom.fuse_pos _ _ _ _ _ _ q528 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q526
                 have q530 := Oom.fuse_left _ _ _ _ _ _ q508 (Oom.V c.dH) (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q531 := Oom.fuse_cancel _ _ _ _ _ _ q530 (Oom.L (2 ^ c.dH) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q532 := Oom.fuse_both _ _ _ _ _ _ q531 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q533 := Oom.fuse_neg _ _ _ _ _ _ q532 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q529
                 have q534 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dH)) (Oom.dot (Int.negSucc 0) (Oom.V c.dH) Oom.dotZ))) :) _ q512 q533
                 have q535 := Oom.fuse_cancel _ _ _ _ _ _ q516 (Oom.L (2 ^ c.dH) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q536 := Oom.fuse_both _ _ _ _ _ _ q535 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q537 := Oom.fuse_pos _ _ _ _ _ _ q536 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q534)
                 have q538 := Oom.fuse_neg _ _ _ _ _ _ q511 rfl rfl rfl false false q537
                 have q539 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q507 q538)
                 have q540 := Oom.fuse_pos _ _ _ _ _ _ q73 rfl rfl rfl true _ q504 q539
                 have q541 := Oom.fuse_neg _ _ _ _ _ _ q66 rfl rfl rfl false false q540
                 have q542 := Oom.fuse_left _ _ _ _ _ _ q67 q9 (Int.ofNat 10) (Int.ofNat 10) rfl
                 have q543 := Oom.fuse_both _ _ _ _ _ _ q542 q11 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000) (@Eq.refl ℤ (Int.negSucc 1000000000000000000))
                 have q544 := Oom.fuse_cancel _ _ _ _ _ _ q543 q13 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q545 := Oom.fuse_both _ _ _ _ _ _ q544 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q546 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990) (Int.ofNat 1)
                 have q547 := Oom.fuse_left _ _ _ _ _ _ q546 q5 (Int.ofNat 4) (Int.ofNat 4) rfl
                 have q548 := Oom.fuse_both _ _ _ _ _ _ q547 q7 (Int.negSucc 9999) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999990000000000000009999) rfl
                 have q549 := Oom.fuse_cancel _ _ _ _ _ _ q548 q9 (Int.negSucc 1000000000000000000999999999999999989) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q550 := Oom.fuse_both _ _ _ _ _ _ q549 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                 have q551 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990000000000000010000) (Int.ofNat 1)
                 have q552 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999990000000000000009999999999999999999995)
                 have q553 := Oom.fuse_both _ _ _ _ _ _ q551 q5 (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999990000000000000009999999999999999999995) q552
                 have q554 := Oom.fuse_cancel _ _ _ _ _ _ q553 q7 (Int.negSucc 1000000000000000000999999999999999990000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q555 := Oom.fuse_both _ _ _ _ _ _ q554 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q556 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990000000000000009999999999999999999996)
                   (Int.ofNat 1000000000000000000999999999999999990000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                 have q557 := Oom.fuse_cancel _ _ _ _ _ _ q556 q5 (Int.negSucc 1000000000000000000999999999999999990000000000000009999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q558 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999990000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                 have q559 := Oom.fuse_both _ _ _ _ _ _ q557 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q558
                 have q560 := Oom.fuse_pos _ _ _ _ _ _ q559 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q293
                 have q561 := Oom.fuse_pos _ _ _ _ _ _ q555 rfl rfl rfl true _ q560 q312
                 have q562 := Oom.fuse_pos _ _ _ _ _ _ q550 rfl rfl rfl true _ q561 q366
                 have q563 := Oom.fuse_both _ _ _ _ _ _ q469 q9 (Int.ofNat 10) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999989) rfl
                 have q564 := Oom.fuse_cancel _ _ _ _ _ _ q563 q11 (Int.negSucc 1000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q565 := Oom.fuse_both _ _ _ _ _ _ q564 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q566 := Oom.fuse_pos _ _ _ _ _ _ q565 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q562 q381
                 have q567 := Oom.fuse_pos _ _ _ _ _ _ q545 rfl rfl rfl true _ q566 q396
                 have q568 := Oom.fuse_cancel _ _ _ _ _ _ q62 q32 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q569 := Oom.fuse_both _ _ _ _ _ _ q568 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q570 := Oom.fuse_neg _ _ _ _ _ _ q569 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q567
                 have q571 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q58 q541 q570)
                 have q572 := Oom.fuse_pos _ _ _ _ _ _ q53 rfl rfl rfl true _ Oom.miss_zero q571
                 have q573 := Oom.fuse_right _ _ _ _ _ _ q4 q7 (Int.ofNat 2000000000) (Int.negSucc 1999999999) rfl
                 have q574 := Oom.fuse_left _ _ _ _ _ _ q573 (Oom.V (shield 2000000000 * c.dp)) (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q575 := Oom.fuse_cancel _ _ _ _ _ _ q574 q31 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q576 := Oom.fuse_both _ _ _ _ _ _ q575 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q577 := Oom.fuse_cancel _ _ _ _ _ _ q20 q7 (Int.negSucc 1999999999) (Int.ofNat 2000000000) rfl
                 have q578 := Oom.fuse_cancel _ _ _ _ _ _ q577 (Oom.V (shield 2000000000 * c.dp)) (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q579 := Oom.fuse_both _ _ _ _ _ _ q578 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q580 := Oom.Laws.V_mul_l_up _ _ _ (@Eq.refl ℕ (shield 2000000000 * c.dp)) _ (shield_eq 2000000000)
                 have q581 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (shield 2000000000 * c.dp)) (Oom.dot (Int.ofNat 2000000000) q7 Oom.dotZ))) q580
                 have q582 := Oom.fuse_pos _ _ _ _ _ _ q579 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q581
                 have q583 := Oom.fuse_neg _ _ _ _ _ _ q576 rfl rfl rfl false false q582
                 have q584 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q31 (Oom.dot (Int.ofNat 1) (Oom.V (shield 2000000000 * c.dp)) Oom.dotZ)))) _ (Oom.Laws.L_powTwo_up _ _
                   (@Eq.refl ℕ q29)) q583
                 have q585 := Oom.fuse_pos _ _ _ _ _ _ q47 rfl rfl rfl true _ q572 (Oom.FM.Forward.toHolds _ _ q584)
                 have q586 := Oom.fuse_neg _ _ _ _ _ _ q39 rfl rfl rfl false false q585
                 have q587 := Oom.fuse_left _ _ _ _ _ _ q40 q7 (Int.negSucc 2000009999) (Int.negSucc 2000009999) rfl
                 have q588 := Oom.fuse_left _ _ _ _ _ _ q587 q9 (Int.ofNat 10) (Int.ofNat 10) rfl
                 have q589 := Oom.fuse_both _ _ _ _ _ _ q588 q11 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000) (@Eq.refl ℤ (Int.negSucc 1000000000000000000))
                 have q590 := Oom.fuse_cancel _ _ _ _ _ _ q589 q13 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q591 := Oom.fuse_both _ _ _ _ _ _ q590 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                 have q592 := Oom.fuse_left _ _ _ _ _ _ q468 q7 (Int.negSucc 2000009999) (Int.negSucc 2000009999) rfl
                 have q593 := Oom.fuse_both _ _ _ _ _ _ q592 q9 (Int.ofNat 10) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999989) rfl
                 have q594 := Oom.fuse_cancel _ _ _ _ _ _ q593 q11 (Int.negSucc 1000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q595 := Oom.fuse_both _ _ _ _ _ _ q594 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q596 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990000000002000010000) (Int.ofNat 1)
                 have q597 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999990000000002000009999999999999999999995)
                 have q598 := Oom.fuse_both _ _ _ _ _ _ q596 q5 (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999990000000002000009999999999999999999995) q597
                 have q599 := Oom.fuse_cancel _ _ _ _ _ _ q598 q7 (Int.negSucc 1000000000000000000999999999999999990000000002000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q600 := Oom.fuse_both _ _ _ _ _ _ q599 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q601 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990000000002000009999999999999999999996)
                   (Int.ofNat 1000000000000000000999999999999999990000000002000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                 have q602 := Oom.fuse_cancel _ _ _ _ _ _ q601 q5 (Int.negSucc 1000000000000000000999999999999999990000000002000009999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q603 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999990000000002000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                 have q604 := Oom.fuse_both _ _ _ _ _ _ q602 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q603
                 have q605 := Oom.fuse_pos _ _ _ _ _ _ q604 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q293
                 have q606 := Oom.fuse_pos _ _ _ _ _ _ q600 rfl rfl rfl true _ q605 q312
                 have q607 := Oom.fuse_both _ _ _ _ _ _ q547 q7 (Int.negSucc 2000009999) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999990000000002000009999) rfl
                 have q608 := Oom.fuse_cancel _ _ _ _ _ _ q607 q9 (Int.negSucc 1000000000000000000999999999999999989) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q609 := Oom.fuse_both _ _ _ _ _ _ q608 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q610 := Oom.fuse_pos _ _ _ _ _ _ q609 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q606 q366
                 have q611 := Oom.fuse_pos _ _ _ _ _ _ q595 rfl rfl rfl true _ q610 q381
                 have q612 := Oom.fuse_pos _ _ _ _ _ _ q591 rfl rfl rfl true _ q611 q396
                 have q613 := Oom.fuse_cancel _ _ _ _ _ _ q14 q30 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q614 := Oom.fuse_both _ _ _ _ _ _ q613 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q615 := Oom.fuse_neg _ _ _ _ _ _ q614 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q612
                 have q616 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q35 q586 q615)
                 have q617 := Oom.fuse_cancel _ _ _ _ _ _ q25 q30 (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q618 := Oom.fuse_both _ _ _ _ _ _ q617 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q619 := Oom.fuse_pos _ _ _ _ _ _ q618 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q616
                 have q620 := Oom.fuse_left _ _ _ _ _ _ q14 q30 (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q621 := Oom.fuse_cancel _ _ _ _ _ _ q620 q15 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q622 := Oom.fuse_both _ _ _ _ _ _ q621 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q623 := Oom.fuse_neg _ _ _ _ _ _ q622 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q619
                 have q624 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q15 (Oom.dot (Int.ofNat 1) q30 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) q623
                 have q625 := Oom.fuse_pos _ _ _ _ _ _ q27 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q624)
                 have q626 := Oom.fuse_neg _ _ _ _ _ _ q19 rfl rfl rfl false false q625
                 have q627 := Oom.fuse_cancel _ _ _ _ _ _ q20 q5 (Int.negSucc 3) (Int.ofNat 4) rfl
                 have q628 := Oom.fuse_both _ _ _ _ _ _ q627 q7 (Int.ofNat 2000010000) (Int.negSucc 9999) (Int.ofNat 2000000000) rfl
                 have q629 := Oom.fuse_both _ _ _ _ _ _ q628 q9 (Int.negSucc 9) (Int.ofNat 9) (Int.negSucc 0) rfl
                 have q630 := Oom.fuse_cancel _ _ _ _ _ _ q629 q11 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q631 := Oom.fuse_cancel _ _ _ _ _ _ q630 q13 (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q632 := Oom.fuse_cancel _ _ _ _ _ _ q631 q17 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q633 := Oom.fuse_both _ _ _ _ _ _ q632 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q634 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 999999998000000000)
                 have q635 := Oom.fuse_both _ _ _ _ _ _ q634 q7 (Int.ofNat 2000000000) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                 have q636 := Oom.fuse_cancel _ _ _ _ _ _ q635 q9 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q637 := Oom.fuse_both _ _ _ _ _ _ q636 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q638 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000)
                 have q639 := Oom.fuse_right _ _ _ _ _ _ q638 q5 (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                 have q640 := Oom.fuse_cancel _ _ _ _ _ _ q639 q7 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q641 := Oom.fuse_both _ _ _ _ _ _ q640 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q642 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                 have q643 := Oom.fuse_cancel _ _ _ _ _ _ q642 q5 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q644 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                 have q645 := Oom.fuse_both _ _ _ _ _ _ q643 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q644
                 have q646 := Oom.fuse_pos _ _ _ _ _ _ q645 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q293
                 have q647 := Oom.fuse_pos _ _ _ _ _ _ q641 rfl rfl rfl true _ q646 q312
                 have q648 := Oom.fuse_pos _ _ _ _ _ _ q637 rfl rfl rfl true _ q647 q366
                 have q652 := Oom.fuse_right _ _ _ _ _ _ q4 q5 (Int.ofNat 4) (Int.negSucc 3) rfl
                 have q653 := Oom.fuse_right _ _ _ _ _ _ q652 q7 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                 have q654 := Oom.fuse_right _ _ _ _ _ _ q653 q9 (Int.ofNat 9) (Int.negSucc 8) rfl
                 have q655 := Oom.fuse_right _ _ _ _ _ _ q654 q11 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                 have q656 := Oom.fuse_right _ _ _ _ _ _ q655 q13 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q657 := Oom.fuse_left _ _ _ _ _ _ q656 (Oom.L q2) (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q658 := Oom.fuse_cancel _ _ _ _ _ _ q657 q17 (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q659 := Oom.fuse_both _ _ _ _ _ _ q658 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q660 := Oom.fuse_cancel _ _ _ _ _ _ q627 q7 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                 have q661 := Oom.fuse_cancel _ _ _ _ _ _ q660 q9 (Int.negSucc 8) (Int.ofNat 9) rfl
                 have q662 := Oom.fuse_cancel _ _ _ _ _ _ q661 q11 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q663 := Oom.fuse_cancel _ _ _ _ _ _ q662 q13 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q664 := Oom.fuse_cancel _ _ _ _ _ _ q663 (Oom.L q2) (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q665 := Oom.fuse_both _ _ _ _ _ _ q664 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 let q667 := Oom.L (c.E / c.J ^ 9)
                 have q669 := fun (q666 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q2) (Oom.dot (Int.negSucc 0) q667 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ q2 (@Eq.refl ℕ (c.E / c.J ^ 9 :)))
                   (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q667 _ _ _ rfl) q666)
                 let q671 := Oom.L (c.J ^ 9)
                 let q673 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q671 Oom.dotZ)
                 have q674 := Oom.binary_num _ _ (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true)
                 have q675 := Oom.binary_eq _ _ (Scale.T_eq c) (Binary.pow c.dT q674)
                 have q676 := Oom.binary_eq _ _ (Scale.p_eq c) (Binary.pow c.dp q674)
                 have q677 := Oom.binary_eq _ _ (Scale.h_eq c) (Binary.pow (shield 10000) q676)
                 have q678 := Oom.binary_eq _ _ (Scale.s_eq c) (Binary.pow c.S q674)
                 have q679 := Binary.div (Binary.mul (Binary.pow c.h q674) q677) (Binary.pow 4 q678)
                 have q680 := Binary.mul q675 (Oom.binary_eq _ _ (Scale.P_eq c) q679)
                 have q681 := Oom.binary_eq _ _ (Scale.J_eq c) (Binary.pow c.dJ q674)
                 have q683 := fun (q670 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q667 (Oom.dot (Int.ofNat 1) q671 (Oom.dot (Int.negSucc 0) q55 Oom.dotZ))))) (q672 : Oom.Miss false q673) =>
                   Oom.Laws.L_div_exact _ _ _ rfl (Oom.binary_eq _ _ (Scale.E_eq c) q680) (Binary.pow 9 q681) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q667 _ _ _ (@Oom.Order.step _ _ q55 q671 _ _ rfl) rfl) q670) q672
                 have q684 := Oom.fuse_left _ _ _ _ _ _ q656 q55 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q685 := Oom.fuse_left _ _ _ _ _ _ q684 q671 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                 have q686 := Oom.fuse_cancel _ _ _ _ _ _ q685 q667 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q687 := Oom.fuse_both _ _ _ _ _ _ q686 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q688 := Oom.fuse_left _ _ _ _ _ _ q20 q5 (Int.negSucc 3) (Int.negSucc 3) rfl
                 have q689 := Oom.fuse_left _ _ _ _ _ _ q688 q7 (Int.ofNat 10000) (Int.ofNat 10000) rfl
                 have q690 := Oom.fuse_cancel _ _ _ _ _ _ q689 q9 (Int.negSucc 8) (Int.ofNat 9) rfl
                 have q691 := Oom.fuse_left _ _ _ _ _ _ q690 q11 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                 have q692 := Oom.fuse_left _ _ _ _ _ _ q691 q13 (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q693 := Oom.fuse_left _ _ _ _ _ _ q692 q55 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q694 := Oom.fuse_cancel _ _ _ _ _ _ q693 q671 (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q695 := Oom.fuse_both _ _ _ _ _ _ q694 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q696 := Oom.fuse_cancel _ _ _ _ _ _ q660 q11 (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q697 := Oom.fuse_cancel _ _ _ _ _ _ q696 q13 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q698 := Oom.fuse_cancel _ _ _ _ _ _ q697 q55 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q699 := Oom.fuse_both _ _ _ _ _ _ q698 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q702 := fun (q700 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q55 q89))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.E_eq c))) (@Oom.Order.restore _ _ _ _
                   (@Oom.Order.step _ _ q79 q55 _ q89 rfl) q700)
                 have q703 := Oom.fuse_right _ _ _ _ _ _ q653 q11 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q704 := Oom.fuse_right _ _ _ _ _ _ q703 q13 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                 have q705 := Oom.fuse_left _ _ _ _ _ _ q704 q79 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q706 := Oom.fuse_cancel _ _ _ _ _ _ q705 q55 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q707 := Oom.fuse_both _ _ _ _ _ _ q706 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q712 := fun (q708 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q79 (Oom.dot (Int.negSucc 0) q86 (Oom.dot (Int.negSucc 0) q87 Oom.dotZ))))) (q709 : Oom.Miss false (Oom.dot
                   (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q87 Oom.dotZ))) (q710 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q86 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl
                   (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q79 _ _ _ (@Oom.Order.step _ _ q87 q86 _ _ rfl) rfl) q708) q709 q710
                 have q713 := Oom.fuse_left _ _ _ _ _ _ q703 q87 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q714 := Oom.fuse_right _ _ _ _ _ _ q713 q13 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                 have q715 := Oom.fuse_left _ _ _ _ _ _ q714 q86 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q716 := Oom.fuse_cancel _ _ _ _ _ _ q715 q79 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q717 := Oom.fuse_both _ _ _ _ _ _ q716 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q718 := Oom.fuse_left _ _ _ _ _ _ q660 q11 (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q719 := Oom.fuse_left _ _ _ _ _ _ q718 q87 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q720 := Oom.fuse_cancel _ _ _ _ _ _ q719 q13 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q721 := Oom.fuse_cancel _ _ _ _ _ _ q720 q86 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q722 := Oom.fuse_both _ _ _ _ _ _ q721 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q725 := fun (q723 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q87 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dT)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _
                   (Scale.T_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q87 _ _ rfl) q723)
                 have q726 := Oom.fuse_right _ _ _ _ _ _ q4 q11 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q727 := Oom.fuse_left _ _ _ _ _ _ q726 (Oom.L (2 ^ c.dT) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q728 := Oom.fuse_cancel _ _ _ _ _ _ q727 q87 (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q729 := Oom.fuse_both _ _ _ _ _ _ q728 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q730 := Oom.fuse_cancel _ _ _ _ _ _ q20 q11 (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q731 := Oom.fuse_cancel _ _ _ _ _ _ q730 (Oom.L (2 ^ c.dT) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q732 := Oom.fuse_both _ _ _ _ _ _ q731 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q733 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dT :))
                 have q734 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dT)) (Oom.dot (Int.negSucc 0) q11 Oom.dotZ)) :) q733
                 have q735 := Oom.fuse_pos _ _ _ _ _ _ q732 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q734
                 have q736 := Oom.fuse_neg _ _ _ _ _ _ q729 rfl rfl rfl false false q735
                 have q737 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q725 q736)
                 have q738 := Oom.fuse_cancel _ _ _ _ _ _ q730 q87 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q739 := Oom.fuse_both _ _ _ _ _ _ q738 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q740 := Oom.fuse_pos _ _ _ _ _ _ q739 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q737
                 have q743 := fun (q741 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q86 q129))) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@Oom.eq_bwd _ _ (Scale.P_eq c))) (@Oom.Order.restore _ _ _ _
                   (@Oom.Order.step _ _ q120 q86 _ q129 rfl) q741)
                 have q744 := Oom.fuse_right _ _ _ _ _ _ q653 q13 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q745 := Oom.fuse_left _ _ _ _ _ _ q744 q120 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q746 := Oom.fuse_cancel _ _ _ _ _ _ q745 q86 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q747 := Oom.fuse_both _ _ _ _ _ _ q746 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 let q750 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q126 Oom.dotZ)
                 have q752 := fun (q748 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q120 (Oom.dot (Int.ofNat 1) q126 q148)))) (q749 : Oom.Miss false q750) => Oom.Laws.L_div_exact _ _ _ rfl (Binary.mul
                   (Binary.pow c.h q674) q677) (Binary.pow 4 q678) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q120 _ _ _ (@Oom.Order.step _ _ q127 q126 _ q148 rfl) rfl) q748) q749
                 have q753 := Oom.fuse_left _ _ _ _ _ _ q744 q127 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q754 := Oom.fuse_left _ _ _ _ _ _ q753 q126 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                 have q755 := Oom.fuse_cancel _ _ _ _ _ _ q754 q120 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q756 := Oom.fuse_both _ _ _ _ _ _ q755 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q757 := Oom.fuse_left _ _ _ _ _ _ q627 q7 (Int.ofNat 10000) (Int.ofNat 10000) rfl
                 have q758 := Oom.fuse_left _ _ _ _ _ _ q757 q13 (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q759 := Oom.fuse_left _ _ _ _ _ _ q758 q127 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q760 := Oom.fuse_cancel _ _ _ _ _ _ q759 q126 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q761 := Oom.fuse_both _ _ _ _ _ _ q760 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q762 := Oom.fuse_cancel _ _ _ _ _ _ q20 q7 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                 have q763 := Oom.fuse_cancel _ _ _ _ _ _ q762 q13 (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q764 := Oom.fuse_cancel _ _ _ _ _ _ q763 q127 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q765 := Oom.fuse_both _ _ _ _ _ _ q764 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 let q767 := Oom.dot (Int.negSucc 0) (Oom.L q119) Oom.dotZ
                 have q771 := fun (q766 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q127 (Oom.dot (Int.negSucc 0) q146 q767)))) (q768 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q767))
                   (q769 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q146 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q127 _ _ _
                   (@Oom.Order.step _ _ _ q146 _ q767 rfl) rfl) q766) q768 q769
                 have q772 := Oom.fuse_right _ _ _ _ _ _ q4 q7 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                 have q773 := Oom.fuse_right _ _ _ _ _ _ q772 q13 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q774 := Oom.fuse_left _ _ _ _ _ _ q773 (Oom.L q119) (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q775 := Oom.fuse_left _ _ _ _ _ _ q774 q146 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q776 := Oom.fuse_cancel _ _ _ _ _ _ q775 q127 (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q777 := Oom.fuse_both _ _ _ _ _ _ q776 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q778 := Oom.fuse_left _ _ _ _ _ _ q762 q13 (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q779 := Oom.fuse_left _ _ _ _ _ _ q778 (Oom.L q119) (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q780 := Oom.fuse_cancel _ _ _ _ _ _ q779 q146 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q781 := Oom.fuse_both _ _ _ _ _ _ q780 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q782 := Oom.fuse_cancel _ _ _ _ _ _ q20 q13 (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q783 := Oom.fuse_cancel _ _ _ _ _ _ q782 (Oom.L q119) (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q784 := Oom.fuse_both _ _ _ _ _ _ q783 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q785 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q119) (Oom.dot (Int.negSucc 0) q13 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ q119))
                 have q786 := Oom.fuse_pos _ _ _ _ _ _ q784 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q785
                 have q789 := fun (q787 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q146 q317))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.h_eq c))) (@Oom.Order.restore _ _ _ _
                   (@Oom.Order.step _ _ q172 q146 _ q317 rfl) q787)
                 have q790 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.p ^ shield 10000 :)) _ (shield_eq 10000) (@Eq.refl Bool true)
                 have q791 := Oom.fuse_right _ _ _ _ _ _ q169 q7 (Int.negSucc 9999) (Int.ofNat 1) rfl
                 have q792 := Oom.fuse_left _ _ _ _ _ _ q791 (Oom.L c.p) (Int.negSucc 9999) (Int.negSucc 0) rfl
                 have q793 := Oom.fuse_cancel _ _ _ _ _ _ q792 q172 (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q794 := Oom.fuse_both _ _ _ _ _ _ q793 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q797 := fun (q795 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.p) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dp)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _
                   (Scale.p_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q795)
                 have q798 := Oom.fuse_right _ _ _ _ _ _ q4 q7 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q799 := Oom.fuse_left _ _ _ _ _ _ q798 (Oom.L (2 ^ c.dp) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q800 := Oom.fuse_cancel _ _ _ _ _ _ q799 (Oom.L c.p) (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q801 := Oom.fuse_both _ _ _ _ _ _ q800 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q802 := Oom.fuse_cancel _ _ _ _ _ _ q20 q7 (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q803 := Oom.fuse_cancel _ _ _ _ _ _ q802 (Oom.L (2 ^ c.dp) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q804 := Oom.fuse_both _ _ _ _ _ _ q803 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q805 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dp :))
                 have q806 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dp)) (Oom.dot (Int.negSucc 0) q7 Oom.dotZ)) :) q805
                 have q807 := Oom.fuse_pos _ _ _ _ _ _ q804 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q806
                 have q808 := Oom.fuse_neg _ _ _ _ _ _ q801 rfl rfl rfl false false q807
                 have q809 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q797 q808)
                 have q810 := Oom.fuse_cancel _ _ _ _ _ _ q802 (Oom.L c.p) (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q811 := Oom.fuse_both _ _ _ _ _ _ q810 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q812 := Oom.fuse_pos _ _ _ _ _ _ q811 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q809
                 have q813 := Oom.fuse_neg _ _ _ _ _ _ q794 rfl rfl rfl false false q812
                 have q814 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q172 (Oom.dot (Int.negSucc 9999) (Oom.L c.p) Oom.dotZ)))) _ q790 q813
                 have q815 := Oom.fuse_cancel _ _ _ _ _ _ q762 q172 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q816 := Oom.fuse_both _ _ _ _ _ _ q815 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q817 := Oom.fuse_pos _ _ _ _ _ _ q816 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q814)
                 have q818 := Oom.fuse_left _ _ _ _ _ _ q772 q172 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q819 := Oom.fuse_cancel _ _ _ _ _ _ q818 q146 (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q820 := Oom.fuse_both _ _ _ _ _ _ q819 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q821 := Oom.fuse_neg _ _ _ _ _ _ q820 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q817
                 have q822 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q789 q821)
                 have q823 := Oom.fuse_pos _ _ _ _ _ _ q781 rfl rfl rfl true _ q786 q822
                 have q824 := Oom.fuse_neg _ _ _ _ _ _ q777 rfl rfl rfl false false q823
                 have q825 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                 have q826 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                 have q827 := Oom.fuse_right _ _ _ _ _ _ q825 q5 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) q826
                 have q828 := Oom.fuse_cancel _ _ _ _ _ _ q827 q7 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q829 := Oom.fuse_both _ _ _ _ _ _ q828 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q830 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                   (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                 have q831 := Oom.fuse_cancel _ _ _ _ _ _ q830 q5 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q832 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                 have q833 := Oom.fuse_both _ _ _ _ _ _ q831 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q832
                 have q834 := Oom.fuse_pos _ _ _ _ _ _ q833 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q293
                 have q835 := Oom.fuse_pos _ _ _ _ _ _ q829 rfl rfl rfl false _ q834 q312
                 have q836 := Oom.fuse_right _ _ _ _ _ _ q338 q7 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                 have q837 := Oom.fuse_cancel _ _ _ _ _ _ q836 q9 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q838 := Oom.fuse_both _ _ _ _ _ _ q837 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q839 := Oom.fuse_pos _ _ _ _ _ _ q838 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q835 q366
                 have q840 := Oom.fuse_right _ _ _ _ _ _ q333 q9 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
                 have q841 := Oom.fuse_cancel _ _ _ _ _ _ q840 q11 (Int.negSucc 999999999999999999) (Int.ofNat 1) rfl
                 have q842 := Oom.fuse_both _ _ _ _ _ _ q841 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q843 := Oom.fuse_pos _ _ _ _ _ _ q842 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q839 q381
                 have q844 := Oom.fuse_right _ _ _ _ _ _ q20 q11 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                 have q845 := Oom.fuse_cancel _ _ _ _ _ _ q844 q13 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q846 := Oom.fuse_both _ _ _ _ _ _ q845 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q847 := Oom.fuse_pos _ _ _ _ _ _ q846 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q843 q396
                 have q848 := Oom.fuse_right _ _ _ _ _ _ q20 q13 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q849 := Oom.fuse_cancel _ _ _ _ _ _ q848 (Oom.L q119) (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q850 := Oom.fuse_both _ _ _ _ _ _ q849 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                 have q851 := Oom.fuse_pos _ _ _ _ _ _ q850 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q847 q785
                 let q852 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q127 (Oom.dot (Int.negSucc 0) q13 (Oom.dot (Int.negSucc 9999) q7 Oom.dotZ)))
                 have q853 := Oom.FM.Forward.constImp (Oom.Miss false q852) _ q851
                 have q854 := Oom.fuse_right _ _ _ _ _ _ q20 q7 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                 have q855 := Oom.fuse_cancel _ _ _ _ _ _ q854 q146 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q856 := Oom.fuse_both _ _ _ _ _ _ q855 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                 have q857 := Oom.fuse_pos _ _ _ _ _ _ q297 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q293
                 have q858 := Oom.fuse_pos _ _ _ _ _ _ q195 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q857 q312
                 have q859 := Oom.fuse_pos _ _ _ _ _ _ q856 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q858 q822
                 have q860 := Oom.FM.Forward.constImp (Oom.Miss false q852) _ q859
                 have q861 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q771 q824 q853 q860)
                 have q862 := Oom.fuse_pos _ _ _ _ _ _ q765 rfl rfl rfl true _ Oom.miss_zero q861
                 have q863 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.s ^ 4 :)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
                 have q864 := Oom.fuse_right _ _ _ _ _ _ q404 q5 (Int.ofNat 4) (Int.negSucc 0) rfl
                 have q865 := Oom.fuse_left _ _ _ _ _ _ q864 (Oom.L c.s) (Int.ofNat 4) (Int.ofNat 1) rfl
                 have q866 := Oom.fuse_cancel _ _ _ _ _ _ q865 q126 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q867 := Oom.fuse_both _ _ _ _ _ _ q866 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q868 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.s_eq c))
                 have q869 := Oom.fuse_right _ _ _ _ _ _ q4 q5 (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q870 := Oom.fuse_left _ _ _ _ _ _ q869 (Oom.L (2 ^ c.S) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q871 := Oom.fuse_cancel _ _ _ _ _ _ q870 (Oom.L c.s) (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q872 := Oom.fuse_both _ _ _ _ _ _ q871 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q873 := Oom.fuse_cancel _ _ _ _ _ _ q20 q5 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q874 := Oom.fuse_cancel _ _ _ _ _ _ q873 (Oom.L (2 ^ c.S) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q875 := Oom.fuse_both _ _ _ _ _ _ q874 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q876 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.S :))
                 have q877 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.S)) (Oom.dot (Int.ofNat 1) q5 Oom.dotZ)) :) q876
                 have q878 := Oom.fuse_pos _ _ _ _ _ _ q875 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q877
                 have q879 := Oom.fuse_neg _ _ _ _ _ _ q872 rfl rfl rfl false false q878
                 have q880 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.s) (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.S)) Oom.dotZ))) :) _ q868 q879
                 have q881 := Oom.fuse_cancel _ _ _ _ _ _ q873 (Oom.L c.s) (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q882 := Oom.fuse_both _ _ _ _ _ _ q881 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q883 := Oom.fuse_pos _ _ _ _ _ _ q882 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q880)
                 have q884 := Oom.fuse_neg _ _ _ _ _ _ q867 rfl rfl rfl false false q883
                 have q885 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                 have q886 := Oom.fuse_cancel _ _ _ _ _ _ q885 q5 (Int.negSucc 3) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q887 := @Eq.refl ℤ (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                 have q888 := Oom.fuse_both _ _ _ _ _ _ q886 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q887
                 have q889 := Oom.fuse_pos _ _ _ _ _ _ q888 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q293
                 have q890 := Oom.fuse_cancel _ _ _ _ _ _ q652 q126 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q891 := Oom.fuse_both _ _ _ _ _ _ q890 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                 have q892 := Oom.fuse_neg _ _ _ _ _ _ q891 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q889
                 have q893 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q126 (Oom.dot (Int.ofNat 4) (Oom.L c.s) Oom.dotZ)))) (Oom.Miss false q750) _ q863 q884 q892
                 have q894 := Oom.fuse_pos _ _ _ _ _ _ q761 rfl rfl rfl true _ q862 (Oom.FM.Forward.toHolds _ _ q893)
                 have q895 := Oom.fuse_neg _ _ _ _ _ _ q756 rfl rfl rfl false false q894
                 have q896 := Oom.fuse_right _ _ _ _ _ _ q20 q5 (Int.negSucc 3) (Int.negSucc 3) rfl
                 have q897 := Oom.fuse_cancel _ _ _ _ _ _ q896 q126 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q898 := Oom.fuse_both _ _ _ _ _ _ q897 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                 have q899 := Oom.fuse_pos _ _ _ _ _ _ q888 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q293
                 have q900 := Oom.fuse_pos _ _ _ _ _ _ q898 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q899 (Oom.FM.Forward.toHolds _ _ q428)
                 let q901 := Oom.dot (Int.negSucc 9999) q7 (Oom.dot (Int.ofNat 4) q5 Oom.dotZ)
                 have q902 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q120 (Oom.dot (Int.negSucc 0) q13 q901)))) _ q900
                 have q903 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q752 q895 q902)
                 have q904 := Oom.fuse_cancel _ _ _ _ _ _ q660 q13 (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q905 := Oom.fuse_cancel _ _ _ _ _ _ q904 q120 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q906 := Oom.fuse_both _ _ _ _ _ _ q905 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q907 := Oom.fuse_pos _ _ _ _ _ _ q906 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q903
                 have q908 := Oom.fuse_neg _ _ _ _ _ _ q747 rfl rfl rfl false false q907
                 have q909 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q743 q908)
                 have q910 := Oom.fuse_pos _ _ _ _ _ _ q722 rfl rfl rfl true _ q740 q909
                 have q911 := Oom.fuse_neg _ _ _ _ _ _ q717 rfl rfl rfl false false q910
                 have q912 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                   (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                 have q913 := Oom.fuse_cancel _ _ _ _ _ _ q912 q5 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q914 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                 have q915 := Oom.fuse_both _ _ _ _ _ _ q913 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q914
                 have q916 := Oom.fuse_pos _ _ _ _ _ _ q915 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q293
                 have q917 := Oom.fuse_right _ _ _ _ _ _ q338 q5 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                 have q918 := Oom.fuse_cancel _ _ _ _ _ _ q917 q7 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q919 := Oom.fuse_both _ _ _ _ _ _ q918 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q920 := Oom.fuse_pos _ _ _ _ _ _ q919 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q916 q312
                 have q921 := Oom.fuse_right _ _ _ _ _ _ q333 q7 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
                 have q922 := Oom.fuse_cancel _ _ _ _ _ _ q921 q9 (Int.negSucc 999999999999999999) (Int.ofNat 1) rfl
                 have q923 := Oom.fuse_both _ _ _ _ _ _ q922 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q924 := Oom.fuse_pos _ _ _ _ _ _ q923 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q920 q366
                 have q925 := Oom.fuse_right _ _ _ _ _ _ q20 q9 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                 have q926 := Oom.fuse_cancel _ _ _ _ _ _ q925 q11 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q927 := Oom.fuse_both _ _ _ _ _ _ q926 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q928 := Oom.fuse_pos _ _ _ _ _ _ q927 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q924 q381
                 have q929 := Oom.fuse_right _ _ _ _ _ _ q20 q11 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q930 := Oom.fuse_cancel _ _ _ _ _ _ q929 q87 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q931 := Oom.fuse_both _ _ _ _ _ _ q930 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                 have q932 := Oom.fuse_pos _ _ _ _ _ _ q931 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q928 q737
                 let q933 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q79 (Oom.dot (Int.negSucc 0) q13 (Oom.dot (Int.negSucc 0) q11 q901)))
                 have q934 := Oom.FM.Forward.constImp (Oom.Miss false q933) _ q932
                 have q935 := Oom.fuse_right _ _ _ _ _ _ q20 q5 (Int.ofNat 4) (Int.ofNat 4) rfl
                 have q936 := Oom.fuse_right _ _ _ _ _ _ q935 q7 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                 have q937 := Oom.fuse_right _ _ _ _ _ _ q936 q13 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q938 := Oom.fuse_cancel _ _ _ _ _ _ q937 q86 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q939 := Oom.fuse_both _ _ _ _ _ _ q938 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                 have q940 := Oom.fuse_pos _ _ _ _ _ _ q443 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q293
                 have q941 := Oom.fuse_pos _ _ _ _ _ _ q447 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q940 q312
                 have q942 := Oom.fuse_pos _ _ _ _ _ _ q439 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q941 q366
                 have q943 := Oom.fuse_pos _ _ _ _ _ _ q435 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q942 q381
                 have q944 := Oom.fuse_pos _ _ _ _ _ _ q453 rfl rfl rfl false _ q943 q396
                 have q945 := Oom.fuse_pos _ _ _ _ _ _ q939 rfl rfl rfl false _ q944 q909
                 have q946 := Oom.FM.Forward.constImp (Oom.Miss false q933) _ q945
                 have q947 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q712 q911 q934 q946)
                 have q948 := Oom.fuse_cancel _ _ _ _ _ _ q697 q79 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q949 := Oom.fuse_both _ _ _ _ _ _ q948 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q950 := Oom.fuse_pos _ _ _ _ _ _ q949 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q947
                 have q951 := Oom.fuse_neg _ _ _ _ _ _ q707 rfl rfl rfl false false q950
                 have q952 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q702 q951)
                 have q953 := Oom.fuse_pos _ _ _ _ _ _ q699 rfl rfl rfl true _ Oom.miss_zero q952
                 have q954 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.J ^ 9 :)) _ (@Eq.refl ℕ 9) (@Eq.refl Bool true)
                 have q955 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 9)
                 have q956 := Oom.fuse_right _ _ _ _ _ _ q955 q9 (Int.ofNat 9) (Int.negSucc 0) rfl
                 have q957 := Oom.fuse_left _ _ _ _ _ _ q956 (Oom.L c.J) (Int.ofNat 9) (Int.ofNat 1) rfl
                 have q958 := Oom.fuse_cancel _ _ _ _ _ _ q957 q671 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q959 := Oom.fuse_both _ _ _ _ _ _ q958 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q960 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.J_eq c))
                 have q961 := Oom.fuse_right _ _ _ _ _ _ q4 q9 (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q962 := Oom.fuse_left _ _ _ _ _ _ q961 (Oom.L (2 ^ c.dJ) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q963 := Oom.fuse_cancel _ _ _ _ _ _ q962 (Oom.L c.J) (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q964 := Oom.fuse_both _ _ _ _ _ _ q963 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q965 := Oom.fuse_cancel _ _ _ _ _ _ q20 q9 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q966 := Oom.fuse_cancel _ _ _ _ _ _ q965 (Oom.L (2 ^ c.dJ) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q967 := Oom.fuse_both _ _ _ _ _ _ q966 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q968 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dJ :))
                 have q969 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dJ)) (Oom.dot (Int.ofNat 1) q9 Oom.dotZ)) :) q968
                 have q970 := Oom.fuse_pos _ _ _ _ _ _ q967 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q969
                 have q971 := Oom.fuse_neg _ _ _ _ _ _ q964 rfl rfl rfl false false q970
                 have q972 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.J) (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dJ)) Oom.dotZ))) :) _ q960 q971
                 have q973 := Oom.fuse_cancel _ _ _ _ _ _ q965 (Oom.L c.J) (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q974 := Oom.fuse_both _ _ _ _ _ _ q973 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q975 := Oom.fuse_pos _ _ _ _ _ _ q974 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q972)
                 have q976 := Oom.fuse_neg _ _ _ _ _ _ q959 rfl rfl rfl false false q975
                 have q977 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9) (Int.ofNat 1)
                 have q978 := Oom.fuse_right _ _ _ _ _ _ q977 q7 (Int.negSucc 999999999999999999) (Int.negSucc 8999999999999999999) rfl
                 have q979 := Oom.fuse_cancel _ _ _ _ _ _ q978 q9 (Int.negSucc 8) (Int.ofNat 1) rfl
                 have q980 := Oom.fuse_both _ _ _ _ _ _ q979 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q981 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9000000000000000000) (Int.ofNat 1)
                 have q982 := Oom.fuse_right _ _ _ _ _ _ q981 q5 (Int.negSucc 999999999999999999) (Int.negSucc 8999999999999999999999999999999999999) rfl
                 have q983 := Oom.fuse_cancel _ _ _ _ _ _ q982 q7 (Int.negSucc 8999999999999999999) (Int.ofNat 1) rfl
                 have q984 := Oom.fuse_both _ _ _ _ _ _ q983 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                 have q985 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9000000000000000000000000000000000000)
                   (Int.ofNat 9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                 have q986 := Oom.fuse_cancel _ _ _ _ _ _ q985 q5 (Int.negSucc 8999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q987 := @Eq.refl ℤ (Int.negSucc 9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                 have q988 := Oom.fuse_both _ _ _ _ _ _ q986 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q987
                 have q989 := Oom.fuse_pos _ _ _ _ _ _ q988 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q293
                 have q990 := Oom.fuse_pos _ _ _ _ _ _ q984 rfl rfl rfl true _ q989 q312
                 have q991 := Oom.fuse_pos _ _ _ _ _ _ q980 rfl rfl rfl true _ q990 q366
                 have q992 := Oom.fuse_right _ _ _ _ _ _ q4 q9 (Int.ofNat 9) (Int.negSucc 8) rfl
                 have q993 := Oom.fuse_cancel _ _ _ _ _ _ q992 q671 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q994 := Oom.fuse_both _ _ _ _ _ _ q993 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                 have q995 := Oom.fuse_neg _ _ _ _ _ _ q994 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q991
                 have q996 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q671 (Oom.dot (Int.ofNat 9) (Oom.L c.J) Oom.dotZ)))) (Oom.Miss false q673) _ q954 q976 q995
                 have q997 := Oom.fuse_pos _ _ _ _ _ _ q695 rfl rfl rfl true _ q953 (Oom.FM.Forward.toHolds _ _ q996)
                 have q998 := Oom.fuse_neg _ _ _ _ _ _ q687 rfl rfl rfl false false q997
                 have q999 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.J ^ 9 :)) _ (@Eq.refl ℕ 9) (@Eq.refl Bool true)
                 have q1000 := Oom.fuse_right _ _ _ _ _ _ q955 q9 (Int.negSucc 8) (Int.ofNat 1) rfl
                 have q1001 := Oom.fuse_left _ _ _ _ _ _ q1000 (Oom.L c.J) (Int.negSucc 8) (Int.negSucc 0) rfl
                 have q1002 := Oom.fuse_cancel _ _ _ _ _ _ q1001 q671 (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q1003 := Oom.fuse_both _ _ _ _ _ _ q1002 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q1006 := fun (q1004 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.J) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dJ)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                   (Oom.eq_bwd _ _ (Scale.J_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q1004)
                 have q1007 := Oom.fuse_right _ _ _ _ _ _ q4 q9 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q1008 := Oom.fuse_left _ _ _ _ _ _ q1007 (Oom.L (2 ^ c.dJ) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q1009 := Oom.fuse_cancel _ _ _ _ _ _ q1008 (Oom.L c.J) (Int.ofNat 1) (Int.ofNat 1) rfl
                 have q1010 := Oom.fuse_both _ _ _ _ _ _ q1009 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q1011 := Oom.fuse_cancel _ _ _ _ _ _ q20 q9 (Int.ofNat 1) (Int.negSucc 0) rfl
                 have q1012 := Oom.fuse_cancel _ _ _ _ _ _ q1011 (Oom.L (2 ^ c.dJ) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q1013 := Oom.fuse_both _ _ _ _ _ _ q1012 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q1014 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dJ :))
                 have q1015 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dJ)) (Oom.dot (Int.negSucc 0) q9 Oom.dotZ)) :) q1014
                 have q1016 := Oom.fuse_pos _ _ _ _ _ _ q1013 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1015
                 have q1017 := Oom.fuse_neg _ _ _ _ _ _ q1010 rfl rfl rfl false false q1016
                 have q1018 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1006 q1017)
                 have q1019 := Oom.fuse_cancel _ _ _ _ _ _ q1011 (Oom.L c.J) (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q1020 := Oom.fuse_both _ _ _ _ _ _ q1019 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                 have q1021 := Oom.fuse_pos _ _ _ _ _ _ q1020 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1018
                 have q1022 := Oom.fuse_neg _ _ _ _ _ _ q1003 rfl rfl rfl false false q1021
                 have q1023 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q671 (Oom.dot (Int.negSucc 8) (Oom.L c.J) Oom.dotZ)))) _ q999 q1022
                 have q1024 := Oom.fuse_right _ _ _ _ _ _ q20 q9 (Int.negSucc 8) (Int.negSucc 8) rfl
                 have q1025 := Oom.fuse_cancel _ _ _ _ _ _ q1024 q671 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q1026 := Oom.fuse_both _ _ _ _ _ _ q1025 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                 have q1027 := Oom.fuse_pos _ _ _ _ _ _ q988 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q293
                 have q1028 := Oom.fuse_pos _ _ _ _ _ _ q984 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1027 q312
                 have q1029 := Oom.fuse_pos _ _ _ _ _ _ q980 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1028 q366
                 have q1030 := Oom.fuse_pos _ _ _ _ _ _ q1026 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1029 (Oom.FM.Forward.toHolds _ _ q1023)
                 have q1031 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q667 (Oom.dot (Int.negSucc 0) q13 (Oom.dot (Int.negSucc 0) q11 (Oom.dot (Int.ofNat 9) q9 q901)))))) _ q1030
                 have q1032 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q683 q998 q1031)
                 have q1033 := Oom.fuse_cancel _ _ _ _ _ _ q663 q667 (Int.negSucc 0) (Int.ofNat 1) rfl
                 have q1034 := Oom.fuse_both _ _ _ _ _ _ q1033 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q1035 := Oom.fuse_pos _ _ _ _ _ _ q1034 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1032
                 have q1036 := Oom.fuse_left _ _ _ _ _ _ q656 q667 (Int.negSucc 0) (Int.negSucc 0) rfl
                 have q1037 := Oom.fuse_cancel _ _ _ _ _ _ q1036 (Oom.L q2) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                 have q1038 := Oom.fuse_both _ _ _ _ _ _ q1037 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                 have q1039 := Oom.fuse_neg _ _ _ _ _ _ q1038 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1035
                 have q1040 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q669 q1039)
                 have q1041 := Oom.fuse_pos _ _ _ _ _ _ q665 rfl rfl rfl true _ Oom.miss_zero q1040
                 have q1042 := Oom.fuse_neg _ _ _ _ _ _ q659 rfl rfl rfl true true q1041
                 have q1046 := fun (q1 : Nat.lt q2 (budget c)) => have q651 := (fun (q649 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q17 (Oom.dot (Int.negSucc 0) (Oom.L q2) Oom.dotZ)))) => And.left
                   (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q17 _ _ rfl) q649) :); have q1043 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q651 q1042) :);
                   have q1044 := (Oom.fuse_pos _ _ _ _ _ _ q633 rfl rfl rfl false _ q648 q1043 :); (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q17 (Oom.dot (Int.ofNat 1) q15 Oom.dotZ)))) _
                                                                                                      (Oom.Laws.L_leRow _ _ q3) q626 q1044 :)
                 exact Nat.le_of_not_gt q1046)
    plan := fun b => let z := dec short b; emit z
    gates := by unfold emit; (suffices q0 : OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 2) ^ OfNat.ofNat (nat_lit 24) * (OfNat.ofNat (nat_lit 1) + budget c) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat
                                (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + budget c + (OfNat.ofNat (nat_lit 0) + ((tally fun (i : Fin (Nat.card I)) => OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat
                                (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 4) * width (Option (Scale.Roster c (Nat.card I)))) + OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 4) * width (Option (Scale.Roster c
                                (Nat.card I)))) ≤ Scale.taskCost c from (by
                                 set_option backward.isDefEq.respectTransparency false in
                                 rename_i qi1 _ qi2 qi3 qi4
                                 have q1 := @instFinitePinOption _ _ (Scale.Roster.bus_pin c (Nat.card I))
                                 have q4 := fun (q2 : { s // Option.isSome ((fun s => dec short s) s) = true }) => @Subtype.property (Bits (budget c)) (fun s => Option.isSome ((fun s => dec short s) s) = true) q2
                                 have q5 := @Cost.last (Bits (budget c)) (Option A) instBusOption (Deck.own (Bits (budget c))) (fun s => dec short s)
                                 have q6 := @Cost.pull_zero _ ({ s // Option.isSome ((fun s => dec short s) s) = true }) _ _ _ _ q5 Subtype.val
                                 have q7 := @Finite.of_fintype (Fin (Nat.card I)) (Fin.fintype (Nat.card I))
                                 have q9 := @Finite.of_fintype I qi1
                                 have q10 := @Subtype.property (Bits (budget c)) (fun s => Option.isSome ((fun s => dec short s) s) = true)
                                 have q11 := @Cost.last ({ s // Option.isSome ((fun s => dec short s) s) = true }) (Order c I) instBusProd (Deck.pull (Deck.add (Deck.own (Bits (budget c))) fun s => dec short s) Subtype.val) (fun s => order
                                   (Option.get ((fun s => dec short s) s.val) (q10 s)))
                                 have q13 := fun (q8 : Fin (Nat.card I)) => Cost.eval (Cost.snd (Cost.snd q11)) (DFunLike.coe (Equiv.symm (Finite.equivFin I)) q8)
                                 have q14 := Cost.pair (@Cost.lam _ _ _ q7 _ _ _ _ q13) (@Cost.fst _ _ _ _ _ _ _ _ q11)
                                 have q15 := Cost.map q14 (Scale.Roster.bus_mk c (Nat.card I))
                                 have q16 := @Gates.someOpt (Scale.Roster c (Nat.card I)) (Scale.Roster.bus c (Nat.card I))
                                 have q17 := @Cost.map ({ s // Option.isSome ((fun s => dec short s) s) = true }) ((((tally fun (i : Fin (Nat.card I)) => OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)) : ℕ) :)
                                   ((0 : ℕ) :) (Scale.Roster c (Nat.card I)) (Option (Scale.Roster c (Nat.card I))) _ _ (((Deck.add (Deck.pull (Deck.add (Deck.own (Bits (budget c))) fun s => dec short s) Subtype.val) fun s => order
                                   (Option.get ((fun s => dec short s) s.val) (q10 s))) : (Deck { s // Option.isSome ((fun s => dec short s) s) = true })) :) (((fun s => list ((fun s => order (Option.get ((fun s => dec short s) s.val)
                                   (q10 s))) s)) : ({ s // Option.isSome ((fun s => dec short s) s) = true } → Scale.Roster c (Nat.card I))) :) ((some : (Scale.Roster c (Nat.card I) → Option (Scale.Roster c (Nat.card I)))) :) q15 q16
                                 have q18 := @Cost.const ({ s // Option.isSome ((fun s => dec short s) s) = true }) (Option (Scale.Roster c (Nat.card I))) instBusOption (Deck.add (Deck.pull (Deck.add (Deck.own (Bits (budget c))) fun s =>
                                   dec short s) Subtype.val) fun s => order (Option.get ((fun s => dec short s) s.val) (q10 s))) none
                                 have q19 := @Cost.itePin _ _ _ _ _ _ _ _ _ _ _ q1 (Cost.fst (Cost.snd q11)) q17 q18
                                 have q20 := Cost.map (Cost.get q4 q6) gates
                                 have q21 := @Cost.bind ({ s // Option.isSome ((fun s => dec short s) s) = true }) (((0 + budget c) : ℕ) :) (((OfNat.ofNat (nat_lit 0) + ((tally fun (i : Fin (Nat.card I)) => OfNat.ofNat
                                   (nat_lit 0)) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 4) * width (Option (Scale.Roster c (Nat.card I)))) : ℕ) :)
                                   (Order c I) (Option (Scale.Roster c (Nat.card I))) _ _ (((Deck.pull (Deck.add (Deck.own (Bits (budget c))) fun s =>
                                   dec short s) Subtype.val) : (Deck { s // Option.isSome ((fun s => dec short s) s) = true })) :) (((fun s => order (Option.get ((fun s => dec short s) s.val)
                                   (q10 s))) : ({ s // Option.isSome ((fun s => dec short s) s) = true } → Order c I)) :) (((fun s => output ((fun s => order (Option.get ((fun s => dec short s) s.val)
                                   (q10 s))) s)) : ({ s // Option.isSome ((fun s => dec short s) s) = true } → Option (Scale.Roster c (Nat.card I)))) :) q20 q19
                                 have q22 := @Cost.ditePin _ _ _ _ (OfNat.ofNat (nat_lit 0) + budget c + (OfNat.ofNat (nat_lit 0) + ((tally fun (i : Fin (Nat.card I)) => OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat
                                   (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 4) * width (Option (Scale.Roster c (Nat.card I))))) 0 _ _ _ q1 (fun s h => let a := order (Option.get ((fun s =>
                                   dec short s) s) h); output a) (fun s h => none) (@Cost.map _ _ _ Bool Prop _ _ _ _ _ (@Cost.map _ _ _ _ Bool _ _ _ _ _ (@Cost.last _ _ _ _ _) (@Gates.isSome A _)) Gates.true_eq) q21 (@Cost.const _ _ _ _ _)
                                 have q23 := Cost.bind (@Cost.map _ _ _ _ _ _ _ _ _ _ (@Cost.own _ _) (@Gates.dec_bound _ A _ qi3 short qi4)) q22
                                 exact Cost.le q23 q0)); (set_option backward.isDefEq.respectTransparency false in
                                                          let q2 := Scale.taskCost c
                                                          let q3 := budget c
                                                          let q4 := 2 ^ 24 * (1 + q3)
                                                          let q5 := 0 + q4
                                                          have q6 := @Finite.of_fintype (Fin (Nat.card I)) (Fin.fintype (Nat.card I))
                                                          let q7 := (tally fun (i : Fin (Nat.card I)) => OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 0)
                                                          let q8 := q7 + 0
                                                          let q9 := q8 + 0
                                                          let q10 := q9 + 0
                                                          let q11 := 0 + q10
                                                          let q12 := width (Option (Scale.Roster c (Nat.card I)))
                                                          let q13 := 4 * q12
                                                          let q14 := q11 + q13
                                                          let q15 := 0 + q3 + q14
                                                          let q16 := q15 + 0
                                                          let q17 := 0 + 0 + 0 + q16
                                                          let q18 := q17 + q13
                                                          let q19 := q5 + q18
                                                          have q20 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q19))
                                                          have q21 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                          let q22 := Oom.V c.S
                                                          have q23 := Oom.fuse_right _ _ _ _ _ _ q21 q22 (Int.negSucc 3) (Int.ofNat 4) rfl
                                                          let q24 := Oom.V c.dp
                                                          have q25 := Oom.fuse_right _ _ _ _ _ _ q23 q24 (Int.ofNat 2000020128) (Int.negSucc 2000020127) rfl
                                                          let q26 := Oom.V c.dJ
                                                          have q27 := Oom.fuse_right _ _ _ _ _ _ q25 q26 (Int.negSucc 9) (Int.ofNat 10) rfl
                                                          let q28 := Oom.V c.dT
                                                          have q29 := Oom.fuse_right _ _ _ _ _ _ q27 q28 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          let q30 := Oom.V c.h
                                                          have q31 := Oom.fuse_right _ _ _ _ _ _ q29 q30 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          let q32 := Oom.L q5
                                                          have q33 := Oom.fuse_left _ _ _ _ _ _ q31 q32 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          let q34 := Oom.L q19
                                                          have q35 := Oom.fuse_cancel _ _ _ _ _ _ q33 q34 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q36 := Oom.fuse_both _ _ _ _ _ _ q35 Oom.dotU (Int.ofNat 1) (Int.ofNat 12) (Int.negSucc 10) rfl
                                                          have q37 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2)
                                                          have q38 := Oom.fuse_cancel _ _ _ _ _ _ q37 q22 (Int.ofNat 4) (Int.negSucc 3) rfl
                                                          have q39 := Oom.fuse_both _ _ _ _ _ _ q38 q24 (Int.negSucc 2000020127) (Int.ofNat 2000010000) (Int.negSucc 5063) rfl
                                                          have q40 := Oom.fuse_cancel _ _ _ _ _ _ q39 q26 (Int.ofNat 10) (Int.negSucc 9) rfl
                                                          have q41 := Oom.fuse_cancel _ _ _ _ _ _ q40 q28 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q42 := Oom.fuse_cancel _ _ _ _ _ _ q41 q30 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q43 := Oom.fuse_cancel _ _ _ _ _ _ q42 q32 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q44 := Oom.fuse_both _ _ _ _ _ _ q43 Oom.dotU (Int.negSucc 10) (Int.ofNat 25) (Int.ofNat 7) rfl
                                                          have q45 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 5064) (Int.ofNat 1)
                                                          have q46 := Oom.fuse_right _ _ _ _ _ _ q45 q22 (Int.negSucc 999999999999999999) (Int.negSucc 5063999999999999999999) rfl
                                                          have q47 := Oom.fuse_cancel _ _ _ _ _ _ q46 q24 (Int.negSucc 5063) (Int.ofNat 1) rfl
                                                          have q48 := Oom.fuse_both _ _ _ _ _ _ q47 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) (@Eq.refl ℤ (Int.ofNat 7))
                                                          have q49 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 5064000000000000000000) (Int.ofNat 1)
                                                          let q50 := Oom.V c.dS
                                                          have q51 := Oom.fuse_right _ _ _ _ _ _ q49 q50 (Int.negSucc 999999999999999999) (Int.negSucc 5063999999999999999999999999999999999999) rfl
                                                          have q52 := Oom.fuse_cancel _ _ _ _ _ _ q51 q22 (Int.negSucc 5063999999999999999999) (Int.ofNat 1) rfl
                                                          have q53 := Oom.fuse_both _ _ _ _ _ _ q52 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) (@Eq.refl ℤ (Int.ofNat 7))
                                                          have q54 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 5064000000000000000000000000000000000000) (Int.ofNat 1)
                                                          have q55 := Oom.fuse_right _ _ _ _ _ _ q54 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 5063999999999999999999999999999999999999999999999999999999) rfl
                                                          have q56 := Oom.fuse_cancel _ _ _ _ _ _ q55 q50 (Int.negSucc 5063999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q57 := Oom.fuse_both _ _ _ _ _ _ q56 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) (@Eq.refl ℤ (Int.ofNat 7))
                                                          let q58 := Oom.V c.M
                                                          have q59 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 5064000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                                                          have q60 := @Eq.refl ℤ (Int.negSucc 5063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                          have q61 := Oom.fuse_right _ _ _ _ _ _ q59 q58 (Int.negSucc 999999999999999999999999999999999999)
                                                            (Int.negSucc 5063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q60
                                                          have q62 := Oom.fuse_cancel _ _ _ _ _ _ q61 (Oom.V c.R) (Int.negSucc 5063999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q63 := Oom.fuse_both _ _ _ _ _ _ q62 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) (@Eq.refl ℤ (Int.ofNat 7))
                                                          have q66 := fun (q64 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q58 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) =>
                                                            Oom.Laws.V_le _ _ (Scale.M_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q58 _ _ rfl) q64)
                                                          have q67 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                                                          have q68 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q67)
                                                          have q69 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                          have q70 := Oom.fuse_cancel _ _ _ _ _ _ q69 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q71 := Oom.fuse_both _ _ _ _ _ _ q70 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                                          have q72 := Oom.fuse_pos _ _ _ _ _ _ q71 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q68
                                                          have q73 := Oom.fuse_left _ _ _ _ _ _ q21 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q74 := Oom.fuse_cancel _ _ _ _ _ _ q73 q58 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q75 := Oom.fuse_both _ _ _ _ _ _ q74 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
                                                          have q76 := Oom.fuse_neg _ _ _ _ _ _ q75 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q72
                                                          have q77 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q66 q76)
                                                          have q78 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 5064000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                            (Int.ofNat 5063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993)
                                                          have q79 := Oom.fuse_cancel _ _ _ _ _ _ q78 q58 (Int.negSucc 5063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ
                                                            (Int.ofNat 0))
                                                          have q80 := @Eq.refl ℤ (Int.negSucc 5063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999992)
                                                          have q81 := Oom.fuse_both _ _ _ _ _ _ q79 Oom.dotU (Int.ofNat 7) (Int.negSucc 999999999999999999) (Int.negSucc 0) q80
                                                          have q82 := Oom.fuse_pos _ _ _ _ _ _ q81 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q77
                                                          let q84 := Oom.V (shield 1000000000000000000 * c.R0)
                                                          have q86 := fun (q83 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) q84 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                            (Scale.R_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q84 _ _ _ rfl) q83)
                                                          have q87 := Oom.fuse_right _ _ _ _ _ _ q21 q58 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                                                          have q88 := Oom.fuse_left _ _ _ _ _ _ q87 q84 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q89 := Oom.fuse_cancel _ _ _ _ _ _ q88 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q90 := Oom.fuse_both _ _ _ _ _ _ q89 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q91 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                                                          have q92 := Oom.fuse_right _ _ _ _ _ _ q91 q58 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                          have q93 := Oom.fuse_left _ _ _ _ _ _ q92 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                          have q94 := Oom.fuse_cancel _ _ _ _ _ _ q93 q84 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q95 := Oom.fuse_both _ _ _ _ _ _ q94 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q98 := fun (q96 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) (Oom.V
                                                            (shield 1000000000000000000 * c.M)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R0_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q96)
                                                          have q99 := Oom.fuse_right _ _ _ _ _ _ q21 q58 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                          have q100 := Oom.fuse_left _ _ _ _ _ _ q99 (Oom.V (shield 1000000000000000000 * c.M)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q101 := Oom.fuse_cancel _ _ _ _ _ _ q100 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q102 := Oom.fuse_both _ _ _ _ _ _ q101 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q103 := Oom.fuse_cancel _ _ _ _ _ _ q69 q58 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                                          have q104 := Oom.fuse_cancel _ _ _ _ _ _ q103 (Oom.V (shield 1000000000000000000 * c.M)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q105 := Oom.fuse_both _ _ _ _ _ _ q104 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q106 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.M)) (Oom.dot
                                                            (Int.negSucc 999999999999999999) q58 Oom.dotZ))) (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                                          have q107 := Oom.fuse_pos _ _ _ _ _ _ q105 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q106
                                                          have q108 := Oom.fuse_neg _ _ _ _ _ _ q102 rfl rfl rfl false false q107
                                                          have q109 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q98 q108)
                                                          have q110 := Oom.fuse_cancel _ _ _ _ _ _ q103 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q111 := Oom.fuse_both _ _ _ _ _ _ q110 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q112 := Oom.fuse_pos _ _ _ _ _ _ q111 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q109
                                                          have q113 := Oom.fuse_neg _ _ _ _ _ _ q95 rfl rfl rfl false false q112
                                                          have q114 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q84 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R0) Oom.dotZ)))) _
                                                            (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q113
                                                          have q115 := Oom.fuse_cancel _ _ _ _ _ _ q69 q58 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
                                                          have q116 := Oom.fuse_cancel _ _ _ _ _ _ q115 q84 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q117 := Oom.fuse_both _ _ _ _ _ _ q116 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q118 := Oom.fuse_pos _ _ _ _ _ _ q117 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q114)
                                                          have q119 := Oom.fuse_neg _ _ _ _ _ _ q90 rfl rfl rfl false false q118
                                                          have q120 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q86 q119)
                                                          have q121 := Oom.fuse_pos _ _ _ _ _ _ q63 rfl rfl rfl true _ q82 q120
                                                          have q124 := fun (q122 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q50 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.R)) Oom.dotZ)))) =>
                                                            Oom.Laws.V_le _ _ (Scale.dS_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q50 _ _ rfl) q122)
                                                          have q125 := Oom.fuse_right _ _ _ _ _ _ q21 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                          have q126 := Oom.fuse_left _ _ _ _ _ _ q125 (Oom.V (shield 1000000000000000000 * c.R)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q127 := Oom.fuse_cancel _ _ _ _ _ _ q126 q50 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q128 := Oom.fuse_both _ _ _ _ _ _ q127 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q129 := Oom.fuse_cancel _ _ _ _ _ _ q69 (Oom.V c.R) (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                                          have q130 := Oom.fuse_cancel _ _ _ _ _ _ q129 (Oom.V (shield 1000000000000000000 * c.R)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q131 := Oom.fuse_both _ _ _ _ _ _ q130 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q132 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.R)) (Oom.dot (Int.negSucc 999999999999999999)
                                                            (Oom.V c.R) Oom.dotZ))) (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                                          have q133 := Oom.fuse_pos _ _ _ _ _ _ q131 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q132
                                                          have q134 := Oom.fuse_neg _ _ _ _ _ _ q128 rfl rfl rfl false false q133
                                                          have q135 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q124 q134)
                                                          have q136 := Oom.fuse_pos _ _ _ _ _ _ q57 rfl rfl rfl true _ q121 q135
                                                          have q139 := fun (q137 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q22 (Oom.dot (Int.negSucc 0) (Oom.V
                                                            (shield 1000000000000000000 * c.dS)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.S_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q22 _ _ rfl) q137)
                                                          have q140 := Oom.fuse_right _ _ _ _ _ _ q21 q50 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                          have q141 := Oom.fuse_left _ _ _ _ _ _ q140 (Oom.V (shield 1000000000000000000 * c.dS)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q142 := Oom.fuse_cancel _ _ _ _ _ _ q141 q22 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q143 := Oom.fuse_both _ _ _ _ _ _ q142 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q144 := Oom.fuse_cancel _ _ _ _ _ _ q69 q50 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                                          have q145 := Oom.fuse_cancel _ _ _ _ _ _ q144 (Oom.V (shield 1000000000000000000 * c.dS)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q146 := Oom.fuse_both _ _ _ _ _ _ q145 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q147 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.dS)) (Oom.dot
                                                            (Int.negSucc 999999999999999999) q50 Oom.dotZ))) (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                                          have q148 := Oom.fuse_pos _ _ _ _ _ _ q146 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q147
                                                          have q149 := Oom.fuse_neg _ _ _ _ _ _ q143 rfl rfl rfl false false q148
                                                          have q150 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q139 q149)
                                                          have q151 := Oom.fuse_pos _ _ _ _ _ _ q53 rfl rfl rfl true _ q136 q150
                                                          have q154 := fun (q152 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q24 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.S)) Oom.dotZ)))) =>
                                                            Oom.Laws.V_le _ _ (Scale.dp_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q24 _ _ rfl) q152)
                                                          have q155 := Oom.fuse_right _ _ _ _ _ _ q21 q22 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                          have q156 := Oom.fuse_left _ _ _ _ _ _ q155 (Oom.V (shield 1000000000000000000 * c.S)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q157 := Oom.fuse_cancel _ _ _ _ _ _ q156 q24 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q158 := Oom.fuse_both _ _ _ _ _ _ q157 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q159 := Oom.fuse_cancel _ _ _ _ _ _ q69 q22 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                                          have q160 := Oom.fuse_cancel _ _ _ _ _ _ q159 (Oom.V (shield 1000000000000000000 * c.S)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q161 := Oom.fuse_both _ _ _ _ _ _ q160 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q162 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.S)) (Oom.dot
                                                            (Int.negSucc 999999999999999999) q22 Oom.dotZ))) (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                                          have q163 := Oom.fuse_pos _ _ _ _ _ _ q161 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q162
                                                          have q164 := Oom.fuse_neg _ _ _ _ _ _ q158 rfl rfl rfl false false q163
                                                          have q165 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q154 q164)
                                                          have q166 := Oom.fuse_pos _ _ _ _ _ _ q48 rfl rfl rfl true _ q151 q165
                                                          have q167 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q5))
                                                          have q168 := Oom.fuse_right _ _ _ _ _ _ q23 q24 (Int.ofNat 2000010000) (Int.negSucc 2000009999) rfl
                                                          have q169 := Oom.fuse_right _ _ _ _ _ _ q168 q26 (Int.negSucc 9) (Int.ofNat 10) rfl
                                                          have q170 := Oom.fuse_right _ _ _ _ _ _ q169 q28 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q171 := Oom.fuse_right _ _ _ _ _ _ q170 q30 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          let q172 := Oom.L q4
                                                          have q173 := Oom.fuse_left _ _ _ _ _ _ q171 q172 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q174 := Oom.fuse_cancel _ _ _ _ _ _ q173 q32 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q175 := Oom.fuse_both _ _ _ _ _ _ q174 Oom.dotU (Int.ofNat 0) (Int.ofNat 25) (Int.negSucc 24) rfl
                                                          have q176 := Oom.fuse_cancel _ _ _ _ _ _ q69 q22 (Int.ofNat 4) (Int.negSucc 3) rfl
                                                          have q177 := Oom.fuse_cancel _ _ _ _ _ _ q176 q24 (Int.negSucc 2000009999) (Int.ofNat 2000010000) rfl
                                                          have q178 := Oom.fuse_cancel _ _ _ _ _ _ q177 q26 (Int.ofNat 10) (Int.negSucc 9) rfl
                                                          have q179 := Oom.fuse_cancel _ _ _ _ _ _ q178 q28 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q180 := Oom.fuse_cancel _ _ _ _ _ _ q179 q30 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q181 := Oom.fuse_cancel _ _ _ _ _ _ q180 q172 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q182 := Oom.fuse_both _ _ _ _ _ _ q181 Oom.dotU (Int.negSucc 24) (Int.ofNat 25) (Int.ofNat 0) rfl
                                                          let q184 := Oom.L (1 + q3)
                                                          have q187 := fun (q183 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q172 (Oom.dot (Int.ofNat 1) q184 (Oom.dot (Int.ofNat 1) (Oom.L
                                                            (2 ^ 24)) Oom.dotZ)))) :)) (q185 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q172 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _
                                                            (@Eq.refl ℕ q4)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q172 _ _ _ (@Oom.Order.step _ _ _ q184 _ _ rfl) rfl) q183) q185
                                                          have q188 := Oom.fuse_left _ _ _ _ _ _ q171 (Oom.L (2 ^ 24) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q189 := Oom.fuse_left _ _ _ _ _ _ q188 q184 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                          have q190 := Oom.fuse_cancel _ _ _ _ _ _ q189 q172 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q191 := Oom.fuse_both _ _ _ _ _ _ q190 Oom.dotU (Int.ofNat 0) (Int.ofNat 25) (Int.negSucc 24) (@Eq.refl ℤ (Int.negSucc 24))
                                                          have q192 := Oom.fuse_cancel _ _ _ _ _ _ q69 (Oom.V 24) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q193 := Oom.fuse_both _ _ _ _ _ _ q192 Oom.dotU (Int.negSucc 23) (Int.ofNat 24) (Int.ofNat 0) rfl
                                                          have q194 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 24) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V 24) Oom.dotZ)) (And.left (Oom.Laws.V_num _ _ (@Eq.refl ℕ 24)))
                                                          have q195 := Oom.fuse_pos _ _ _ _ _ _ q193 rfl rfl rfl true _ Oom.miss_zero q194
                                                          have q196 := Oom.fuse_left _ _ _ _ _ _ q21 (Oom.V 24) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q197 := Oom.fuse_cancel _ _ _ _ _ _ q196 (Oom.L (2 ^ 24) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q198 := Oom.fuse_both _ _ _ _ _ _ q197 Oom.dotU (Int.ofNat 0) (Int.ofNat 24) (Int.negSucc 23) rfl
                                                          have q199 := Oom.fuse_neg _ _ _ _ _ _ q198 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q195
                                                          have q200 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 24)) (Oom.dot (Int.ofNat 1) (Oom.V 24) Oom.dotZ))) :) _
                                                            (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ 24 :))) q199
                                                          have q201 := Oom.fuse_cancel _ _ _ _ _ _ q69 (Oom.L (2 ^ 24) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q202 := Oom.fuse_both _ _ _ _ _ _ q201 Oom.dotU (Int.negSucc 23) (Int.ofNat 24) (Int.ofNat 0) rfl
                                                          have q203 := Oom.fuse_pos _ _ _ _ _ _ q202 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q200)
                                                          have q204 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (1 + q3)))
                                                          have q205 := Oom.fuse_left _ _ _ _ _ _ q69 q22 (Int.ofNat 4) (Int.ofNat 4) rfl
                                                          have q206 := Oom.fuse_left _ _ _ _ _ _ q205 q24 (Int.negSucc 2000009999) (Int.negSucc 2000009999) rfl
                                                          have q207 := Oom.fuse_left _ _ _ _ _ _ q206 q26 (Int.ofNat 10) (Int.ofNat 10) rfl
                                                          have q208 := Oom.fuse_left _ _ _ _ _ _ q207 q28 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q209 := Oom.fuse_left _ _ _ _ _ _ q208 q30 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q210 := Oom.fuse_cancel _ _ _ _ _ _ q209 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q211 := Oom.fuse_both _ _ _ _ _ _ q210 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q212 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001) (Int.ofNat 2)
                                                          have q213 := Oom.fuse_left _ _ _ _ _ _ q212 q22 (Int.ofNat 4) (Int.ofNat 2) rfl
                                                          have q214 := Oom.fuse_left _ _ _ _ _ _ q213 q24 (Int.negSucc 2000009999) (Int.negSucc 1000004999) rfl
                                                          have q215 := Oom.fuse_both _ _ _ _ _ _ q214 q26 (Int.ofNat 10) (Int.negSucc 999999999999999999) (Int.negSucc 500000000000000000499999999999999994) rfl
                                                          have q216 := Oom.fuse_cancel _ _ _ _ _ _ q215 q28 (Int.negSucc 1000000000000000000) (Int.ofNat 1) rfl
                                                          have q217 := Oom.fuse_both _ _ _ _ _ _ q216 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q218 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 500000000000000000499999999999999995) (Int.ofNat 2)
                                                          have q219 := Oom.fuse_left _ _ _ _ _ _ q218 q22 (Int.ofNat 2) (Int.ofNat 1) rfl
                                                          have q220 := Oom.fuse_both _ _ _ _ _ _ q219 q24 (Int.negSucc 1000004999) (Int.negSucc 999999999999999999) (Int.negSucc 250000000000000000249999999999999997500000000500002499) rfl
                                                          have q221 := Oom.fuse_cancel _ _ _ _ _ _ q220 q26 (Int.negSucc 500000000000000000499999999999999994) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q222 := Oom.fuse_both _ _ _ _ _ _ q221 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q223 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 250000000000000000249999999999999997500000000500002500)
                                                            (Int.ofNat 250000000000000000249999999999999997500000000500002499999999999999999999)
                                                          have q224 := @Eq.refl ℤ (Int.negSucc 250000000000000000249999999999999997500000000500002499999999999999999998)
                                                          have q225 := Oom.fuse_both _ _ _ _ _ _ q223 q22 (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 0) q224
                                                          have q226 := Oom.fuse_cancel _ _ _ _ _ _ q225 q24 (Int.negSucc 250000000000000000249999999999999997500000000500002499) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q227 := Oom.fuse_both _ _ _ _ _ _ q226 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q228 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000)
                                                          have q229 := Oom.fuse_right _ _ _ _ _ _ q228 q50 (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                          have q230 := Oom.fuse_cancel _ _ _ _ _ _ q229 q22 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q231 := Oom.fuse_both _ _ _ _ _ _ q230 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q232 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000)
                                                          have q233 := Oom.fuse_right _ _ _ _ _ _ q232 q58 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 0) rfl
                                                          have q234 := Oom.fuse_cancel _ _ _ _ _ _ q233 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q235 := Oom.fuse_both _ _ _ _ _ _ q234 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q236 := Oom.fuse_pos _ _ _ _ _ _ q235 rfl rfl rfl true _ (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q228 q58 _ _ (@Eq.refl ℤ
                                                            (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg true (Int.negSucc 0) rfl) q77) q120
                                                          have q237 := Oom.fuse_right _ _ _ _ _ _ q228 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                          have q238 := Oom.fuse_cancel _ _ _ _ _ _ q237 q50 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q239 := Oom.fuse_both _ _ _ _ _ _ q238 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q240 := Oom.fuse_pos _ _ _ _ _ _ q239 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q236 q135
                                                          have q241 := Oom.fuse_pos _ _ _ _ _ _ q231 rfl rfl rfl true _ q240 q150
                                                          have q242 := Oom.fuse_pos _ _ _ _ _ _ q227 rfl rfl rfl true _ q241 q165
                                                          have q245 := fun (q243 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q26 (Oom.dot (Int.negSucc 0) (Oom.V
                                                            (shield 1000000000000000000 * c.dp)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dJ_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q26 _ _ rfl) q243)
                                                          have q246 := Oom.fuse_right _ _ _ _ _ _ q21 q24 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                          have q247 := Oom.fuse_left _ _ _ _ _ _ q246 (Oom.V (shield 1000000000000000000 * c.dp)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q248 := Oom.fuse_cancel _ _ _ _ _ _ q247 q26 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q249 := Oom.fuse_both _ _ _ _ _ _ q248 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q250 := Oom.fuse_cancel _ _ _ _ _ _ q69 q24 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                                          have q251 := Oom.fuse_cancel _ _ _ _ _ _ q250 (Oom.V (shield 1000000000000000000 * c.dp)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q252 := Oom.fuse_both _ _ _ _ _ _ q251 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q253 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.dp)) (Oom.dot
                                                            (Int.negSucc 999999999999999999) q24 Oom.dotZ))) (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                                          have q254 := Oom.fuse_pos _ _ _ _ _ _ q252 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q253
                                                          have q255 := Oom.fuse_neg _ _ _ _ _ _ q249 rfl rfl rfl false false q254
                                                          have q256 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q245 q255)
                                                          have q257 := Oom.fuse_pos _ _ _ _ _ _ q222 rfl rfl rfl true _ q242 q256
                                                          have q260 := fun (q258 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q28 (Oom.dot (Int.negSucc 0) (Oom.V
                                                            (shield 1000000000000000000 * c.dJ)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dT_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q28 _ _ rfl) q258)
                                                          have q261 := Oom.fuse_right _ _ _ _ _ _ q21 q26 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                          have q262 := Oom.fuse_left _ _ _ _ _ _ q261 (Oom.V (shield 1000000000000000000 * c.dJ)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q263 := Oom.fuse_cancel _ _ _ _ _ _ q262 q28 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q264 := Oom.fuse_both _ _ _ _ _ _ q263 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q265 := Oom.fuse_cancel _ _ _ _ _ _ q69 q26 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                                          have q266 := Oom.fuse_cancel _ _ _ _ _ _ q265 (Oom.V (shield 1000000000000000000 * c.dJ)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q267 := Oom.fuse_both _ _ _ _ _ _ q266 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q268 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.dJ)) (Oom.dot
                                                            (Int.negSucc 999999999999999999) q26 Oom.dotZ))) (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                                          have q269 := Oom.fuse_pos _ _ _ _ _ _ q267 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q268
                                                          have q270 := Oom.fuse_neg _ _ _ _ _ _ q264 rfl rfl rfl false false q269
                                                          have q271 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q260 q270)
                                                          have q272 := Oom.fuse_pos _ _ _ _ _ _ q217 rfl rfl rfl true _ q257 q271
                                                          have q275 := fun (q273 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q30 (Oom.dot (Int.negSucc 0) (Oom.V
                                                            (shield 1000000000000000000 * c.dT)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.h_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q30 _ _ rfl) q273)
                                                          have q276 := Oom.fuse_right _ _ _ _ _ _ q21 q28 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                          have q277 := Oom.fuse_left _ _ _ _ _ _ q276 (Oom.V (shield 1000000000000000000 * c.dT)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q278 := Oom.fuse_cancel _ _ _ _ _ _ q277 q30 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q279 := Oom.fuse_both _ _ _ _ _ _ q278 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q280 := Oom.fuse_cancel _ _ _ _ _ _ q69 q28 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                                          have q281 := Oom.fuse_cancel _ _ _ _ _ _ q280 (Oom.V (shield 1000000000000000000 * c.dT)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q282 := Oom.fuse_both _ _ _ _ _ _ q281 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q283 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.dT)) (Oom.dot
                                                            (Int.negSucc 999999999999999999) q28 Oom.dotZ))) (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                                          have q284 := Oom.fuse_pos _ _ _ _ _ _ q282 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q283
                                                          have q285 := Oom.fuse_neg _ _ _ _ _ _ q279 rfl rfl rfl false false q284
                                                          have q286 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q275 q285)
                                                          have q287 := Oom.fuse_both _ _ _ _ _ _ q207 q28 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000) rfl
                                                          have q288 := Oom.fuse_cancel _ _ _ _ _ _ q287 q30 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q289 := Oom.fuse_both _ _ _ _ _ _ q288 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q290 := Oom.fuse_pos _ _ _ _ _ _ q289 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q272 q286
                                                          have q291 := Oom.fuse_pos _ _ _ _ _ _ q211 rfl rfl rfl true _ q290 (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 1 rfl 0 (@Eq.refl Bool true)))
                                                          have q292 := Oom.fuse_left _ _ _ _ _ _ q171 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q293 := Oom.fuse_cancel _ _ _ _ _ _ q292 q184 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q294 := Oom.fuse_both _ _ _ _ _ _ q293 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q295 := Oom.fuse_neg _ _ _ _ _ _ q294 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q291
                                                          have q296 := Oom.eq_le q3 _ (@Eq.refl ℕ (toll c (shield 2000000000)))
                                                          let q298 := 2 ^ (shield 2000000000 * c.dp)
                                                          let q299 := Oom.L (c.E / c.H * q298)
                                                          let q300 := Oom.L q298
                                                          let q301 := Oom.L (c.E / c.H)
                                                          have q304 := fun (q297 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q299 (Oom.dot (Int.ofNat 1) q300 (Oom.dot (Int.ofNat 1) q301 Oom.dotZ)))))
                                                            (q302 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q299 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ q298 _ rfl) (@Oom.Order.restore _ _ _ _
                                                            (@Oom.Order.ins _ q299 _ _ _ (@Oom.Order.step _ _ q301 q300 _ _ rfl) rfl) q297) q302
                                                          have q305 := Oom.fuse_left _ _ _ _ _ _ q171 q301 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q306 := Oom.fuse_left _ _ _ _ _ _ q305 q300 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                          have q307 := Oom.fuse_cancel _ _ _ _ _ _ q306 q299 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q308 := Oom.fuse_both _ _ _ _ _ _ q307 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q309 := Oom.fuse_both _ _ _ _ _ _ q205 q24 (Int.negSucc 2000009999) (Int.ofNat 2000000000) (Int.negSucc 9999) rfl
                                                          have q310 := Oom.fuse_left _ _ _ _ _ _ q309 q26 (Int.ofNat 10) (Int.ofNat 10) rfl
                                                          have q311 := Oom.fuse_left _ _ _ _ _ _ q310 q28 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q312 := Oom.fuse_left _ _ _ _ _ _ q311 q30 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q313 := Oom.fuse_left _ _ _ _ _ _ q312 q301 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q314 := Oom.fuse_cancel _ _ _ _ _ _ q313 q300 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q315 := Oom.fuse_both _ _ _ _ _ _ q314 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q316 := Oom.fuse_cancel _ _ _ _ _ _ q176 q24 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                                                          have q317 := Oom.fuse_cancel _ _ _ _ _ _ q316 q26 (Int.ofNat 10) (Int.negSucc 9) rfl
                                                          have q318 := Oom.fuse_cancel _ _ _ _ _ _ q317 q28 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q319 := Oom.fuse_cancel _ _ _ _ _ _ q318 q30 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q320 := Oom.fuse_cancel _ _ _ _ _ _ q319 q301 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q321 := Oom.fuse_both _ _ _ _ _ _ q320 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          let q323 := Oom.L c.E
                                                          have q326 := fun (q322 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q301 (Oom.dot (Int.negSucc 0) (Oom.L c.H) (Oom.dot (Int.ofNat 1) q323 Oom.dotZ)))))
                                                            (q324 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q301 Oom.dotZ))) => And.left (Oom.Laws.L_div_up _ _ _ (@Eq.refl ℕ (c.E / c.H)))
                                                            (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q301 _ _ _ (@Oom.Order.step _ _ q323 _ _ _ rfl) rfl) q322) q324
                                                          have q327 := Oom.fuse_right _ _ _ _ _ _ q23 q24 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                                                          have q328 := Oom.fuse_right _ _ _ _ _ _ q327 q26 (Int.negSucc 9) (Int.ofNat 10) rfl
                                                          have q329 := Oom.fuse_right _ _ _ _ _ _ q328 q28 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q330 := Oom.fuse_right _ _ _ _ _ _ q329 q30 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q331 := Oom.fuse_left _ _ _ _ _ _ q330 q323 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q332 := Oom.fuse_left _ _ _ _ _ _ q331 (Oom.L c.H) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q333 := Oom.fuse_cancel _ _ _ _ _ _ q332 q301 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q334 := Oom.fuse_both _ _ _ _ _ _ q333 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q335 := Oom.fuse_left _ _ _ _ _ _ q205 q24 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                                          have q336 := Oom.fuse_cancel _ _ _ _ _ _ q335 q26 (Int.ofNat 10) (Int.negSucc 9) rfl
                                                          have q337 := Oom.fuse_left _ _ _ _ _ _ q336 q28 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q338 := Oom.fuse_left _ _ _ _ _ _ q337 q30 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q339 := Oom.fuse_left _ _ _ _ _ _ q338 q323 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q340 := Oom.fuse_cancel _ _ _ _ _ _ q339 (Oom.L c.H) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q341 := Oom.fuse_both _ _ _ _ _ _ q340 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q342 := Oom.fuse_cancel _ _ _ _ _ _ q316 q28 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q343 := Oom.fuse_cancel _ _ _ _ _ _ q342 q30 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q344 := Oom.fuse_cancel _ _ _ _ _ _ q343 q323 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q345 := Oom.fuse_both _ _ _ _ _ _ q344 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q346 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.E_eq c))
                                                          let q347 := Oom.L (c.T * c.P)
                                                          have q348 := Oom.fuse_right _ _ _ _ _ _ q327 q28 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q349 := Oom.fuse_right _ _ _ _ _ _ q348 q30 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q350 := Oom.fuse_left _ _ _ _ _ _ q349 q347 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                          have q351 := Oom.fuse_cancel _ _ _ _ _ _ q350 q323 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q352 := Oom.fuse_both _ _ _ _ _ _ q351 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          let q354 := Oom.L c.P
                                                          let q355 := Oom.L c.T
                                                          let q357 := Oom.dot (Int.negSucc 0) q347 Oom.dotZ
                                                          have q358 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (c.T * c.P))
                                                          have q360 := fun (q353 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q347 (Oom.dot (Int.ofNat 1) q354 (Oom.dot (Int.ofNat 1) q355 Oom.dotZ)))))
                                                            (q356 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q357)) => And.left q358 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q347 _ _ _
                                                            (@Oom.Order.step _ _ q355 q354 _ _ rfl) rfl) q353) q356
                                                          have q361 := Oom.fuse_left _ _ _ _ _ _ q348 q355 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q362 := Oom.fuse_right _ _ _ _ _ _ q361 q30 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q363 := Oom.fuse_left _ _ _ _ _ _ q362 q354 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                          have q364 := Oom.fuse_cancel _ _ _ _ _ _ q363 q347 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q365 := Oom.fuse_both _ _ _ _ _ _ q364 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q366 := Oom.fuse_left _ _ _ _ _ _ q316 q28 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q367 := Oom.fuse_left _ _ _ _ _ _ q366 q355 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                          have q368 := Oom.fuse_cancel _ _ _ _ _ _ q367 q30 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q369 := Oom.fuse_cancel _ _ _ _ _ _ q368 q354 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q370 := Oom.fuse_both _ _ _ _ _ _ q369 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q371 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.T_eq c))
                                                          have q372 := Oom.fuse_right _ _ _ _ _ _ q21 q28 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          let q373 := 2 ^ c.dT
                                                          have q374 := Oom.fuse_left _ _ _ _ _ _ q372 (Oom.L q373) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q375 := Oom.fuse_cancel _ _ _ _ _ _ q374 q355 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q376 := Oom.fuse_both _ _ _ _ _ _ q375 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q377 := Oom.fuse_cancel _ _ _ _ _ _ q69 q28 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q378 := Oom.fuse_cancel _ _ _ _ _ _ q377 (Oom.L q373) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q379 := Oom.fuse_both _ _ _ _ _ _ q378 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q380 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q373) (Oom.dot (Int.ofNat 1) q28 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _
                                                            (@Eq.refl ℕ q373))
                                                          have q381 := Oom.fuse_pos _ _ _ _ _ _ q379 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q380
                                                          have q382 := Oom.fuse_neg _ _ _ _ _ _ q376 rfl rfl rfl false false q381
                                                          have q383 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q355 (Oom.dot (Int.ofNat 1) (Oom.L q373) Oom.dotZ)))) _ q371 q382
                                                          have q384 := Oom.fuse_cancel _ _ _ _ _ _ q377 q355 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q385 := Oom.fuse_both _ _ _ _ _ _ q384 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q386 := Oom.fuse_pos _ _ _ _ _ _ q385 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q383)
                                                          let q387 := 2 ^ c.h
                                                          let q388 := q387 * c.h
                                                          let q389 := q388 / c.s ^ 4
                                                          let q390 := Oom.L q389
                                                          have q391 := Oom.fuse_right _ _ _ _ _ _ q327 q30 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q392 := Oom.fuse_left _ _ _ _ _ _ q391 q390 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                          have q393 := Oom.fuse_cancel _ _ _ _ _ _ q392 q354 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q394 := Oom.fuse_both _ _ _ _ _ _ q393 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          let q396 := Oom.L (c.s ^ 4)
                                                          let q397 := Oom.L q388
                                                          let q399 := Oom.dot (Int.negSucc 0) q390 Oom.dotZ
                                                          have q401 := fun (q395 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q390 (Oom.dot (Int.negSucc 0) q396 (Oom.dot (Int.ofNat 1) q397 Oom.dotZ)))))
                                                            (q398 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q399)) => And.left (Oom.Laws.L_div_up _ _ _ (@Eq.refl ℕ q389)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q390 _ _ _
                                                            (@Oom.Order.step _ _ q397 q396 _ _ rfl) rfl) q395) q398
                                                          have q402 := Oom.fuse_left _ _ _ _ _ _ q391 q397 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q403 := Oom.fuse_left _ _ _ _ _ _ q402 q396 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q404 := Oom.fuse_cancel _ _ _ _ _ _ q403 q390 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q405 := Oom.fuse_both _ _ _ _ _ _ q404 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q406 := Oom.fuse_left _ _ _ _ _ _ q176 q24 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                                          have q407 := Oom.fuse_left _ _ _ _ _ _ q406 q30 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q408 := Oom.fuse_left _ _ _ _ _ _ q407 q397 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                          have q409 := Oom.fuse_cancel _ _ _ _ _ _ q408 q396 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q410 := Oom.fuse_both _ _ _ _ _ _ q409 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q411 := Oom.fuse_cancel _ _ _ _ _ _ q69 q24 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                                                          have q412 := Oom.fuse_cancel _ _ _ _ _ _ q411 q30 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q413 := Oom.fuse_cancel _ _ _ _ _ _ q412 q397 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q414 := Oom.fuse_both _ _ _ _ _ _ q413 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          let q416 := Oom.L c.h
                                                          let q418 := Oom.dot (Int.negSucc 0) q397 Oom.dotZ
                                                          have q420 := fun (q415 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q397 (Oom.dot (Int.ofNat 1) q416 (Oom.dot (Int.ofNat 1) (Oom.L q387) Oom.dotZ)))))
                                                            (q417 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q418)) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q388)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q397 _ _ _
                                                            (@Oom.Order.step _ _ _ q416 _ _ rfl) rfl) q415) q417
                                                          have q421 := Oom.fuse_right _ _ _ _ _ _ q21 q24 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                                                          have q422 := Oom.fuse_right _ _ _ _ _ _ q421 q30 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q423 := Oom.fuse_left _ _ _ _ _ _ q422 (Oom.L q387) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q424 := Oom.fuse_left _ _ _ _ _ _ q423 q416 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                          have q425 := Oom.fuse_cancel _ _ _ _ _ _ q424 q397 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q426 := Oom.fuse_both _ _ _ _ _ _ q425 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q427 := Oom.fuse_left _ _ _ _ _ _ q411 q30 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q428 := Oom.fuse_left _ _ _ _ _ _ q427 (Oom.L q387) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q429 := Oom.fuse_cancel _ _ _ _ _ _ q428 q416 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q430 := Oom.fuse_both _ _ _ _ _ _ q429 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q431 := Oom.fuse_cancel _ _ _ _ _ _ q69 q30 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q432 := Oom.fuse_cancel _ _ _ _ _ _ q431 (Oom.L q387) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q433 := Oom.fuse_both _ _ _ _ _ _ q432 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q434 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q387) (Oom.dot (Int.ofNat 1) q30 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _
                                                            (@Eq.refl ℕ q387))
                                                          have q435 := Oom.fuse_pos _ _ _ _ _ _ q433 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q434
                                                          have q436 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.h_eq c))
                                                          have q437 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.p ^ shield 10000 :)) _ (shield_eq 10000) (@Eq.refl Bool true)
                                                          have q438 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 10000)
                                                          have q439 := Oom.fuse_right _ _ _ _ _ _ q438 q24 (Int.ofNat 10000) (Int.negSucc 0) rfl
                                                          let q440 := Oom.L c.p
                                                          have q441 := Oom.fuse_left _ _ _ _ _ _ q439 q440 (Int.ofNat 10000) (Int.ofNat 1) rfl
                                                          let q442 := Oom.L (c.p ^ shield 10000)
                                                          have q443 := Oom.fuse_cancel _ _ _ _ _ _ q441 q442 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q444 := Oom.fuse_both _ _ _ _ _ _ q443 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q445 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.p_eq c))
                                                          have q446 := Oom.fuse_right _ _ _ _ _ _ q21 q24 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q447 := Oom.fuse_left _ _ _ _ _ _ q446 (Oom.L (2 ^ c.dp) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q448 := Oom.fuse_cancel _ _ _ _ _ _ q447 q440 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q449 := Oom.fuse_both _ _ _ _ _ _ q448 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q450 := Oom.fuse_cancel _ _ _ _ _ _ q69 q24 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q451 := Oom.fuse_cancel _ _ _ _ _ _ q450 (Oom.L (2 ^ c.dp) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q452 := Oom.fuse_both _ _ _ _ _ _ q451 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q453 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dp :))
                                                          have q454 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dp)) (Oom.dot (Int.ofNat 1) q24 Oom.dotZ)) :) q453
                                                          have q455 := Oom.fuse_pos _ _ _ _ _ _ q452 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q454
                                                          have q456 := Oom.fuse_neg _ _ _ _ _ _ q449 rfl rfl rfl false false q455
                                                          have q457 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q440 (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dp)) Oom.dotZ))) :) _ q445 q456
                                                          have q458 := Oom.fuse_cancel _ _ _ _ _ _ q450 q440 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q459 := Oom.fuse_both _ _ _ _ _ _ q458 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q460 := Oom.fuse_pos _ _ _ _ _ _ q459 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q457)
                                                          have q461 := Oom.fuse_neg _ _ _ _ _ _ q444 rfl rfl rfl false false q460
                                                          have q462 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000) (Int.ofNat 1)
                                                          have q463 := Oom.fuse_right _ _ _ _ _ _ q462 q22 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999) rfl
                                                          have q464 := Oom.fuse_cancel _ _ _ _ _ _ q463 q24 (Int.negSucc 9999) (Int.ofNat 1) rfl
                                                          have q465 := Oom.fuse_both _ _ _ _ _ _ q464 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q466 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000) (Int.ofNat 1)
                                                          have q467 := Oom.fuse_right _ _ _ _ _ _ q466 q50 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999999999999999999999) rfl
                                                          have q468 := Oom.fuse_cancel _ _ _ _ _ _ q467 q22 (Int.negSucc 9999999999999999999999) (Int.ofNat 1) rfl
                                                          have q469 := Oom.fuse_both _ _ _ _ _ _ q468 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q470 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000000000000000000000) (Int.ofNat 1)
                                                          have q471 := Oom.fuse_right _ _ _ _ _ _ q470 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999999999999999999999999999999999999999) rfl
                                                          have q472 := Oom.fuse_cancel _ _ _ _ _ _ q471 q50 (Int.negSucc 9999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q473 := Oom.fuse_both _ _ _ _ _ _ q472 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q474 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                                                          have q475 := @Eq.refl ℤ (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                          have q476 := Oom.fuse_right _ _ _ _ _ _ q474 q58 (Int.negSucc 999999999999999999999999999999999999)
                                                            (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q475
                                                          have q477 := Oom.fuse_cancel _ _ _ _ _ _ q476 (Oom.V c.R) (Int.negSucc 9999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q478 := Oom.fuse_both _ _ _ _ _ _ q477 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q479 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                            (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                          have q480 := Oom.fuse_cancel _ _ _ _ _ _ q479 q58 (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1)
                                                            (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q481 := @Eq.refl ℤ (Int.negSucc 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                          have q482 := Oom.fuse_both _ _ _ _ _ _ q480 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q481
                                                          have q483 := Oom.fuse_pos _ _ _ _ _ _ q482 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q77
                                                          have q484 := Oom.fuse_pos _ _ _ _ _ _ q478 rfl rfl rfl true _ q483 q120
                                                          have q485 := Oom.fuse_pos _ _ _ _ _ _ q473 rfl rfl rfl true _ q484 q135
                                                          have q486 := Oom.fuse_pos _ _ _ _ _ _ q469 rfl rfl rfl true _ q485 q150
                                                          have q487 := Oom.fuse_pos _ _ _ _ _ _ q465 rfl rfl rfl true _ q486 q165
                                                          have q488 := Oom.fuse_cancel _ _ _ _ _ _ q421 q442 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q489 := Oom.fuse_both _ _ _ _ _ _ q488 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                          have q490 := Oom.fuse_neg _ _ _ _ _ _ q489 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q487
                                                          let q491 := Oom.dot (Int.negSucc 0) q442 Oom.dotZ
                                                          have q492 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q442 (Oom.dot (Int.ofNat 10000) q440 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                            (Int.negSucc 0) Oom.dotU q491)) _ q437 q461 q490
                                                          have q493 := Oom.fuse_cancel _ _ _ _ _ _ q411 q442 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q494 := Oom.fuse_both _ _ _ _ _ _ q493 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q495 := Oom.fuse_pos _ _ _ _ _ _ q494 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q492)
                                                          have q496 := Oom.fuse_left _ _ _ _ _ _ q421 q442 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q497 := Oom.fuse_cancel _ _ _ _ _ _ q496 q416 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q498 := Oom.fuse_both _ _ _ _ _ _ q497 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q499 := Oom.fuse_neg _ _ _ _ _ _ q498 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q495
                                                          have q500 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q416 (Oom.dot (Int.ofNat 1) q442 Oom.dotZ)))) _ q436 q499
                                                          have q501 := Oom.fuse_pos _ _ _ _ _ _ q430 rfl rfl rfl true _ q435 (Oom.FM.Forward.toHolds _ _ q500)
                                                          have q502 := Oom.fuse_neg _ _ _ _ _ _ q426 rfl rfl rfl false false q501
                                                          have q503 := Oom.fuse_left _ _ _ _ _ _ q69 q24 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                                          have q504 := Oom.fuse_right _ _ _ _ _ _ q503 q28 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                                                          have q505 := Oom.fuse_cancel _ _ _ _ _ _ q504 q30 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q506 := Oom.fuse_both _ _ _ _ _ _ q505 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q507 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000) (Int.ofNat 1)
                                                          have q508 := Oom.fuse_left _ _ _ _ _ _ q507 q24 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                                          have q509 := Oom.fuse_right _ _ _ _ _ _ q508 q26 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
                                                          have q510 := Oom.fuse_cancel _ _ _ _ _ _ q509 q28 (Int.negSucc 999999999999999999) (Int.ofNat 1) rfl
                                                          have q511 := Oom.fuse_both _ _ _ _ _ _ q510 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                          have q512 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000) (Int.ofNat 1)
                                                          have q513 := Oom.fuse_both _ _ _ _ _ _ q512 q24 (Int.negSucc 9999) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999) rfl
                                                          have q514 := Oom.fuse_cancel _ _ _ _ _ _ q513 q26 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q515 := Oom.fuse_both _ _ _ _ _ _ q514 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q516 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000010000) (Int.ofNat 1)
                                                          have q517 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999)
                                                          have q518 := Oom.fuse_right _ _ _ _ _ _ q516 q22 (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999) q517
                                                          have q519 := Oom.fuse_cancel _ _ _ _ _ _ q518 q24 (Int.negSucc 1000000000000000000000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q520 := Oom.fuse_both _ _ _ _ _ _ q519 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q521 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000010000000000000000000000) (Int.ofNat 1)
                                                          have q522 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999999999999999999999)
                                                          have q523 := Oom.fuse_right _ _ _ _ _ _ q521 q50 (Int.negSucc 999999999999999999)
                                                            (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999999999999999999999) q522
                                                          have q524 := Oom.fuse_cancel _ _ _ _ _ _ q523 q22 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q525 := Oom.fuse_both _ _ _ _ _ _ q524 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q526 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000) (Int.ofNat 1)
                                                          have q527 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999999999999999999999999999999999999999)
                                                          have q528 := Oom.fuse_right _ _ _ _ _ _ q526 (Oom.V c.R) (Int.negSucc 999999999999999999)
                                                            (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999999999999999999999999999999999999999) q527
                                                          have q529 := Oom.fuse_cancel _ _ _ _ _ _ q528 q50 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ
                                                            (Int.ofNat 0))
                                                          have q530 := Oom.fuse_both _ _ _ _ _ _ q529 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q531 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                                                          have q532 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                          have q533 := Oom.fuse_right _ _ _ _ _ _ q531 q58 (Int.negSucc 999999999999999999999999999999999999)
                                                            (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q532
                                                          have q534 := Oom.fuse_cancel _ _ _ _ _ _ q533 (Oom.V c.R) (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999999999999999999999999999999999999999)
                                                            (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q535 := Oom.fuse_both _ _ _ _ _ _ q534 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q536 := Oom.fuse_nil (Int.ofNat 1)
                                                            (Int.ofNat 1000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                            (Int.ofNat 1000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                          have q537 := Oom.fuse_cancel _ _ _ _ _ _ q536 q58
                                                            (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1)
                                                            (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q538 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                          have q539 := Oom.fuse_both _ _ _ _ _ _ q537 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q538
                                                          have q540 := Oom.fuse_pos _ _ _ _ _ _ q539 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q77
                                                          have q541 := Oom.fuse_pos _ _ _ _ _ _ q535 rfl rfl rfl true _ q540 q120
                                                          have q542 := Oom.fuse_pos _ _ _ _ _ _ q530 rfl rfl rfl true _ q541 q135
                                                          have q543 := Oom.fuse_pos _ _ _ _ _ _ q525 rfl rfl rfl true _ q542 q150
                                                          have q544 := Oom.fuse_pos _ _ _ _ _ _ q520 rfl rfl rfl true _ q543 q165
                                                          have q545 := Oom.fuse_pos _ _ _ _ _ _ q515 rfl rfl rfl true _ q544 q256
                                                          have q546 := Oom.fuse_pos _ _ _ _ _ _ q511 rfl rfl rfl true _ q545 q271
                                                          have q547 := Oom.fuse_pos _ _ _ _ _ _ q506 rfl rfl rfl true _ q546 q286
                                                          have q548 := Oom.fuse_cancel _ _ _ _ _ _ q422 q397 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q549 := Oom.fuse_both _ _ _ _ _ _ q548 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q550 := Oom.fuse_neg _ _ _ _ _ _ q549 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q547
                                                          have q551 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q420 q502 q550)
                                                          have q552 := Oom.fuse_pos _ _ _ _ _ _ q414 rfl rfl rfl true _ Oom.miss_zero q551
                                                          have q553 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.s ^ 4 :)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
                                                          have q554 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 4)
                                                          have q555 := Oom.fuse_right _ _ _ _ _ _ q554 q22 (Int.negSucc 3) (Int.ofNat 1) rfl
                                                          have q556 := Oom.fuse_left _ _ _ _ _ _ q555 (Oom.L c.s) (Int.negSucc 3) (Int.negSucc 0) rfl
                                                          have q557 := Oom.fuse_cancel _ _ _ _ _ _ q556 q396 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q558 := Oom.fuse_both _ _ _ _ _ _ q557 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q561 := fun (q559 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.s) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.S)) Oom.dotZ))) :)) =>
                                                            Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.s_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q559)
                                                          have q562 := Oom.fuse_right _ _ _ _ _ _ q21 q22 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q563 := Oom.fuse_left _ _ _ _ _ _ q562 (Oom.L (2 ^ c.S) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q564 := Oom.fuse_cancel _ _ _ _ _ _ q563 (Oom.L c.s) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q565 := Oom.fuse_both _ _ _ _ _ _ q564 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q566 := Oom.fuse_cancel _ _ _ _ _ _ q69 q22 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q567 := Oom.fuse_cancel _ _ _ _ _ _ q566 (Oom.L (2 ^ c.S) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q568 := Oom.fuse_both _ _ _ _ _ _ q567 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q569 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.S :))
                                                          have q570 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.S)) (Oom.dot (Int.negSucc 0) q22 Oom.dotZ)) :) q569
                                                          have q571 := Oom.fuse_pos _ _ _ _ _ _ q568 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q570
                                                          have q572 := Oom.fuse_neg _ _ _ _ _ _ q565 rfl rfl rfl false false q571
                                                          have q573 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q561 q572)
                                                          have q574 := Oom.fuse_cancel _ _ _ _ _ _ q566 (Oom.L c.s) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q575 := Oom.fuse_both _ _ _ _ _ _ q574 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q576 := Oom.fuse_pos _ _ _ _ _ _ q575 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q573
                                                          have q577 := Oom.fuse_neg _ _ _ _ _ _ q558 rfl rfl rfl false false q576
                                                          have q578 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q396 (Oom.dot (Int.negSucc 3) (Oom.L c.s) Oom.dotZ)))) _ q553 q577
                                                          have q579 := Oom.fuse_pos _ _ _ _ _ _ q410 rfl rfl rfl true _ q552 (Oom.FM.Forward.toHolds _ _ q578)
                                                          have q580 := Oom.fuse_neg _ _ _ _ _ _ q405 rfl rfl rfl false false q579
                                                          have q581 := Oom.fuse_left _ _ _ _ _ _ q507 q22 (Int.ofNat 4) (Int.ofNat 4) rfl
                                                          have q582 := Oom.fuse_left _ _ _ _ _ _ q581 q24 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                                          have q583 := Oom.fuse_right _ _ _ _ _ _ q582 q26 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
                                                          have q584 := Oom.fuse_cancel _ _ _ _ _ _ q583 q28 (Int.negSucc 999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q585 := Oom.fuse_both _ _ _ _ _ _ q584 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                          have q586 := Oom.fuse_left _ _ _ _ _ _ q512 q22 (Int.ofNat 4) (Int.ofNat 4) rfl
                                                          have q587 := Oom.fuse_both _ _ _ _ _ _ q586 q24 (Int.negSucc 9999) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999) rfl
                                                          have q588 := Oom.fuse_cancel _ _ _ _ _ _ q587 q26 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q589 := Oom.fuse_both _ _ _ _ _ _ q588 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q590 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996) (Int.ofNat 1)
                                                          have q591 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999)
                                                          have q592 := Oom.fuse_right _ _ _ _ _ _ q590 q50 (Int.negSucc 999999999999999999)
                                                            (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999) q591
                                                          have q593 := Oom.fuse_cancel _ _ _ _ _ _ q592 q22 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q594 := Oom.fuse_both _ _ _ _ _ _ q593 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q595 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000) (Int.ofNat 1)
                                                          have q596 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999)
                                                          have q597 := Oom.fuse_right _ _ _ _ _ _ q595 (Oom.V c.R) (Int.negSucc 999999999999999999)
                                                            (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999) q596
                                                          have q598 := Oom.fuse_cancel _ _ _ _ _ _ q597 q50 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ
                                                            (Int.ofNat 0))
                                                          have q599 := Oom.fuse_both _ _ _ _ _ _ q598 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q600 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000) (Int.ofNat 1)
                                                          have q601 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999)
                                                          have q602 := Oom.fuse_right _ _ _ _ _ _ q600 q58 (Int.negSucc 999999999999999999999999999999999999)
                                                            (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999) q601
                                                          have q603 := Oom.fuse_cancel _ _ _ _ _ _ q602 (Oom.V c.R) (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999)
                                                            (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q604 := Oom.fuse_both _ _ _ _ _ _ q603 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q605 := Oom.fuse_nil (Int.ofNat 1)
                                                            (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000)
                                                            (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                          have q606 := Oom.fuse_cancel _ _ _ _ _ _ q605 q58
                                                            (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1)
                                                            (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q607 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                          have q608 := Oom.fuse_both _ _ _ _ _ _ q606 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q607
                                                          have q609 := Oom.fuse_pos _ _ _ _ _ _ q608 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q77
                                                          have q610 := Oom.fuse_pos _ _ _ _ _ _ q604 rfl rfl rfl true _ q609 q120
                                                          have q611 := Oom.fuse_pos _ _ _ _ _ _ q599 rfl rfl rfl true _ q610 q135
                                                          have q612 := Oom.fuse_pos _ _ _ _ _ _ q594 rfl rfl rfl true _ q611 q150
                                                          have q613 := Oom.fuse_both _ _ _ _ _ _ q516 q22 (Int.ofNat 4) (Int.negSucc 999999999999999999)
                                                            (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995) rfl
                                                          have q614 := Oom.fuse_cancel _ _ _ _ _ _ q613 q24 (Int.negSucc 1000000000000000000000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q615 := Oom.fuse_both _ _ _ _ _ _ q614 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q616 := Oom.fuse_pos _ _ _ _ _ _ q615 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q612 q165
                                                          have q617 := Oom.fuse_pos _ _ _ _ _ _ q589 rfl rfl rfl true _ q616 q256
                                                          have q618 := Oom.fuse_pos _ _ _ _ _ _ q585 rfl rfl rfl true _ q617 q271
                                                          have q619 := Oom.fuse_right _ _ _ _ _ _ q335 q28 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                                                          have q620 := Oom.fuse_cancel _ _ _ _ _ _ q619 q30 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q621 := Oom.fuse_both _ _ _ _ _ _ q620 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q622 := Oom.fuse_pos _ _ _ _ _ _ q621 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q618 q286
                                                          have q623 := Oom.fuse_cancel _ _ _ _ _ _ q391 q390 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q624 := Oom.fuse_both _ _ _ _ _ _ q623 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q625 := Oom.fuse_neg _ _ _ _ _ _ q624 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q622
                                                          have q626 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q401 q580 q625)
                                                          have q627 := Oom.fuse_cancel _ _ _ _ _ _ q316 q30 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q628 := Oom.fuse_cancel _ _ _ _ _ _ q627 q390 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q629 := Oom.fuse_both _ _ _ _ _ _ q628 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q630 := Oom.fuse_pos _ _ _ _ _ _ q629 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q626
                                                          have q631 := Oom.fuse_neg _ _ _ _ _ _ q394 rfl rfl rfl false false q630
                                                          have q632 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q354 (Oom.dot (Int.ofNat 1) q390 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _
                                                            (@Oom.eq_le _ _ (@Scale.P_eq c))) q631
                                                          have q633 := Oom.fuse_pos _ _ _ _ _ _ q370 rfl rfl rfl true _ q386 (Oom.FM.Forward.toHolds _ _ q632)
                                                          have q634 := Oom.fuse_neg _ _ _ _ _ _ q365 rfl rfl rfl false false q633
                                                          have q635 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001) (Int.ofNat 1)
                                                          have q636 := Oom.fuse_left _ _ _ _ _ _ q635 q22 (Int.ofNat 4) (Int.ofNat 4) rfl
                                                          have q637 := Oom.fuse_left _ _ _ _ _ _ q636 q24 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                                          have q638 := Oom.fuse_right _ _ _ _ _ _ q637 q26 (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999999) rfl
                                                          have q639 := Oom.fuse_cancel _ _ _ _ _ _ q638 q28 (Int.negSucc 1000000000000000000) (Int.ofNat 1) rfl
                                                          have q640 := Oom.fuse_both _ _ _ _ _ _ q639 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                          have q641 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000) (Int.ofNat 1)
                                                          have q642 := Oom.fuse_left _ _ _ _ _ _ q641 q22 (Int.ofNat 4) (Int.ofNat 4) rfl
                                                          have q643 := Oom.fuse_both _ _ _ _ _ _ q642 q24 (Int.negSucc 9999) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000001000000000000000000000000000000009999) rfl
                                                          have q644 := Oom.fuse_cancel _ _ _ _ _ _ q643 q26 (Int.negSucc 1000000000000000000999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q645 := Oom.fuse_both _ _ _ _ _ _ q644 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                          have q646 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000010000) (Int.ofNat 1)
                                                          have q647 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995)
                                                          have q648 := Oom.fuse_both _ _ _ _ _ _ q646 q22 (Int.ofNat 4) (Int.negSucc 999999999999999999)
                                                            (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) q647
                                                          have q649 := Oom.fuse_cancel _ _ _ _ _ _ q648 q24 (Int.negSucc 1000000000000000001000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q650 := Oom.fuse_both _ _ _ _ _ _ q649 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q651 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996) (Int.ofNat 1)
                                                          have q652 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999)
                                                          have q653 := Oom.fuse_right _ _ _ _ _ _ q651 q50 (Int.negSucc 999999999999999999)
                                                            (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999) q652
                                                          have q654 := Oom.fuse_cancel _ _ _ _ _ _ q653 q22 (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q655 := Oom.fuse_both _ _ _ _ _ _ q654 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q656 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000) (Int.ofNat 1)
                                                          have q657 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999)
                                                          have q658 := Oom.fuse_right _ _ _ _ _ _ q656 (Oom.V c.R) (Int.negSucc 999999999999999999)
                                                            (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999) q657
                                                          have q659 := Oom.fuse_cancel _ _ _ _ _ _ q658 q50 (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ
                                                            (Int.ofNat 0))
                                                          have q660 := Oom.fuse_both _ _ _ _ _ _ q659 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q661 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000) (Int.ofNat 1)
                                                          have q662 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999)
                                                          have q663 := Oom.fuse_right _ _ _ _ _ _ q661 q58 (Int.negSucc 999999999999999999999999999999999999)
                                                            (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999) q662
                                                          have q664 := Oom.fuse_cancel _ _ _ _ _ _ q663 (Oom.V c.R) (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999)
                                                            (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q665 := Oom.fuse_both _ _ _ _ _ _ q664 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q666 := Oom.fuse_nil (Int.ofNat 1)
                                                            (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000)
                                                            (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                          have q667 := Oom.fuse_cancel _ _ _ _ _ _ q666 q58
                                                            (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1)
                                                            (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q668 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                          have q669 := Oom.fuse_both _ _ _ _ _ _ q667 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q668
                                                          have q670 := Oom.fuse_pos _ _ _ _ _ _ q669 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q77
                                                          have q671 := Oom.fuse_pos _ _ _ _ _ _ q665 rfl rfl rfl true _ q670 q120
                                                          have q672 := Oom.fuse_pos _ _ _ _ _ _ q660 rfl rfl rfl true _ q671 q135
                                                          have q673 := Oom.fuse_pos _ _ _ _ _ _ q655 rfl rfl rfl true _ q672 q150
                                                          have q674 := Oom.fuse_pos _ _ _ _ _ _ q650 rfl rfl rfl true _ q673 q165
                                                          have q675 := Oom.fuse_pos _ _ _ _ _ _ q645 rfl rfl rfl true _ q674 q256
                                                          have q676 := Oom.fuse_pos _ _ _ _ _ _ q640 rfl rfl rfl true _ q675 q271
                                                          have q677 := Oom.fuse_both _ _ _ _ _ _ q335 q28 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000) rfl
                                                          have q678 := Oom.fuse_cancel _ _ _ _ _ _ q677 q30 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q679 := Oom.fuse_both _ _ _ _ _ _ q678 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q680 := Oom.fuse_pos _ _ _ _ _ _ q679 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q676 q286
                                                          have q681 := Oom.fuse_cancel _ _ _ _ _ _ q349 q347 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q682 := Oom.fuse_both _ _ _ _ _ _ q681 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q683 := Oom.fuse_neg _ _ _ _ _ _ q682 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q680
                                                          have q684 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q360 q634 q683)
                                                          have q685 := Oom.fuse_cancel _ _ _ _ _ _ q343 q347 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q686 := Oom.fuse_both _ _ _ _ _ _ q685 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q687 := Oom.fuse_pos _ _ _ _ _ _ q686 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q684
                                                          have q688 := Oom.fuse_neg _ _ _ _ _ _ q352 rfl rfl rfl false false q687
                                                          have q689 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q323 (Oom.dot (Int.ofNat 1) q347 Oom.dotZ)))) _ q346 q688
                                                          have q690 := Oom.fuse_pos _ _ _ _ _ _ q345 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q689)
                                                          have q693 := fun (q691 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.H) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dH)) Oom.dotZ))) :)) =>
                                                            Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.H_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q691)
                                                          have q694 := Oom.fuse_right _ _ _ _ _ _ q21 q26 (Int.negSucc 9) (Int.ofNat 10) rfl
                                                          have q695 := Oom.fuse_left _ _ _ _ _ _ q694 (Oom.L (2 ^ c.dH) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q696 := Oom.fuse_cancel _ _ _ _ _ _ q695 (Oom.L c.H) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q697 := Oom.fuse_both _ _ _ _ _ _ q696 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q698 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dH :))
                                                          have q701 := fun (q699 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dH) (Oom.dot (Int.negSucc 0) (Oom.V (10 * c.dJ)) Oom.dotZ)))) =>
                                                            Oom.Laws.V_le _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.dH_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q699)
                                                          have q702 := Oom.fuse_cancel _ _ _ _ _ _ q69 q26 (Int.ofNat 10) (Int.negSucc 9) rfl
                                                          have q703 := Oom.fuse_cancel _ _ _ _ _ _ q702 (Oom.V (10 * c.dJ)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q704 := Oom.fuse_both _ _ _ _ _ _ q703 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q705 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ (10 * c.dJ)) _ (@Eq.refl ℕ 10)
                                                          have q706 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (10 * c.dJ)) (Oom.dot (Int.negSucc 9) q26 Oom.dotZ))) q705
                                                          have q707 := Oom.fuse_pos _ _ _ _ _ _ q704 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q706
                                                          have q708 := Oom.fuse_left _ _ _ _ _ _ q694 (Oom.V (10 * c.dJ)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q709 := Oom.fuse_cancel _ _ _ _ _ _ q708 (Oom.V c.dH) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q710 := Oom.fuse_both _ _ _ _ _ _ q709 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q711 := Oom.fuse_neg _ _ _ _ _ _ q710 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q707
                                                          have q712 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q701 q711)
                                                          have q713 := Oom.fuse_cancel _ _ _ _ _ _ q702 (Oom.V c.dH) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q714 := Oom.fuse_both _ _ _ _ _ _ q713 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q715 := Oom.fuse_pos _ _ _ _ _ _ q714 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q712
                                                          have q716 := Oom.fuse_left _ _ _ _ _ _ q694 (Oom.V c.dH) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q717 := Oom.fuse_cancel _ _ _ _ _ _ q716 (Oom.L (2 ^ c.dH) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q718 := Oom.fuse_both _ _ _ _ _ _ q717 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q719 := Oom.fuse_neg _ _ _ _ _ _ q718 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q715
                                                          have q720 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dH)) (Oom.dot (Int.negSucc 0)
                                                            (Oom.V c.dH) Oom.dotZ))) :) _ q698 q719
                                                          have q721 := Oom.fuse_cancel _ _ _ _ _ _ q702 (Oom.L (2 ^ c.dH) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q722 := Oom.fuse_both _ _ _ _ _ _ q721 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q723 := Oom.fuse_pos _ _ _ _ _ _ q722 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q720)
                                                          have q724 := Oom.fuse_neg _ _ _ _ _ _ q697 rfl rfl rfl false false q723
                                                          have q725 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q693 q724)
                                                          have q726 := Oom.fuse_pos _ _ _ _ _ _ q341 rfl rfl rfl true _ q690 q725
                                                          have q727 := Oom.fuse_neg _ _ _ _ _ _ q334 rfl rfl rfl false false q726
                                                          have q728 := Oom.fuse_left _ _ _ _ _ _ q335 q26 (Int.ofNat 10) (Int.ofNat 10) rfl
                                                          have q729 := Oom.fuse_both _ _ _ _ _ _ q728 q28 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000) (@Eq.refl ℤ (Int.negSucc 1000000000000000000))
                                                          have q730 := Oom.fuse_cancel _ _ _ _ _ _ q729 q30 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q731 := Oom.fuse_both _ _ _ _ _ _ q730 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q732 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990) (Int.ofNat 1)
                                                          have q733 := Oom.fuse_left _ _ _ _ _ _ q732 q22 (Int.ofNat 4) (Int.ofNat 4) rfl
                                                          have q734 := Oom.fuse_both _ _ _ _ _ _ q733 q24 (Int.negSucc 9999) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999990000000000000009999) rfl
                                                          have q735 := Oom.fuse_cancel _ _ _ _ _ _ q734 q26 (Int.negSucc 1000000000000000000999999999999999989) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q736 := Oom.fuse_both _ _ _ _ _ _ q735 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                          have q737 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990000000000000010000) (Int.ofNat 1)
                                                          have q738 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999990000000000000009999999999999999999995)
                                                          have q739 := Oom.fuse_both _ _ _ _ _ _ q737 q22 (Int.ofNat 4) (Int.negSucc 999999999999999999)
                                                            (Int.negSucc 1000000000000000000999999999999999990000000000000009999999999999999999995) q738
                                                          have q740 := Oom.fuse_cancel _ _ _ _ _ _ q739 q24 (Int.negSucc 1000000000000000000999999999999999990000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q741 := Oom.fuse_both _ _ _ _ _ _ q740 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q742 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990000000000000009999999999999999999996) (Int.ofNat 1)
                                                          have q743 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999990000000000000009999999999999999999995999999999999999999)
                                                          have q744 := Oom.fuse_right _ _ _ _ _ _ q742 q50 (Int.negSucc 999999999999999999)
                                                            (Int.negSucc 1000000000000000000999999999999999990000000000000009999999999999999999995999999999999999999) q743
                                                          have q745 := Oom.fuse_cancel _ _ _ _ _ _ q744 q22 (Int.negSucc 1000000000000000000999999999999999990000000000000009999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q746 := Oom.fuse_both _ _ _ _ _ _ q745 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q747 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990000000000000009999999999999999999996000000000000000000) (Int.ofNat 1)
                                                          have q748 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999990000000000000009999999999999999999995999999999999999999999999999999999999)
                                                          have q749 := Oom.fuse_right _ _ _ _ _ _ q747 (Oom.V c.R) (Int.negSucc 999999999999999999)
                                                            (Int.negSucc 1000000000000000000999999999999999990000000000000009999999999999999999995999999999999999999999999999999999999) q748
                                                          have q750 := Oom.fuse_cancel _ _ _ _ _ _ q749 q50 (Int.negSucc 1000000000000000000999999999999999990000000000000009999999999999999999995999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ
                                                            (Int.ofNat 0))
                                                          have q751 := Oom.fuse_both _ _ _ _ _ _ q750 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q752 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990000000000000009999999999999999999996000000000000000000000000000000000000) (Int.ofNat 1)
                                                          have q753 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999990000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999)
                                                          have q754 := Oom.fuse_right _ _ _ _ _ _ q752 q58 (Int.negSucc 999999999999999999999999999999999999)
                                                            (Int.negSucc 1000000000000000000999999999999999990000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999) q753
                                                          have q755 := Oom.fuse_cancel _ _ _ _ _ _ q754 (Oom.V c.R) (Int.negSucc 1000000000000000000999999999999999990000000000000009999999999999999999995999999999999999999999999999999999999)
                                                            (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q756 := Oom.fuse_both _ _ _ _ _ _ q755 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q757 := Oom.fuse_nil (Int.ofNat 1)
                                                            (Int.ofNat 1000000000000000000999999999999999990000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000)
                                                            (Int.ofNat 1000000000000000000999999999999999990000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                          have q758 := Oom.fuse_cancel _ _ _ _ _ _ q757 q58
                                                            (Int.negSucc 1000000000000000000999999999999999990000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1)
                                                            (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q759 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999990000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                          have q760 := Oom.fuse_both _ _ _ _ _ _ q758 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q759
                                                          have q761 := Oom.fuse_pos _ _ _ _ _ _ q760 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q77
                                                          have q762 := Oom.fuse_pos _ _ _ _ _ _ q756 rfl rfl rfl true _ q761 q120
                                                          have q763 := Oom.fuse_pos _ _ _ _ _ _ q751 rfl rfl rfl true _ q762 q135
                                                          have q764 := Oom.fuse_pos _ _ _ _ _ _ q746 rfl rfl rfl true _ q763 q150
                                                          have q765 := Oom.fuse_pos _ _ _ _ _ _ q741 rfl rfl rfl true _ q764 q165
                                                          have q766 := Oom.fuse_pos _ _ _ _ _ _ q736 rfl rfl rfl true _ q765 q256
                                                          have q767 := Oom.fuse_both _ _ _ _ _ _ q637 q26 (Int.ofNat 10) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999989) rfl
                                                          have q768 := Oom.fuse_cancel _ _ _ _ _ _ q767 q28 (Int.negSucc 1000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q769 := Oom.fuse_both _ _ _ _ _ _ q768 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q770 := Oom.fuse_pos _ _ _ _ _ _ q769 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q766 q271
                                                          have q771 := Oom.fuse_pos _ _ _ _ _ _ q731 rfl rfl rfl true _ q770 q286
                                                          have q772 := Oom.fuse_cancel _ _ _ _ _ _ q330 q301 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q773 := Oom.fuse_both _ _ _ _ _ _ q772 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q774 := Oom.fuse_neg _ _ _ _ _ _ q773 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q771
                                                          have q775 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q326 q727 q774)
                                                          have q776 := Oom.fuse_pos _ _ _ _ _ _ q321 rfl rfl rfl true _ Oom.miss_zero q775
                                                          have q777 := Oom.fuse_right _ _ _ _ _ _ q21 q24 (Int.ofNat 2000000000) (Int.negSucc 1999999999) rfl
                                                          have q778 := Oom.fuse_left _ _ _ _ _ _ q777 (Oom.V (shield 2000000000 * c.dp)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q779 := Oom.fuse_cancel _ _ _ _ _ _ q778 q300 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q780 := Oom.fuse_both _ _ _ _ _ _ q779 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q781 := Oom.fuse_cancel _ _ _ _ _ _ q69 q24 (Int.negSucc 1999999999) (Int.ofNat 2000000000) rfl
                                                          have q782 := Oom.fuse_cancel _ _ _ _ _ _ q781 (Oom.V (shield 2000000000 * c.dp)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q783 := Oom.fuse_both _ _ _ _ _ _ q782 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q784 := Oom.Laws.V_mul_l_up _ _ _ (@Eq.refl ℕ (shield 2000000000 * c.dp)) _ (shield_eq 2000000000)
                                                          have q785 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (shield 2000000000 * c.dp)) (Oom.dot (Int.ofNat 2000000000) q24 Oom.dotZ))) q784
                                                          have q786 := Oom.fuse_pos _ _ _ _ _ _ q783 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q785
                                                          have q787 := Oom.fuse_neg _ _ _ _ _ _ q780 rfl rfl rfl false false q786
                                                          have q788 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q300 (Oom.dot (Int.ofNat 1) (Oom.V
                                                            (shield 2000000000 * c.dp)) Oom.dotZ)))) _ (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ q298)) q787
                                                          have q789 := Oom.fuse_pos _ _ _ _ _ _ q315 rfl rfl rfl true _ q776 (Oom.FM.Forward.toHolds _ _ q788)
                                                          have q790 := Oom.fuse_neg _ _ _ _ _ _ q308 rfl rfl rfl false false q789
                                                          have q791 := Oom.fuse_left _ _ _ _ _ _ q636 q24 (Int.negSucc 2000009999) (Int.negSucc 2000009999) rfl
                                                          have q792 := Oom.fuse_both _ _ _ _ _ _ q791 q26 (Int.ofNat 10) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999989) rfl
                                                          have q793 := Oom.fuse_cancel _ _ _ _ _ _ q792 q28 (Int.negSucc 1000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q794 := Oom.fuse_both _ _ _ _ _ _ q793 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q795 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990000000002000010000) (Int.ofNat 1)
                                                          have q796 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999990000000002000009999999999999999999995)
                                                          have q797 := Oom.fuse_both _ _ _ _ _ _ q795 q22 (Int.ofNat 4) (Int.negSucc 999999999999999999)
                                                            (Int.negSucc 1000000000000000000999999999999999990000000002000009999999999999999999995) q796
                                                          have q798 := Oom.fuse_cancel _ _ _ _ _ _ q797 q24 (Int.negSucc 1000000000000000000999999999999999990000000002000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q799 := Oom.fuse_both _ _ _ _ _ _ q798 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q800 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990000000002000009999999999999999999996) (Int.ofNat 1)
                                                          have q801 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999990000000002000009999999999999999999995999999999999999999)
                                                          have q802 := Oom.fuse_right _ _ _ _ _ _ q800 q50 (Int.negSucc 999999999999999999)
                                                            (Int.negSucc 1000000000000000000999999999999999990000000002000009999999999999999999995999999999999999999) q801
                                                          have q803 := Oom.fuse_cancel _ _ _ _ _ _ q802 q22 (Int.negSucc 1000000000000000000999999999999999990000000002000009999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q804 := Oom.fuse_both _ _ _ _ _ _ q803 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q805 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990000000002000009999999999999999999996000000000000000000) (Int.ofNat 1)
                                                          have q806 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999990000000002000009999999999999999999995999999999999999999999999999999999999)
                                                          have q807 := Oom.fuse_right _ _ _ _ _ _ q805 (Oom.V c.R) (Int.negSucc 999999999999999999)
                                                            (Int.negSucc 1000000000000000000999999999999999990000000002000009999999999999999999995999999999999999999999999999999999999) q806
                                                          have q808 := Oom.fuse_cancel _ _ _ _ _ _ q807 q50 (Int.negSucc 1000000000000000000999999999999999990000000002000009999999999999999999995999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ
                                                            (Int.ofNat 0))
                                                          have q809 := Oom.fuse_both _ _ _ _ _ _ q808 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q810 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990000000002000009999999999999999999996000000000000000000000000000000000000) (Int.ofNat 1)
                                                          have q811 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999990000000002000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999)
                                                          have q812 := Oom.fuse_right _ _ _ _ _ _ q810 q58 (Int.negSucc 999999999999999999999999999999999999)
                                                            (Int.negSucc 1000000000000000000999999999999999990000000002000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999) q811
                                                          have q813 := Oom.fuse_cancel _ _ _ _ _ _ q812 (Oom.V c.R) (Int.negSucc 1000000000000000000999999999999999990000000002000009999999999999999999995999999999999999999999999999999999999)
                                                            (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q814 := Oom.fuse_both _ _ _ _ _ _ q813 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q815 := Oom.fuse_nil (Int.ofNat 1)
                                                            (Int.ofNat 1000000000000000000999999999999999990000000002000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000)
                                                            (Int.ofNat 1000000000000000000999999999999999990000000002000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                          have q816 := Oom.fuse_cancel _ _ _ _ _ _ q815 q58
                                                            (Int.negSucc 1000000000000000000999999999999999990000000002000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1)
                                                            (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q817 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999990000000002000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                          have q818 := Oom.fuse_both _ _ _ _ _ _ q816 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q817
                                                          have q819 := Oom.fuse_pos _ _ _ _ _ _ q818 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q77
                                                          have q820 := Oom.fuse_pos _ _ _ _ _ _ q814 rfl rfl rfl true _ q819 q120
                                                          have q821 := Oom.fuse_pos _ _ _ _ _ _ q809 rfl rfl rfl true _ q820 q135
                                                          have q822 := Oom.fuse_pos _ _ _ _ _ _ q804 rfl rfl rfl true _ q821 q150
                                                          have q823 := Oom.fuse_pos _ _ _ _ _ _ q799 rfl rfl rfl true _ q822 q165
                                                          have q824 := Oom.fuse_both _ _ _ _ _ _ q733 q24 (Int.negSucc 2000009999) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999990000000002000009999) rfl
                                                          have q825 := Oom.fuse_cancel _ _ _ _ _ _ q824 q26 (Int.negSucc 1000000000000000000999999999999999989) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q826 := Oom.fuse_both _ _ _ _ _ _ q825 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q827 := Oom.fuse_pos _ _ _ _ _ _ q826 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q823 q256
                                                          have q828 := Oom.fuse_pos _ _ _ _ _ _ q794 rfl rfl rfl true _ q827 q271
                                                          have q829 := Oom.fuse_both _ _ _ _ _ _ q288 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                          have q830 := Oom.fuse_pos _ _ _ _ _ _ q829 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q828 q286
                                                          have q831 := Oom.fuse_cancel _ _ _ _ _ _ q171 q299 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q832 := Oom.fuse_both _ _ _ _ _ _ q831 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q833 := Oom.fuse_neg _ _ _ _ _ _ q832 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q830
                                                          have q834 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q304 q790 q833)
                                                          have q835 := Oom.fuse_cancel _ _ _ _ _ _ q180 q299 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q836 := Oom.fuse_both _ _ _ _ _ _ q835 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q837 := Oom.fuse_pos _ _ _ _ _ _ q836 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q834
                                                          have q838 := Oom.fuse_left _ _ _ _ _ _ q171 q299 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q839 := Oom.fuse_cancel _ _ _ _ _ _ q838 (Oom.L (toll c (shield 2000000000))) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q840 := Oom.fuse_both _ _ _ _ _ _ q839 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q841 := Oom.fuse_neg _ _ _ _ _ _ q840 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q837
                                                          have q842 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (toll c (shield 2000000000))) (Oom.dot
                                                            (Int.ofNat 1) q299 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) q841
                                                          have q843 := Oom.fuse_cancel _ _ _ _ _ _ q180 (Oom.L (toll c (shield 2000000000))) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q844 := Oom.fuse_both _ _ _ _ _ _ q843 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q845 := Oom.fuse_pos _ _ _ _ _ _ q844 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q842)
                                                          have q846 := Oom.fuse_left _ _ _ _ _ _ q171 (Oom.L (toll c (shield 2000000000))) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q847 := Oom.fuse_cancel _ _ _ _ _ _ q846 (Oom.L q3) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q848 := Oom.fuse_both _ _ _ _ _ _ q847 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q849 := Oom.fuse_neg _ _ _ _ _ _ q848 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q845
                                                          have q850 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q3) (Oom.dot (Int.ofNat 1) (Oom.L (toll c
                                                            (shield 2000000000))) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q296) q849
                                                          have q851 := Oom.fuse_cancel _ _ _ _ _ _ q180 (Oom.L q3) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q852 := Oom.fuse_both _ _ _ _ _ _ q851 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q853 := Oom.fuse_pos _ _ _ _ _ _ q852 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q850)
                                                          have q854 := Oom.fuse_left _ _ _ _ _ _ q171 (Oom.L q3) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q855 := Oom.fuse_cancel _ _ _ _ _ _ q854 q184 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q856 := Oom.fuse_both _ _ _ _ _ _ q855 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q857 := Oom.fuse_neg _ _ _ _ _ _ q856 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q853
                                                          let q858 := Oom.dot (Int.ofNat 1) (Oom.L q3) Oom.dotZ
                                                          have q859 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q184 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                            (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q184 q858))) _ q204 q295 q857
                                                          have q860 := Oom.fuse_left _ _ _ _ _ _ q180 (Oom.L (2 ^ 24) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q861 := Oom.fuse_cancel _ _ _ _ _ _ q860 q184 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q862 := Oom.fuse_both _ _ _ _ _ _ q861 Oom.dotU (Int.negSucc 24) (Int.ofNat 1) (Int.negSucc 23) (@Eq.refl ℤ (Int.negSucc 23))
                                                          have q863 := Oom.fuse_pos _ _ _ _ _ _ q862 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q203 (Oom.FM.Forward.toHolds _ _ q859)
                                                          have q864 := Oom.fuse_neg _ _ _ _ _ _ q191 rfl rfl rfl false false q863
                                                          have q865 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 500000000000000000499999999999999995) (Int.ofNat 1)
                                                          have q866 := Oom.fuse_left _ _ _ _ _ _ q865 q22 (Int.ofNat 2) (Int.ofNat 2) rfl
                                                          have q867 := Oom.fuse_both _ _ _ _ _ _ q866 q24 (Int.negSucc 1000004999) (Int.negSucc 999999999999999999) (Int.negSucc 500000000000000000499999999999999995000000001000004999) rfl
                                                          have q868 := Oom.fuse_cancel _ _ _ _ _ _ q867 q26 (Int.negSucc 500000000000000000499999999999999994) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q869 := Oom.fuse_both _ _ _ _ _ _ q868 Oom.dotU (Int.negSucc 12) (Int.ofNat 0) (Int.negSucc 12) rfl
                                                          have q870 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 500000000000000000499999999999999995000000001000005000) (Int.ofNat 1)
                                                          have q871 := @Eq.refl ℤ (Int.negSucc 500000000000000000499999999999999995000000001000004999999999999999999997)
                                                          have q872 := Oom.fuse_both _ _ _ _ _ _ q870 q22 (Int.ofNat 2) (Int.negSucc 999999999999999999)
                                                            (Int.negSucc 500000000000000000499999999999999995000000001000004999999999999999999997) q871
                                                          have q873 := Oom.fuse_cancel _ _ _ _ _ _ q872 q24 (Int.negSucc 500000000000000000499999999999999995000000001000004999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q874 := Oom.fuse_both _ _ _ _ _ _ q873 Oom.dotU (Int.negSucc 12) (Int.ofNat 0) (Int.negSucc 12) (@Eq.refl ℤ (Int.negSucc 12))
                                                          have q875 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 500000000000000000499999999999999995000000001000004999999999999999999998) (Int.ofNat 1)
                                                          have q876 := @Eq.refl ℤ (Int.negSucc 500000000000000000499999999999999995000000001000004999999999999999999997999999999999999999)
                                                          have q877 := Oom.fuse_right _ _ _ _ _ _ q875 q50 (Int.negSucc 999999999999999999)
                                                            (Int.negSucc 500000000000000000499999999999999995000000001000004999999999999999999997999999999999999999) q876
                                                          have q878 := Oom.fuse_cancel _ _ _ _ _ _ q877 q22 (Int.negSucc 500000000000000000499999999999999995000000001000004999999999999999999997) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q879 := Oom.fuse_both _ _ _ _ _ _ q878 Oom.dotU (Int.negSucc 12) (Int.ofNat 0) (Int.negSucc 12) (@Eq.refl ℤ (Int.negSucc 12))
                                                          have q880 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 500000000000000000499999999999999995000000001000004999999999999999999998000000000000000000) (Int.ofNat 1)
                                                          have q881 := @Eq.refl ℤ (Int.negSucc 500000000000000000499999999999999995000000001000004999999999999999999997999999999999999999999999999999999999)
                                                          have q882 := Oom.fuse_right _ _ _ _ _ _ q880 (Oom.V c.R) (Int.negSucc 999999999999999999)
                                                            (Int.negSucc 500000000000000000499999999999999995000000001000004999999999999999999997999999999999999999999999999999999999) q881
                                                          have q883 := Oom.fuse_cancel _ _ _ _ _ _ q882 q50 (Int.negSucc 500000000000000000499999999999999995000000001000004999999999999999999997999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ
                                                            (Int.ofNat 0))
                                                          have q884 := Oom.fuse_both _ _ _ _ _ _ q883 Oom.dotU (Int.negSucc 12) (Int.ofNat 0) (Int.negSucc 12) (@Eq.refl ℤ (Int.negSucc 12))
                                                          have q885 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 500000000000000000499999999999999995000000001000004999999999999999999998000000000000000000000000000000000000) (Int.ofNat 1)
                                                          have q886 := @Eq.refl ℤ (Int.negSucc 500000000000000000499999999999999995000000001000004999999999999999999997999999999999999999999999999999999999999999999999999999999999999999999999)
                                                          have q887 := Oom.fuse_right _ _ _ _ _ _ q885 q58 (Int.negSucc 999999999999999999999999999999999999)
                                                            (Int.negSucc 500000000000000000499999999999999995000000001000004999999999999999999997999999999999999999999999999999999999999999999999999999999999999999999999) q886
                                                          have q888 := Oom.fuse_cancel _ _ _ _ _ _ q887 (Oom.V c.R) (Int.negSucc 500000000000000000499999999999999995000000001000004999999999999999999997999999999999999999999999999999999999)
                                                            (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q889 := Oom.fuse_both _ _ _ _ _ _ q888 Oom.dotU (Int.negSucc 12) (Int.ofNat 0) (Int.negSucc 12) (@Eq.refl ℤ (Int.negSucc 12))
                                                          have q890 := Oom.fuse_nil (Int.ofNat 1)
                                                            (Int.ofNat 500000000000000000499999999999999995000000001000004999999999999999999998000000000000000000000000000000000000000000000000000000000000000000000000)
                                                            (Int.ofNat 500000000000000000499999999999999995000000001000004999999999999999999998000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013)
                                                          have q891 := Oom.fuse_cancel _ _ _ _ _ _ q890 q58
                                                            (Int.negSucc 500000000000000000499999999999999995000000001000004999999999999999999997999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1)
                                                            (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q892 := @Eq.refl ℤ (Int.negSucc 500000000000000000499999999999999995000000001000004999999999999999999998000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012)
                                                          have q893 := Oom.fuse_both _ _ _ _ _ _ q891 Oom.dotU (Int.negSucc 12) (Int.negSucc 999999999999999999) (Int.negSucc 0) q892
                                                          have q894 := Oom.fuse_pos _ _ _ _ _ _ q893 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q77
                                                          have q895 := Oom.fuse_pos _ _ _ _ _ _ q889 rfl rfl rfl true _ q894 q120
                                                          have q896 := Oom.fuse_pos _ _ _ _ _ _ q884 rfl rfl rfl true _ q895 q135
                                                          have q897 := Oom.fuse_pos _ _ _ _ _ _ q879 rfl rfl rfl true _ q896 q150
                                                          have q898 := Oom.fuse_pos _ _ _ _ _ _ q874 rfl rfl rfl true _ q897 q165
                                                          have q899 := Oom.fuse_pos _ _ _ _ _ _ q869 rfl rfl rfl true _ q898 q256
                                                          have q900 := Oom.fuse_both _ _ _ _ _ _ q216 Oom.dotU (Int.negSucc 25) (Int.ofNat 0) (Int.negSucc 12) rfl
                                                          have q901 := Oom.fuse_pos _ _ _ _ _ _ q900 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q899 q271
                                                          have q902 := Oom.fuse_both _ _ _ _ _ _ q288 Oom.dotU (Int.negSucc 25) (Int.ofNat 0) (Int.negSucc 25) rfl
                                                          have q903 := Oom.fuse_pos _ _ _ _ _ _ q902 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q901 q286
                                                          have q904 := Oom.fuse_cancel _ _ _ _ _ _ q171 q172 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q905 := Oom.fuse_both _ _ _ _ _ _ q904 Oom.dotU (Int.negSucc 0) (Int.ofNat 25) (Int.negSucc 25) (@Eq.refl ℤ (Int.negSucc 25))
                                                          have q906 := Oom.fuse_neg _ _ _ _ _ _ q905 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q903
                                                          have q907 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q187 q864 q906)
                                                          have q908 := Oom.fuse_pos _ _ _ _ _ _ q182 rfl rfl rfl true _ Oom.miss_zero q907
                                                          have q909 := Oom.fuse_neg _ _ _ _ _ _ q175 rfl rfl rfl false false q908
                                                          let q910 := Oom.dot (Int.ofNat 1) q30 (Oom.dot (Int.ofNat 1) q28 (Oom.dot (Int.negSucc 9) q26 (Oom.dot (Int.ofNat 2000010000) q24 (Oom.dot (Int.negSucc 3) q22 Oom.dotZ))))
                                                          have q911 := Oom.fuse_cancel _ _ _ _ _ _ q69 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q912 := Oom.fuse_both _ _ _ _ _ _ q911 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q913 := Oom.fuse_pos _ _ _ _ _ _ q912 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                                                          have q914 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 25) Oom.dotU (Oom.dot (Int.negSucc 0) q32 q910))) _ q913
                                                          have q915 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q32 (Oom.dot (Int.ofNat 1) q172 Oom.dotZ)))) _ _ (And.right q167) q909 q914
                                                          have q916 := Oom.fuse_pos _ _ _ _ _ _ q44 rfl rfl rfl true _ q166 (Oom.FM.Forward.toHolds _ _ q915)
                                                          have q917 := Oom.fuse_neg _ _ _ _ _ _ q36 rfl rfl rfl false false q916
                                                          have q918 := Oom.fuse_cancel _ _ _ _ _ _ q176 q24 (Int.negSucc 2000020127) (Int.ofNat 2000020128) rfl
                                                          have q919 := Oom.fuse_cancel _ _ _ _ _ _ q918 q26 (Int.ofNat 10) (Int.negSucc 9) rfl
                                                          have q920 := Oom.fuse_cancel _ _ _ _ _ _ q919 q28 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q921 := Oom.fuse_cancel _ _ _ _ _ _ q920 q30 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          let q922 := Oom.L q18
                                                          have q923 := Oom.fuse_cancel _ _ _ _ _ _ q921 q922 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q924 := Oom.fuse_both _ _ _ _ _ _ q923 Oom.dotU (Int.negSucc 10) (Int.ofNat 11) (Int.ofNat 0) rfl
                                                          have q925 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q18))
                                                          have q926 := And.right (And.right (@Oom.Laws.L_add_up _ q16 q17 rfl))
                                                          have q927 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q16))
                                                          have q928 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q15))
                                                          have q929 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 3)
                                                          have q930 := Oom.fuse_cancel _ _ _ _ _ _ q929 q22 (Int.ofNat 4) (Int.negSucc 3) rfl
                                                          have q931 := Oom.fuse_both _ _ _ _ _ _ q930 q24 (Int.negSucc 2000020127) (Int.ofNat 2000010000) (Int.negSucc 3375) rfl
                                                          have q932 := Oom.fuse_cancel _ _ _ _ _ _ q931 q26 (Int.ofNat 10) (Int.negSucc 9) rfl
                                                          have q933 := Oom.fuse_cancel _ _ _ _ _ _ q932 q28 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q934 := Oom.fuse_cancel _ _ _ _ _ _ q933 q30 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          let q935 := Oom.L (0 + q3)
                                                          have q936 := Oom.fuse_cancel _ _ _ _ _ _ q934 q935 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q937 := Oom.fuse_both _ _ _ _ _ _ q936 Oom.dotU (Int.negSucc 8) (Int.ofNat 0) (Int.negSucc 2) rfl
                                                          have q938 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 3376) (Int.ofNat 1)
                                                          have q939 := Oom.fuse_right _ _ _ _ _ _ q938 q22 (Int.negSucc 999999999999999999) (Int.negSucc 3375999999999999999999) rfl
                                                          have q940 := Oom.fuse_cancel _ _ _ _ _ _ q939 q24 (Int.negSucc 3375) (Int.ofNat 1) rfl
                                                          have q941 := Oom.fuse_both _ _ _ _ _ _ q940 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                                          have q942 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 3376000000000000000000) (Int.ofNat 1)
                                                          have q943 := Oom.fuse_right _ _ _ _ _ _ q942 q50 (Int.negSucc 999999999999999999) (Int.negSucc 3375999999999999999999999999999999999999) rfl
                                                          have q944 := Oom.fuse_cancel _ _ _ _ _ _ q943 q22 (Int.negSucc 3375999999999999999999) (Int.ofNat 1) rfl
                                                          have q945 := Oom.fuse_both _ _ _ _ _ _ q944 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                                          have q946 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 3376000000000000000000000000000000000000) (Int.ofNat 1)
                                                          have q947 := Oom.fuse_right _ _ _ _ _ _ q946 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 3375999999999999999999999999999999999999999999999999999999) rfl
                                                          have q948 := Oom.fuse_cancel _ _ _ _ _ _ q947 q50 (Int.negSucc 3375999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q949 := Oom.fuse_both _ _ _ _ _ _ q948 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                                          have q950 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 3376000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                                                          have q951 := @Eq.refl ℤ (Int.negSucc 3375999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                          have q952 := Oom.fuse_right _ _ _ _ _ _ q950 q58 (Int.negSucc 999999999999999999999999999999999999)
                                                            (Int.negSucc 3375999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q951
                                                          have q953 := Oom.fuse_cancel _ _ _ _ _ _ q952 (Oom.V c.R) (Int.negSucc 3375999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q954 := Oom.fuse_both _ _ _ _ _ _ q953 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                                          have q955 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 3376000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                            (Int.ofNat 3376000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003)
                                                          have q956 := Oom.fuse_cancel _ _ _ _ _ _ q955 q58 (Int.negSucc 3375999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1)
                                                            (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q957 := @Eq.refl ℤ (Int.negSucc 3376000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002)
                                                          have q958 := Oom.fuse_both _ _ _ _ _ _ q956 Oom.dotU (Int.negSucc 2) (Int.negSucc 999999999999999999) (Int.negSucc 0) q957
                                                          have q959 := Oom.fuse_pos _ _ _ _ _ _ q958 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q77
                                                          have q960 := Oom.fuse_pos _ _ _ _ _ _ q954 rfl rfl rfl true _ q959 q120
                                                          have q961 := Oom.fuse_pos _ _ _ _ _ _ q949 rfl rfl rfl true _ q960 q135
                                                          have q962 := Oom.fuse_pos _ _ _ _ _ _ q945 rfl rfl rfl true _ q961 q150
                                                          have q963 := Oom.fuse_pos _ _ _ _ _ _ q941 rfl rfl rfl true _ q962 q165
                                                          have q964 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + q3)))
                                                          have q965 := Oom.fuse_cancel _ _ _ _ _ _ q854 q935 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q966 := Oom.fuse_both _ _ _ _ _ _ q965 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q967 := Oom.fuse_neg _ _ _ _ _ _ q966 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q853
                                                          have q968 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q935 q910))) _ q913
                                                          have q969 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q935 q858))) _ _ (And.right q964) q967 q968
                                                          have q970 := Oom.fuse_pos _ _ _ _ _ _ q937 rfl rfl rfl true _ q963 (Oom.FM.Forward.toHolds _ _ q969)
                                                          let q971 := Oom.L q15
                                                          have q972 := Oom.fuse_left _ _ _ _ _ _ q31 q935 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q973 := Oom.fuse_cancel _ _ _ _ _ _ q972 q971 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q974 := Oom.fuse_both _ _ _ _ _ _ q973 Oom.dotU (Int.ofNat 1) (Int.ofNat 10) (Int.negSucc 8) (@Eq.refl ℤ (Int.negSucc 8))
                                                          have q975 := Oom.fuse_neg _ _ _ _ _ _ q974 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q970
                                                          have q976 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q14))
                                                          let q978 := Oom.L q13
                                                          have q981 := fun (q977 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q978 (Oom.dot (Int.ofNat 1) (Oom.L q12) (Oom.dot (Int.ofNat 1)
                                                            (Oom.L 4) Oom.dotZ))))) (q979 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q978 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q13))
                                                            (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q978 _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q977) q979
                                                          have q982 := Oom.fuse_left _ _ _ _ _ _ q31 (Oom.L 4) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q983 := Oom.fuse_left _ _ _ _ _ _ q982 (Oom.L q12) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                          have q984 := Oom.fuse_cancel _ _ _ _ _ _ q983 q978 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q985 := Oom.fuse_both _ _ _ _ _ _ q984 Oom.dotU (Int.ofNat 0) (Int.ofNat 9) (Int.negSucc 8) (@Eq.refl ℤ (Int.negSucc 8))
                                                          have q986 := Oom.Laws.L_leRow _ _ (@Oom.eq_le q12 _ (@width_option _ _ (@Scale.Roster.bus_pin c _)))
                                                          let q987 := width (Scale.Roster c (Nat.card I))
                                                          have q988 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q987 + 1)))
                                                          have q990 := fun (q989 : Fin (Nat.card I)) => Scale.Job.bus_pin c
                                                          let q991 := Scale.shellExp c
                                                          have q992 := @width_prod _ _ _ _ (@instFinitePinForall _ _ _ q6 q990) (@Signed.instFinitePin q991)
                                                          let q993 := width (Fin (Nat.card I) → Scale.Job c)
                                                          have q994 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q993 + width (Signed q991)))
                                                          have q995 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@width_pi _ _ _ q6 q990))
                                                          let q996 := tally fun (i : Fin (Nat.card I)) => width (Scale.Job c)
                                                          have q997 := @Eq.refl ℕ (@Finset.sum (Fin (Nat.card I)) ℕ _ (@univ (Fin (Nat.card I)) (Fintype.ofFinite (Fin (Nat.card I)))) (fun i => width (Scale.Job c)))
                                                          let q999 := Nat.card (Fin (Nat.card I))
                                                          let q1000 := Oom.L (q999 * peak fun (i : Fin (Nat.card I)) => width (Scale.Job c))
                                                          let q1001 := Oom.L (peak fun (i : Fin (Nat.card I)) => width (Scale.Job c))
                                                          have q1004 := fun (q998 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1000 (Oom.dot (Int.ofNat 1) q1001 (Oom.dot (Int.ofNat 1) (Oom.L q999) Oom.dotZ)))))
                                                            (q1002 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1000 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q999 _ _ rfl) (@Oom.Order.restore _ _ _ _
                                                            (@Oom.Order.ins _ q1000 _ _ _ (@Oom.Order.step _ _ _ q1001 _ _ rfl) rfl) q998) q1002
                                                          have q1005 := Oom.fuse_left _ _ _ _ _ _ q31 (Oom.L q999) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1006 := Oom.fuse_left _ _ _ _ _ _ q1005 q1001 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                          have q1007 := Oom.fuse_cancel _ _ _ _ _ _ q1006 q1000 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1008 := Oom.fuse_both _ _ _ _ _ _ q1007 Oom.dotU (Int.ofNat 0) (Int.ofNat 5) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
                                                          have q1009 := Oom.fuse_both _ _ _ _ _ _ q205 q24 (Int.negSucc 2000020127) (Int.ofNat 10128) (Int.negSucc 2000009999) rfl
                                                          have q1010 := Oom.fuse_left _ _ _ _ _ _ q1009 q26 (Int.ofNat 10) (Int.ofNat 10) rfl
                                                          have q1011 := Oom.fuse_left _ _ _ _ _ _ q1010 q28 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q1012 := Oom.fuse_left _ _ _ _ _ _ q1011 q30 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q1013 := Oom.fuse_left _ _ _ _ _ _ q1012 (Oom.L q999) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1014 := Oom.fuse_cancel _ _ _ _ _ _ q1013 q1001 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1015 := Oom.fuse_both _ _ _ _ _ _ q1014 Oom.dotU (Int.negSucc 4) (Int.ofNat 5) (Int.ofNat 0) rfl
                                                          have q1016 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin (Nat.card I)))
                                                          have q1017 := Oom.fuse_cancel _ _ _ _ _ _ q854 (Oom.L (Nat.card I)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q1018 := Oom.fuse_both _ _ _ _ _ _ q1017 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1019 := Oom.fuse_neg _ _ _ _ _ _ q1018 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q853
                                                          have q1020 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card I)) q858))) _ (Oom.Laws.L_leRow _ _ count) q1019
                                                          have q1021 := Oom.fuse_cancel _ _ _ _ _ _ q180 (Oom.L (Nat.card I)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1022 := Oom.fuse_both _ _ _ _ _ _ q1021 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1023 := Oom.fuse_pos _ _ _ _ _ _ q1022 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1020)
                                                          have q1024 := Oom.fuse_left _ _ _ _ _ _ q171 (Oom.L (Nat.card I)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1025 := Oom.fuse_cancel _ _ _ _ _ _ q1024 (Oom.L q999) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1026 := Oom.fuse_both _ _ _ _ _ _ q1025 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1027 := Oom.fuse_neg _ _ _ _ _ _ q1026 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1023
                                                          have q1028 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q999) (Oom.dot (Int.ofNat 1) (Oom.L
                                                            (Nat.card I)) Oom.dotZ)))) _ q1016 q1027
                                                          have q1029 := Oom.fuse_cancel _ _ _ _ _ _ q180 (Oom.L q999) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1030 := Oom.fuse_both _ _ _ _ _ _ q1029 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1031 := Oom.fuse_pos _ _ _ _ _ _ q1030 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1028)
                                                          have q1033 := fun (q1032 : Fin (Nat.card I)) => Nat.le_refl (width (Scale.Job c))
                                                          have q1034 := Oom.fuse_right _ _ _ _ _ _ q21 q24 (Int.ofNat 10128) (Int.negSucc 10127) rfl
                                                          have q1035 := Oom.fuse_left _ _ _ _ _ _ q1034 (Oom.L (width (Scale.Job c))) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1036 := Oom.fuse_cancel _ _ _ _ _ _ q1035 q1001 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q1037 := Oom.fuse_both _ _ _ _ _ _ q1036 Oom.dotU (Int.ofNat 0) (Int.ofNat 5) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
                                                          let q1038 := Scale.maxInputs c
                                                          let q1039 := Scale.keyBits c
                                                          have q1040 := @Finite.of_fintype (Fin q1039) (Fin.fintype q1039)
                                                          have q1042 := @instFinitePinForall _ _ _ q1040 (fun (q1041 : Fin q1039) => instFinitePinBool)
                                                          have q1043 := @Finite.of_fintype (Fin q1038) (Fin.fintype q1038)
                                                          let q1045 := Scale.pageCount c
                                                          let q1046 := Scale.extFill c + Scale.innerFill c
                                                          have q1047 := @instFinitePinProd _ _ _ _ (@instFinitePinFin q1045) (@instFinitePinFin q1046)
                                                          have q1048 := @instFinitePinForall _ _ _ q1043 (fun (q1044 : Fin q1038) => q1047)
                                                          have q1049 := @width_prod _ _ _ _ (@instFinitePinFin q1038) (@instFinitePinProd _ _ _ _ q1042 q1048)
                                                          let q1050 := width ((Fin q1039 → Bool) × (Fin q1038 → Fin q1045 × Fin q1046))
                                                          have q1051 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (width (Fin q1038) + q1050))
                                                          let q1052 := Oom.L (width (Fin q1038))
                                                          have q1053 := Oom.fuse_right _ _ _ _ _ _ q69 q50 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1054 := Oom.fuse_left _ _ _ _ _ _ q1053 q24 (Int.negSucc 10127) (Int.negSucc 10127) rfl
                                                          let q1055 := Oom.L c.M
                                                          have q1056 := Oom.fuse_right _ _ _ _ _ _ q1054 q1055 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1057 := Oom.fuse_cancel _ _ _ _ _ _ q1056 q1052 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1058 := Oom.fuse_both _ _ _ _ _ _ q1057 Oom.dotU (Int.negSucc 3) (Int.ofNat 7) (Int.ofNat 3) rfl
                                                          have q1059 := Oom.fuse_right _ _ _ _ _ _ q69 q58 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1060 := Oom.fuse_left _ _ _ _ _ _ q1059 q50 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1061 := Oom.fuse_left _ _ _ _ _ _ q1060 q24 (Int.negSucc 10127) (Int.negSucc 10127) rfl
                                                          have q1062 := Oom.fuse_cancel _ _ _ _ _ _ q1061 q1055 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1063 := Oom.fuse_both _ _ _ _ _ _ q1062 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) rfl
                                                          have q1064 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10128) (Int.ofNat 1)
                                                          have q1065 := Oom.fuse_left _ _ _ _ _ _ q1064 q58 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1066 := Oom.fuse_left _ _ _ _ _ _ q1065 q50 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1067 := Oom.fuse_right _ _ _ _ _ _ q1066 q22 (Int.negSucc 999999999999999999) (Int.negSucc 10127999999999999999999) rfl
                                                          have q1068 := Oom.fuse_cancel _ _ _ _ _ _ q1067 q24 (Int.negSucc 10127) (Int.ofNat 1) rfl
                                                          have q1069 := Oom.fuse_both _ _ _ _ _ _ q1068 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) rfl
                                                          have q1070 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10128000000000000000000) (Int.ofNat 1)
                                                          have q1071 := Oom.fuse_left _ _ _ _ _ _ q1070 q58 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1072 := Oom.fuse_both _ _ _ _ _ _ q1071 q50 (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 10127999999999999999999999999999999999998) rfl
                                                          have q1073 := Oom.fuse_cancel _ _ _ _ _ _ q1072 q22 (Int.negSucc 10127999999999999999999) (Int.ofNat 1) rfl
                                                          have q1074 := Oom.fuse_both _ _ _ _ _ _ q1073 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) rfl
                                                          have q1075 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10127999999999999999999999999999999999999) (Int.ofNat 1)
                                                          have q1076 := Oom.fuse_left _ _ _ _ _ _ q1075 q58 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1077 := Oom.fuse_right _ _ _ _ _ _ q1076 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 10127999999999999999999999999999999999998999999999999999999) rfl
                                                          have q1078 := Oom.fuse_cancel _ _ _ _ _ _ q1077 q50 (Int.negSucc 10127999999999999999999999999999999999998) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1079 := Oom.fuse_both _ _ _ _ _ _ q1078 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) rfl
                                                          have q1080 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10127999999999999999999999999999999999999000000000000000000) (Int.ofNat 1)
                                                          have q1081 := @Eq.refl ℤ (Int.negSucc 10127999999999999999999999999999999999998999999999999999999999999999999999999999999999999999998)
                                                          have q1082 := Oom.fuse_both _ _ _ _ _ _ q1080 q58 (Int.ofNat 1) (Int.negSucc 999999999999999999999999999999999999)
                                                            (Int.negSucc 10127999999999999999999999999999999999998999999999999999999999999999999999999999999999999999998) q1081
                                                          have q1083 := Oom.fuse_cancel _ _ _ _ _ _ q1082 (Oom.V c.R) (Int.negSucc 10127999999999999999999999999999999999998999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1084 := Oom.fuse_both _ _ _ _ _ _ q1083 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
                                                          have q1085 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10127999999999999999999999999999999999998999999999999999999999999999999999999999999999999999999)
                                                            (Int.ofNat 10127999999999999999999999999999999999998999999999999999999999999999999999999999999999999999998999999999999999997)
                                                          have q1086 := Oom.fuse_cancel _ _ _ _ _ _ q1085 q58 (Int.negSucc 10127999999999999999999999999999999999998999999999999999999999999999999999999999999999999999998) (Int.ofNat 1)
                                                            (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1087 := @Eq.refl ℤ (Int.negSucc 10127999999999999999999999999999999999998999999999999999999999999999999999999999999999999999998999999999999999996)
                                                          have q1088 := Oom.fuse_both _ _ _ _ _ _ q1086 Oom.dotU (Int.ofNat 3) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1087
                                                          have q1089 := Oom.fuse_pos _ _ _ _ _ _ q1088 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q77
                                                          have q1090 := Oom.fuse_pos _ _ _ _ _ _ q1084 rfl rfl rfl true _ q1089 q120
                                                          have q1091 := Oom.fuse_pos _ _ _ _ _ _ q1079 rfl rfl rfl true _ q1090 q135
                                                          have q1092 := Oom.fuse_pos _ _ _ _ _ _ q1074 rfl rfl rfl true _ q1091 q150
                                                          have q1093 := Oom.fuse_pos _ _ _ _ _ _ q1069 rfl rfl rfl true _ q1092 q165
                                                          have q1094 := Oom.fuse_right _ _ _ _ _ _ q21 q58 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1095 := Oom.fuse_left _ _ _ _ _ _ q1094 (Oom.L (2 ^ c.M) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1096 := Oom.fuse_cancel _ _ _ _ _ _ q1095 q1055 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q1097 := Oom.fuse_both _ _ _ _ _ _ q1096 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1098 := Oom.fuse_cancel _ _ _ _ _ _ q69 q58 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q1099 := Oom.fuse_cancel _ _ _ _ _ _ q1098 (Oom.L (2 ^ c.M) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1100 := Oom.fuse_both _ _ _ _ _ _ q1099 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q1101 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.M :))
                                                          have q1102 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.M)) (Oom.dot (Int.ofNat 1) q58 Oom.dotZ)) :) q1101
                                                          have q1103 := Oom.fuse_pos _ _ _ _ _ _ q1100 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1102
                                                          have q1104 := Oom.fuse_neg _ _ _ _ _ _ q1097 rfl rfl rfl false false q1103
                                                          have q1105 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1055 (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.M)) Oom.dotZ))) :) _
                                                            (Oom.Laws.L_leRow _ _ (Scale.M_upper c)) q1104
                                                          have q1106 := Oom.fuse_pos _ _ _ _ _ _ q1063 rfl rfl rfl true _ q1093 (Oom.FM.Forward.toHolds _ _ q1105)
                                                          have q1107 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@width_fin q1038))
                                                          have q1108 := Oom.fuse_right _ _ _ _ _ _ q21 q50 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1109 := Oom.fuse_right _ _ _ _ _ _ q1108 q1055 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          let q1110 := Oom.L (Nat.clog 2 q1038)
                                                          have q1111 := Oom.fuse_left _ _ _ _ _ _ q1109 q1110 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1112 := Oom.fuse_cancel _ _ _ _ _ _ q1111 q1052 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1113 := Oom.fuse_both _ _ _ _ _ _ q1112 Oom.dotU (Int.ofNat 0) (Int.ofNat 7) (Int.negSucc 6) rfl
                                                          have q1114 := Oom.fuse_cancel _ _ _ _ _ _ q69 q50 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q1115 := Oom.fuse_cancel _ _ _ _ _ _ q1114 q1055 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q1116 := Oom.fuse_cancel _ _ _ _ _ _ q1115 q1110 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1117 := Oom.fuse_both _ _ _ _ _ _ q1116 Oom.dotU (Int.negSucc 6) (Int.ofNat 7) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          let q1119 := Oom.L (Nat.clog 2 c.p * shield 128)
                                                          let q1120 := Oom.L (Nat.clog 2 c.p)
                                                          let q1121 := Oom.dot (Int.ofNat 1) q1120 Oom.dotZ
                                                          have q1124 := fun (q1118 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1119 (Oom.dot (Int.ofNat 1) (Oom.L (shield 128)) q1121)))) (q1122 : Oom.Miss false
                                                            (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1119 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1119 _ _ _
                                                            (@Oom.Order.step _ _ q1120 _ _ q1121 rfl) rfl) q1118) q1122
                                                          have q1125 := Oom.fuse_left _ _ _ _ _ _ q1109 q1120 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1126 := Oom.fuse_left _ _ _ _ _ _ q1125 (Oom.L (shield 128)) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                          have q1127 := Oom.fuse_cancel _ _ _ _ _ _ q1126 q1119 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1128 := Oom.fuse_both _ _ _ _ _ _ q1127 Oom.dotU (Int.ofNat 0) (Int.ofNat 7) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
                                                          have q1129 := Oom.fuse_left _ _ _ _ _ _ q69 q50 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q1130 := Oom.fuse_left _ _ _ _ _ _ q1129 q1055 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q1131 := Oom.fuse_left _ _ _ _ _ _ q1130 q1120 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1132 := Oom.fuse_cancel _ _ _ _ _ _ q1131 (Oom.L (shield 128)) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1133 := Oom.fuse_both _ _ _ _ _ _ q1132 Oom.dotU (Int.negSucc 6) (Int.ofNat 7) (Int.ofNat 0) rfl
                                                          have q1134 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (Oom.eq_le _ _ (Scale.p_eq c)))
                                                          have q1135 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.C.two c.dp))
                                                          have q1136 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.dp_eq c))
                                                          let q1138 := Oom.L (c.M * c.S)
                                                          have q1140 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (c.M * c.S))
                                                          have q1142 := fun (q1137 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1138 (Oom.dot (Int.ofNat 1) (Oom.L c.S) (Oom.dot (Int.ofNat 1) q1055 Oom.dotZ)))))
                                                            (q1139 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1138 Oom.dotZ))) => And.left q1140 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1138 _ _ _
                                                            (@Oom.Order.step _ _ q1055 _ _ _ rfl) rfl) q1137) q1139
                                                          have q1143 := Oom.fuse_cancel _ _ _ _ _ _ q1108 q1055 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1144 := Oom.fuse_left _ _ _ _ _ _ q1143 (Oom.L c.S) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1145 := Oom.fuse_cancel _ _ _ _ _ _ q1144 q1138 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1146 := Oom.fuse_both _ _ _ _ _ _ q1145 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1147 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.S_eq c))
                                                          have q1148 := Oom.fuse_left _ _ _ _ _ _ q1108 (Oom.L (2 ^ c.dS) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1149 := Oom.fuse_cancel _ _ _ _ _ _ q1148 (Oom.L c.S) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q1150 := Oom.fuse_both _ _ _ _ _ _ q1149 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1151 := Oom.fuse_cancel _ _ _ _ _ _ q1114 (Oom.L (2 ^ c.dS) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1152 := Oom.fuse_both _ _ _ _ _ _ q1151 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q1153 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dS :))
                                                          have q1154 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dS)) (Oom.dot (Int.ofNat 1) q50 Oom.dotZ)) :) q1153
                                                          have q1155 := Oom.fuse_pos _ _ _ _ _ _ q1152 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1154
                                                          have q1156 := Oom.fuse_neg _ _ _ _ _ _ q1150 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1155
                                                          have q1157 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.S) (Oom.dot (Int.ofNat 1) (Oom.L
                                                            (2 ^ c.dS)) Oom.dotZ))) :) _ q1147 q1156
                                                          have q1158 := Oom.fuse_cancel _ _ _ _ _ _ q1114 (Oom.L c.S) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1159 := Oom.fuse_both _ _ _ _ _ _ q1158 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q1160 := Oom.fuse_pos _ _ _ _ _ _ q1159 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1157)
                                                          have q1161 := Oom.fuse_neg _ _ _ _ _ _ q1146 rfl rfl rfl false false q1160
                                                          have q1162 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 20)
                                                          have q1163 := Oom.fuse_right _ _ _ _ _ _ q1162 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 49999999999999999) rfl
                                                          have q1164 := Oom.fuse_cancel _ _ _ _ _ _ q1163 q50 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q1165 := Oom.fuse_both _ _ _ _ _ _ q1164 Oom.dotU (Int.negSucc 59) (Int.ofNat 0) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 59))
                                                          have q1166 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 50000000000000000) (Int.ofNat 1)
                                                          have q1167 := Oom.fuse_right _ _ _ _ _ _ q1166 q58 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 49999999999999999999999999999999999999999999999999999) rfl
                                                          have q1168 := Oom.fuse_cancel _ _ _ _ _ _ q1167 (Oom.V c.R) (Int.negSucc 49999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1169 := Oom.fuse_both _ _ _ _ _ _ q1168 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                                          have q1170 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 50000000000000000000000000000000000000000000000000000)
                                                            (Int.ofNat 50000000000000000000000000000000000000000000000000000000000000000000003)
                                                          have q1171 := Oom.fuse_cancel _ _ _ _ _ _ q1170 q58 (Int.negSucc 49999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1172 := @Eq.refl ℤ (Int.negSucc 50000000000000000000000000000000000000000000000000000000000000000000002)
                                                          have q1173 := Oom.fuse_both _ _ _ _ _ _ q1171 Oom.dotU (Int.negSucc 2) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1172
                                                          have q1174 := Oom.fuse_pos _ _ _ _ _ _ q1173 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q77
                                                          have q1175 := Oom.fuse_pos _ _ _ _ _ _ q1169 rfl rfl rfl true _ q1174 q120
                                                          have q1176 := Oom.fuse_pos _ _ _ _ _ _ q1165 rfl rfl rfl true _ q1175 q135
                                                          have q1179 := fun (q1177 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1055 (Oom.dot (Int.negSucc 0) (Oom.L (shield 1000000000000000000)) Oom.dotZ)))) =>
                                                            Oom.Laws.L_leRow _ _ (Scale.M_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q1055 _ _ rfl) q1177)
                                                          have q1180 := Oom.fuse_left _ _ _ _ _ _ q21 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q1181 := Oom.fuse_cancel _ _ _ _ _ _ q1180 q1055 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1182 := Oom.fuse_both _ _ _ _ _ _ q1181 Oom.dotU (Int.ofNat 0) (Int.negSucc 58) (Int.ofNat 59) (@Eq.refl ℤ (Int.ofNat 59))
                                                          have q1183 := Oom.fuse_cancel _ _ _ _ _ _ q69 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q1184 := Oom.fuse_both _ _ _ _ _ _ q1183 Oom.dotU (Int.ofNat 59) (Int.negSucc 58) (Int.ofNat 0) rfl
                                                          have q1185 := Oom.Laws.L_num_lo _ _ (shield_eq 1000000000000000000) 59 rfl
                                                          have q1186 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 58) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 1000000000000000000)) Oom.dotZ)) q1185
                                                          have q1187 := Oom.fuse_pos _ _ _ _ _ _ q1184 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1186
                                                          have q1188 := Oom.fuse_neg _ _ _ _ _ _ q1182 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1187
                                                          have q1189 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1179 q1188)
                                                          have q1190 := Oom.fuse_cancel _ _ _ _ _ _ q1129 q1055 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q1191 := Oom.fuse_both _ _ _ _ _ _ q1190 Oom.dotU (Int.negSucc 0) (Int.negSucc 58) (Int.negSucc 59) rfl
                                                          have q1192 := Oom.fuse_pos _ _ _ _ _ _ q1191 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1176 q1189
                                                          have q1193 := Oom.fuse_cancel _ _ _ _ _ _ q1109 q1138 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q1194 := Oom.fuse_both _ _ _ _ _ _ q1193 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q1195 := Oom.fuse_neg _ _ _ _ _ _ q1194 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1192
                                                          have q1196 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1142 q1161 q1195)
                                                          have q1197 := Oom.fuse_cancel _ _ _ _ _ _ q1115 q1138 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1198 := Oom.fuse_both _ _ _ _ _ _ q1197 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1199 := Oom.fuse_pos _ _ _ _ _ _ q1198 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1196
                                                          have q1200 := Oom.fuse_left _ _ _ _ _ _ q1109 q1138 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1201 := Oom.fuse_cancel _ _ _ _ _ _ q1200 (Oom.L c.dp) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1202 := Oom.fuse_both _ _ _ _ _ _ q1201 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1203 := Oom.fuse_neg _ _ _ _ _ _ q1202 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1199
                                                          have q1204 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.dp) (Oom.dot (Int.ofNat 1) q1138 Oom.dotZ)))) _ q1136 q1203
                                                          have q1205 := Oom.fuse_cancel _ _ _ _ _ _ q1115 (Oom.L c.dp) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1206 := Oom.fuse_both _ _ _ _ _ _ q1205 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1207 := Oom.fuse_pos _ _ _ _ _ _ q1206 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1204)
                                                          let q1208 := Oom.L (Nat.clog 2 (2 ^ c.dp))
                                                          have q1209 := Oom.fuse_left _ _ _ _ _ _ q1109 (Oom.L c.dp) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1210 := Oom.fuse_cancel _ _ _ _ _ _ q1209 q1208 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1211 := Oom.fuse_both _ _ _ _ _ _ q1210 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1212 := Oom.fuse_neg _ _ _ _ _ _ q1211 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1207
                                                          have q1213 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1208 (Oom.dot (Int.ofNat 1) (Oom.L c.dp) Oom.dotZ)))) _ q1135 q1212
                                                          have q1214 := Oom.fuse_cancel _ _ _ _ _ _ q1115 q1208 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1215 := Oom.fuse_both _ _ _ _ _ _ q1214 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1216 := Oom.fuse_pos _ _ _ _ _ _ q1215 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1213)
                                                          have q1217 := Oom.fuse_left _ _ _ _ _ _ q1109 q1208 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1218 := Oom.fuse_cancel _ _ _ _ _ _ q1217 q1120 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1219 := Oom.fuse_both _ _ _ _ _ _ q1218 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1220 := Oom.fuse_neg _ _ _ _ _ _ q1219 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1216
                                                          have q1221 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1120 (Oom.dot (Int.ofNat 1) q1208 Oom.dotZ)))) _ q1134 q1220
                                                          have q1222 := Oom.fuse_cancel _ _ _ _ _ _ q1115 q1120 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1223 := Oom.fuse_both _ _ _ _ _ _ q1222 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1224 := Oom.fuse_pos _ _ _ _ _ _ q1223 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1221)
                                                          have q1225 := Oom.fuse_pos _ _ _ _ _ _ q1133 rfl rfl rfl true _ q1224 (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 128 (@shield_eq _) 7 (@Eq.refl Bool true)))
                                                          have q1226 := Oom.fuse_neg _ _ _ _ _ _ q1128 rfl rfl rfl false false q1225
                                                          have q1227 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                            (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000067)
                                                          have q1228 := Oom.fuse_cancel _ _ _ _ _ _ q1227 q58 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1229 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000066)
                                                          have q1230 := Oom.fuse_both _ _ _ _ _ _ q1228 Oom.dotU (Int.negSucc 66) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1229
                                                          have q1231 := Oom.fuse_pos _ _ _ _ _ _ q1230 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q77
                                                          have q1232 := Oom.fuse_right _ _ _ _ _ _ q507 q58 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                                                          have q1233 := Oom.fuse_cancel _ _ _ _ _ _ q1232 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1234 := Oom.fuse_both _ _ _ _ _ _ q1233 Oom.dotU (Int.negSucc 66) (Int.ofNat 0) (Int.negSucc 66) (@Eq.refl ℤ (Int.negSucc 66))
                                                          have q1235 := Oom.fuse_pos _ _ _ _ _ _ q1234 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1231 q120
                                                          have q1236 := Oom.fuse_right _ _ _ _ _ _ q69 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                                                          have q1237 := Oom.fuse_cancel _ _ _ _ _ _ q1236 q50 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q1238 := Oom.fuse_both _ _ _ _ _ _ q1237 Oom.dotU (Int.negSucc 66) (Int.ofNat 0) (Int.negSucc 66) (@Eq.refl ℤ (Int.negSucc 66))
                                                          have q1239 := Oom.fuse_pos _ _ _ _ _ _ q1238 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1235 q135
                                                          have q1240 := Oom.fuse_both _ _ _ _ _ _ q1190 Oom.dotU (Int.negSucc 7) (Int.negSucc 58) (Int.negSucc 66) rfl
                                                          have q1241 := Oom.fuse_pos _ _ _ _ _ _ q1240 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1239 q1189
                                                          have q1242 := Oom.fuse_cancel _ _ _ _ _ _ q1109 q1119 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q1243 := Oom.fuse_both _ _ _ _ _ _ q1242 Oom.dotU (Int.negSucc 0) (Int.ofNat 7) (Int.negSucc 7) (@Eq.refl ℤ (Int.negSucc 7))
                                                          have q1244 := Oom.fuse_neg _ _ _ _ _ _ q1243 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1241
                                                          have q1245 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1124 q1226 q1244)
                                                          have q1246 := Oom.fuse_cancel _ _ _ _ _ _ q1115 q1119 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1247 := Oom.fuse_both _ _ _ _ _ _ q1246 Oom.dotU (Int.negSucc 6) (Int.ofNat 7) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1248 := Oom.fuse_pos _ _ _ _ _ _ q1247 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1245
                                                          let q1249 := Oom.L (Nat.clog 2 (c.p ^ shield 128))
                                                          have q1250 := Oom.fuse_left _ _ _ _ _ _ q1109 q1119 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1251 := Oom.fuse_cancel _ _ _ _ _ _ q1250 q1249 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1252 := Oom.fuse_both _ _ _ _ _ _ q1251 Oom.dotU (Int.ofNat 0) (Int.ofNat 7) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
                                                          have q1253 := Oom.fuse_neg _ _ _ _ _ _ q1252 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1248
                                                          have q1254 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1249 (Oom.dot (Int.ofNat 1) q1119 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _
                                                            (@Oom.C.pow _ _)) q1253
                                                          have q1255 := Oom.fuse_cancel _ _ _ _ _ _ q1115 q1249 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1256 := Oom.fuse_both _ _ _ _ _ _ q1255 Oom.dotU (Int.negSucc 6) (Int.ofNat 7) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1257 := Oom.fuse_pos _ _ _ _ _ _ q1256 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1254)
                                                          have q1258 := Oom.fuse_left _ _ _ _ _ _ q1109 q1249 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1259 := Oom.fuse_cancel _ _ _ _ _ _ q1258 q1110 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1260 := Oom.fuse_both _ _ _ _ _ _ q1259 Oom.dotU (Int.ofNat 0) (Int.ofNat 7) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
                                                          have q1261 := Oom.fuse_neg _ _ _ _ _ _ q1260 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1257
                                                          have q1262 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1110 (Oom.dot (Int.ofNat 1) q1249 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _
                                                            (@Oom.Push.cLog q1038 _ (@Oom.eq_le q1038 _ rfl))) q1261
                                                          have q1263 := Oom.fuse_pos _ _ _ _ _ _ q1117 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1262)
                                                          have q1264 := Oom.fuse_neg _ _ _ _ _ _ q1113 rfl rfl rfl false false q1263
                                                          have q1265 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1052 (Oom.dot (Int.ofNat 1) q1110 Oom.dotZ)))) _ q1107 q1264
                                                          have q1266 := Oom.fuse_pos _ _ _ _ _ _ q1058 rfl rfl rfl true _ q1106 (Oom.FM.Forward.toHolds _ _ q1265)
                                                          have q1267 := Oom.fuse_left _ _ _ _ _ _ q1034 q1052 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          let q1268 := Oom.L (width (Fin q1038) + q1050)
                                                          have q1269 := Oom.fuse_cancel _ _ _ _ _ _ q1267 q1268 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q1270 := Oom.fuse_both _ _ _ _ _ _ q1269 Oom.dotU (Int.ofNat 1) (Int.ofNat 5) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                                                          have q1271 := Oom.fuse_neg _ _ _ _ _ _ q1270 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1266
                                                          let q1272 := width (Fin q1039 → Bool)
                                                          let q1273 := width (Fin q1038 → Fin q1045 × Fin q1046)
                                                          have q1274 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q1272 + q1273))
                                                          have q1275 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9616) (Int.ofNat 1)
                                                          have q1276 := Oom.fuse_right _ _ _ _ _ _ q1275 q22 (Int.negSucc 999999999999999999) (Int.negSucc 9615999999999999999999) rfl
                                                          have q1277 := Oom.fuse_cancel _ _ _ _ _ _ q1276 q24 (Int.negSucc 9615) (Int.ofNat 1) rfl
                                                          have q1278 := Oom.fuse_both _ _ _ _ _ _ q1277 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                                          have q1279 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9616000000000000000000) (Int.ofNat 1)
                                                          have q1280 := Oom.fuse_right _ _ _ _ _ _ q1279 q50 (Int.negSucc 999999999999999999) (Int.negSucc 9615999999999999999999999999999999999999) rfl
                                                          have q1281 := Oom.fuse_cancel _ _ _ _ _ _ q1280 q22 (Int.negSucc 9615999999999999999999) (Int.ofNat 1) rfl
                                                          have q1282 := Oom.fuse_both _ _ _ _ _ _ q1281 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                                          have q1283 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9616000000000000000000000000000000000000) (Int.ofNat 1)
                                                          have q1284 := Oom.fuse_right _ _ _ _ _ _ q1283 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 9615999999999999999999999999999999999999999999999999999999) rfl
                                                          have q1285 := Oom.fuse_cancel _ _ _ _ _ _ q1284 q50 (Int.negSucc 9615999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1286 := Oom.fuse_both _ _ _ _ _ _ q1285 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                                          have q1287 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9616000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                                                          have q1288 := @Eq.refl ℤ (Int.negSucc 9615999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                          have q1289 := Oom.fuse_right _ _ _ _ _ _ q1287 q58 (Int.negSucc 999999999999999999999999999999999999)
                                                            (Int.negSucc 9615999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q1288
                                                          have q1290 := Oom.fuse_cancel _ _ _ _ _ _ q1289 (Oom.V c.R) (Int.negSucc 9615999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1291 := Oom.fuse_both _ _ _ _ _ _ q1290 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                                          have q1292 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9616000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                            (Int.ofNat 9616000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003)
                                                          have q1293 := Oom.fuse_cancel _ _ _ _ _ _ q1292 q58 (Int.negSucc 9615999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1)
                                                            (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1294 := @Eq.refl ℤ (Int.negSucc 9616000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002)
                                                          have q1295 := Oom.fuse_both _ _ _ _ _ _ q1293 Oom.dotU (Int.negSucc 2) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1294
                                                          have q1296 := Oom.fuse_pos _ _ _ _ _ _ q1295 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q77
                                                          have q1297 := Oom.fuse_pos _ _ _ _ _ _ q1291 rfl rfl rfl true _ q1296 q120
                                                          have q1298 := Oom.fuse_pos _ _ _ _ _ _ q1286 rfl rfl rfl true _ q1297 q135
                                                          have q1299 := Oom.fuse_pos _ _ _ _ _ _ q1282 rfl rfl rfl true _ q1298 q150
                                                          have q1300 := Oom.fuse_pos _ _ _ _ _ _ q1278 rfl rfl rfl true _ q1299 q165
                                                          have q1301 := @width_pi _ _ _ q1040 (fun (q1041 : Fin q1039) => instFinitePinBool)
                                                          have q1302 := Oom.fuse_right _ _ _ _ _ _ q21 q24 (Int.ofNat 512) (Int.negSucc 511) rfl
                                                          have q1303 := Oom.fuse_left _ _ _ _ _ _ q1302 (Oom.L (tally fun (i : Fin q1039) => width Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1304 := Oom.fuse_cancel _ _ _ _ _ _ q1303 (Oom.L q1272) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q1305 := Oom.fuse_both _ _ _ _ _ _ q1304 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1306 := @Eq.refl ℕ (@Finset.sum (Fin q1039) ℕ _ (@univ (Fin q1039) (Fintype.ofFinite (Fin q1039))) (fun i => width Bool))
                                                          have q1307 := Oom.eq_le (tally fun (i : Fin q1039) => width Bool) _ q1306
                                                          let q1309 := Oom.L (Nat.card (Fin q1039) * peak fun (i : Fin q1039) => width Bool)
                                                          have q1312 := fun (q1308 : Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) q1309 (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L (peak fun
                                                            (i : Fin q1039) => width Bool)) (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L (Nat.card (Fin q1039))) Oom.dotZ))))) (q1310 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                                            (Int.negSucc 0) q1309 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1309 _ _ _
                                                            (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q1308) q1310
                                                          have q1313 := Oom.fuse_left _ _ _ _ _ _ q1302 (Oom.L (Nat.card (Fin q1039))) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1314 := Oom.fuse_left _ _ _ _ _ _ q1313 (Oom.L (peak fun (i : Fin q1039) => width Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1315 := Oom.fuse_cancel _ _ _ _ _ _ q1314 q1309 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1316 := Oom.fuse_both _ _ _ _ _ _ q1315 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1317 := Oom.fuse_left _ _ _ _ _ _ q69 q24 (Int.negSucc 511) (Int.negSucc 511) rfl
                                                          have q1318 := Oom.fuse_left _ _ _ _ _ _ q1317 (Oom.L (Nat.card (Fin q1039))) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1319 := Oom.fuse_cancel _ _ _ _ _ _ q1318 (Oom.L (peak fun (i : Fin q1039) => width Bool)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1320 := Oom.fuse_both _ _ _ _ _ _ q1319 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1321 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin q1039))
                                                          have q1322 := Oom.eq_le q1039 _ (@Eq.refl ℕ (c.p ^ shield 512 :))
                                                          have q1323 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.p ^ shield 512 :)) _ (shield_eq 512) (@Eq.refl Bool true)
                                                          have q1324 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 512)
                                                          have q1325 := Oom.fuse_right _ _ _ _ _ _ q1324 q24 (Int.ofNat 512) (Int.negSucc 0) rfl
                                                          have q1326 := Oom.fuse_left _ _ _ _ _ _ q1325 q440 (Int.ofNat 512) (Int.ofNat 1) rfl
                                                          let q1327 := Oom.L (c.p ^ shield 512)
                                                          have q1328 := Oom.fuse_cancel _ _ _ _ _ _ q1326 q1327 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q1329 := Oom.fuse_both _ _ _ _ _ _ q1328 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q1330 := Oom.fuse_neg _ _ _ _ _ _ q1329 rfl rfl rfl false false q460
                                                          have q1331 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 512) (Int.ofNat 1)
                                                          have q1332 := Oom.fuse_right _ _ _ _ _ _ q1331 q22 (Int.negSucc 999999999999999999) (Int.negSucc 511999999999999999999) rfl
                                                          have q1333 := Oom.fuse_cancel _ _ _ _ _ _ q1332 q24 (Int.negSucc 511) (Int.ofNat 1) rfl
                                                          have q1334 := Oom.fuse_both _ _ _ _ _ _ q1333 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q1335 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 512000000000000000000) (Int.ofNat 1)
                                                          have q1336 := Oom.fuse_right _ _ _ _ _ _ q1335 q50 (Int.negSucc 999999999999999999) (Int.negSucc 511999999999999999999999999999999999999) rfl
                                                          have q1337 := Oom.fuse_cancel _ _ _ _ _ _ q1336 q22 (Int.negSucc 511999999999999999999) (Int.ofNat 1) rfl
                                                          have q1338 := Oom.fuse_both _ _ _ _ _ _ q1337 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q1339 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 512000000000000000000000000000000000000) (Int.ofNat 1)
                                                          have q1340 := Oom.fuse_right _ _ _ _ _ _ q1339 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 511999999999999999999999999999999999999999999999999999999) rfl
                                                          have q1341 := Oom.fuse_cancel _ _ _ _ _ _ q1340 q50 (Int.negSucc 511999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1342 := Oom.fuse_both _ _ _ _ _ _ q1341 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q1343 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 512000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                                                          have q1344 := @Eq.refl ℤ (Int.negSucc 511999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                          have q1345 := Oom.fuse_right _ _ _ _ _ _ q1343 q58 (Int.negSucc 999999999999999999999999999999999999)
                                                            (Int.negSucc 511999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q1344
                                                          have q1346 := Oom.fuse_cancel _ _ _ _ _ _ q1345 (Oom.V c.R) (Int.negSucc 511999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1347 := Oom.fuse_both _ _ _ _ _ _ q1346 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q1348 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                            (Int.ofNat 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                          have q1349 := Oom.fuse_cancel _ _ _ _ _ _ q1348 q58 (Int.negSucc 511999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1)
                                                            (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1350 := @Eq.refl ℤ (Int.negSucc 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                          have q1351 := Oom.fuse_both _ _ _ _ _ _ q1349 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1350
                                                          have q1352 := Oom.fuse_pos _ _ _ _ _ _ q1351 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q77
                                                          have q1353 := Oom.fuse_pos _ _ _ _ _ _ q1347 rfl rfl rfl true _ q1352 q120
                                                          have q1354 := Oom.fuse_pos _ _ _ _ _ _ q1342 rfl rfl rfl true _ q1353 q135
                                                          have q1355 := Oom.fuse_pos _ _ _ _ _ _ q1338 rfl rfl rfl true _ q1354 q150
                                                          have q1356 := Oom.fuse_pos _ _ _ _ _ _ q1334 rfl rfl rfl true _ q1355 q165
                                                          have q1357 := Oom.fuse_cancel _ _ _ _ _ _ q1302 q1327 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q1358 := Oom.fuse_both _ _ _ _ _ _ q1357 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                          have q1359 := Oom.fuse_neg _ _ _ _ _ _ q1358 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1356
                                                          have q1360 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1327 (Oom.dot (Int.ofNat 512) q440 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                            (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1327 Oom.dotZ))) _ q1323 q1330 q1359
                                                          have q1361 := Oom.fuse_cancel _ _ _ _ _ _ q69 q24 (Int.negSucc 511) (Int.ofNat 512) rfl
                                                          have q1362 := Oom.fuse_cancel _ _ _ _ _ _ q1361 q1327 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1363 := Oom.fuse_both _ _ _ _ _ _ q1362 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q1364 := Oom.fuse_pos _ _ _ _ _ _ q1363 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1360)
                                                          have q1365 := Oom.fuse_left _ _ _ _ _ _ q1302 q1327 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1366 := Oom.fuse_cancel _ _ _ _ _ _ q1365 (Oom.L q1039) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q1367 := Oom.fuse_both _ _ _ _ _ _ q1366 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1368 := Oom.fuse_neg _ _ _ _ _ _ q1367 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1364
                                                          have q1369 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q1039) (Oom.dot (Int.ofNat 1) q1327 Oom.dotZ)))) _
                                                            (Oom.Laws.L_leRow _ _ q1322) q1368
                                                          have q1370 := Oom.fuse_cancel _ _ _ _ _ _ q1361 (Oom.L q1039) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1371 := Oom.fuse_both _ _ _ _ _ _ q1370 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q1372 := Oom.fuse_pos _ _ _ _ _ _ q1371 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1369)
                                                          have q1373 := Oom.fuse_left _ _ _ _ _ _ q1302 (Oom.L q1039) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1374 := Oom.fuse_cancel _ _ _ _ _ _ q1373 (Oom.L (Nat.card (Fin q1039))) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q1375 := Oom.fuse_both _ _ _ _ _ _ q1374 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1376 := Oom.fuse_neg _ _ _ _ _ _ q1375 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1372
                                                          have q1377 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card (Fin q1039))) (Oom.dot (Int.ofNat 1)
                                                            (Oom.L q1039) Oom.dotZ)))) _ q1321 q1376
                                                          have q1378 := Oom.fuse_cancel _ _ _ _ _ _ q1361 (Oom.L (Nat.card (Fin q1039))) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1379 := Oom.fuse_both _ _ _ _ _ _ q1378 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q1380 := Oom.fuse_pos _ _ _ _ _ _ q1379 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1377)
                                                          have q1382 := fun (q1381 : Fin q1039) => Nat.le_refl (width Bool)
                                                          have q1383 := Oom.fuse_cancel _ _ _ _ _ _ q69 (Oom.L (width Bool)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1384 := Oom.fuse_both _ _ _ _ _ _ q1383 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q1385 := Oom.fuse_left _ _ _ _ _ _ q21 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1386 := Oom.fuse_cancel _ _ _ _ _ _ q1385 (Oom.L (width Bool)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q1387 := Oom.fuse_both _ _ _ _ _ _ q1386 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q1388 := Oom.fuse_cancel _ _ _ _ _ _ q69 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1389 := Oom.fuse_both _ _ _ _ _ _ q1388 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q1390 := Oom.fuse_pos _ _ _ _ _ _ q1389 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 1 rfl 0 (@Eq.refl Bool true)))
                                                          have q1391 := Oom.fuse_neg _ _ _ _ _ _ q1387 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1390
                                                          have q1392 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (width Bool)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _
                                                            (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ width_bool)) q1391
                                                          have q1393 := Oom.fuse_pos _ _ _ _ _ _ q1384 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1392)
                                                          have q1394 := Oom.fuse_left _ _ _ _ _ _ q21 (Oom.L (width Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1395 := Oom.fuse_cancel _ _ _ _ _ _ q1394 (Oom.L (peak fun (i : Fin q1039) => width Bool)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q1396 := Oom.fuse_both _ _ _ _ _ _ q1395 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q1397 := Oom.fuse_neg _ _ _ _ _ _ q1396 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1393
                                                          have q1398 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) (Oom.L (peak fun (i : Fin q1039) => width Bool))
                                                            (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L (width Bool)) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (peak_le q1382)) q1397
                                                          have q1399 := Oom.fuse_pos _ _ _ _ _ _ q1320 rfl rfl rfl true _ q1380 (Oom.FM.Forward.toHolds _ _ q1398)
                                                          have q1400 := Oom.fuse_neg _ _ _ _ _ _ q1316 rfl rfl rfl false false q1399
                                                          have q1401 := Oom.FM.Forward.lift2 _ _ _ q1312 q1400 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q1302 q1309 _ _ (@Eq.refl ℤ
                                                            (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1356)
                                                          have q1402 := Oom.fuse_cancel _ _ _ _ _ _ q1361 q1309 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1403 := Oom.fuse_both _ _ _ _ _ _ q1402 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q1404 := Oom.fuse_pos _ _ _ _ _ _ q1403 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1401)
                                                          have q1405 := Oom.fuse_left _ _ _ _ _ _ q1302 q1309 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1406 := Oom.fuse_cancel _ _ _ _ _ _ q1405 (@Oom.L (@Finset.sum (Fin q1039) ℕ _ (@univ (Fin q1039) (Fintype.ofFinite (Fin q1039))) (fun i => width Bool))) (Int.negSucc 0)
                                                            (Int.negSucc 0) rfl
                                                          have q1407 := Oom.fuse_both _ _ _ _ _ _ q1406 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1408 := Oom.fuse_neg _ _ _ _ _ _ q1407 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1404
                                                          have q1409 := @Oom.sum_bound (Fin q1039) (Fintype.ofFinite (Fin q1039)) (fun i => width Bool)
                                                          have q1410 := Oom.FM.Forward.lift1 (@Oom.Miss false (@Oom.dot (Int.ofNat 0) Oom.dotU (@Oom.dot (Int.negSucc 0) (@Oom.L (@Finset.sum (Fin q1039) ℕ _ (@univ (Fin q1039)
                                                            (Fintype.ofFinite (Fin q1039))) (fun i => width Bool))) (Oom.dot (Int.ofNat 1) q1309 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q1409) q1408
                                                          have q1411 := Oom.fuse_cancel _ _ _ _ _ _ q1361 (@Oom.L (@Finset.sum (Fin q1039) ℕ _ (@univ (Fin q1039) (Fintype.ofFinite (Fin q1039))) (fun i => width Bool))) (Int.ofNat 1)
                                                            (Int.negSucc 0) rfl
                                                          have q1412 := Oom.fuse_both _ _ _ _ _ _ q1411 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q1413 := Oom.fuse_pos _ _ _ _ _ _ q1412 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1410)
                                                          have q1414 := Oom.fuse_left _ _ _ _ _ _ q1302 (@Oom.L (@Finset.sum (Fin q1039) ℕ _ (@univ (Fin q1039) (Fintype.ofFinite (Fin q1039))) (fun i => width Bool))) (Int.ofNat 1)
                                                            (Int.ofNat 1) rfl
                                                          have q1415 := Oom.fuse_cancel _ _ _ _ _ _ q1414 (Oom.L (tally fun (i : Fin q1039) => width Bool)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q1416 := Oom.fuse_both _ _ _ _ _ _ q1415 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1417 := Oom.fuse_neg _ _ _ _ _ _ q1416 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1413
                                                          have q1418 := Oom.FM.Forward.lift1 (@Oom.Miss false (@Oom.dot (Int.ofNat 0) Oom.dotU (@Oom.dot (Int.negSucc 0) (Oom.L (tally fun (i : Fin q1039) => width Bool)) (@Oom.dot
                                                            (Int.ofNat 1) (@Oom.L (@Finset.sum (Fin q1039) ℕ _ (@univ (Fin q1039) (Fintype.ofFinite (Fin q1039))) (fun i => width Bool))) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q1307) q1417
                                                          have q1419 := Oom.fuse_cancel _ _ _ _ _ _ q1361 (Oom.L (tally fun (i : Fin q1039) => width Bool)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1420 := Oom.fuse_both _ _ _ _ _ _ q1419 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q1421 := Oom.fuse_pos _ _ _ _ _ _ q1420 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1418)
                                                          have q1422 := Oom.fuse_neg _ _ _ _ _ _ q1305 rfl rfl rfl false false q1421
                                                          have q1423 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) (Oom.L q1272) (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L
                                                            (tally fun (i : Fin q1039) => width Bool)) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q1301)) q1422
                                                          have q1424 := Oom.fuse_both _ _ _ _ _ _ q69 q24 (Int.negSucc 10127) (Int.ofNat 512) (Int.negSucc 9615) rfl
                                                          have q1425 := Oom.fuse_cancel _ _ _ _ _ _ q1424 (Oom.L q1272) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1426 := Oom.fuse_both _ _ _ _ _ _ q1425 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) rfl
                                                          have q1427 := Oom.fuse_pos _ _ _ _ _ _ q1426 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1300 (Oom.FM.Forward.toHolds _ _ q1423)
                                                          have q1428 := Oom.fuse_left _ _ _ _ _ _ q1034 (Oom.L q1272) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          let q1429 := Oom.L (q1272 + q1273)
                                                          have q1430 := Oom.fuse_cancel _ _ _ _ _ _ q1428 q1429 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q1431 := Oom.fuse_both _ _ _ _ _ _ q1430 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                                          have q1432 := Oom.fuse_neg _ _ _ _ _ _ q1431 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1427
                                                          let q1434 := width (Fin q1045 × Fin q1046)
                                                          let q1435 := peak fun (i : Fin q1038) => q1434
                                                          let q1436 := Oom.L (Nat.card (Fin q1038) * q1435)
                                                          let q1437 := Oom.L q1435
                                                          have q1440 := fun (q1433 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1436 (Oom.dot (Int.ofNat 1) q1437 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card
                                                            (Fin q1038))) Oom.dotZ))))) (q1438 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1436 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ q1435 _ rfl)
                                                            (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1436 _ _ _ (@Oom.Order.step _ _ _ q1437 _ _ rfl) rfl) q1433) q1438
                                                          have q1441 := Oom.fuse_left _ _ _ _ _ _ q1034 (Oom.L (Nat.card (Fin q1038))) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1442 := Oom.fuse_left _ _ _ _ _ _ q1441 q1437 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1443 := Oom.fuse_cancel _ _ _ _ _ _ q1442 q1436 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1444 := Oom.fuse_both _ _ _ _ _ _ q1443 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                                          have q1445 := Oom.fuse_both _ _ _ _ _ _ q69 q24 (Int.negSucc 10127) (Int.ofNat 10000) (Int.negSucc 127) rfl
                                                          have q1446 := Oom.fuse_left _ _ _ _ _ _ q1445 (Oom.L (Nat.card (Fin q1038))) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1447 := Oom.fuse_cancel _ _ _ _ _ _ q1446 q1437 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1448 := Oom.fuse_both _ _ _ _ _ _ q1447 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1449 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin q1038))
                                                          have q1450 := Oom.fuse_right _ _ _ _ _ _ q21 q24 (Int.ofNat 128) (Int.negSucc 127) rfl
                                                          have q1451 := Oom.fuse_left _ _ _ _ _ _ q1450 (Oom.L q1038) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1452 := Oom.fuse_cancel _ _ _ _ _ _ q1451 (Oom.L (Nat.card (Fin q1038))) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q1453 := Oom.fuse_both _ _ _ _ _ _ q1452 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1454 := Oom.eq_le q1038 _ (@Eq.refl ℕ (c.p ^ shield 128 :))
                                                          have q1455 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.p ^ shield 128 :)) _ (shield_eq 128) (@Eq.refl Bool true)
                                                          have q1456 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 128)
                                                          have q1457 := Oom.fuse_right _ _ _ _ _ _ q1456 q24 (Int.ofNat 128) (Int.negSucc 0) rfl
                                                          have q1458 := Oom.fuse_left _ _ _ _ _ _ q1457 q440 (Int.ofNat 128) (Int.ofNat 1) rfl
                                                          let q1459 := Oom.L (c.p ^ shield 128)
                                                          have q1460 := Oom.fuse_cancel _ _ _ _ _ _ q1458 q1459 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q1461 := Oom.fuse_both _ _ _ _ _ _ q1460 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q1462 := Oom.fuse_neg _ _ _ _ _ _ q1461 rfl rfl rfl false false q460
                                                          have q1463 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 128) (Int.ofNat 1)
                                                          have q1464 := Oom.fuse_right _ _ _ _ _ _ q1463 q22 (Int.negSucc 999999999999999999) (Int.negSucc 127999999999999999999) rfl
                                                          have q1465 := Oom.fuse_cancel _ _ _ _ _ _ q1464 q24 (Int.negSucc 127) (Int.ofNat 1) rfl
                                                          have q1466 := Oom.fuse_both _ _ _ _ _ _ q1465 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q1467 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 128000000000000000000) (Int.ofNat 1)
                                                          have q1468 := Oom.fuse_right _ _ _ _ _ _ q1467 q50 (Int.negSucc 999999999999999999) (Int.negSucc 127999999999999999999999999999999999999) rfl
                                                          have q1469 := Oom.fuse_cancel _ _ _ _ _ _ q1468 q22 (Int.negSucc 127999999999999999999) (Int.ofNat 1) rfl
                                                          have q1470 := Oom.fuse_both _ _ _ _ _ _ q1469 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q1471 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 128000000000000000000000000000000000000) (Int.ofNat 1)
                                                          have q1472 := Oom.fuse_right _ _ _ _ _ _ q1471 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 127999999999999999999999999999999999999999999999999999999) rfl
                                                          have q1473 := Oom.fuse_cancel _ _ _ _ _ _ q1472 q50 (Int.negSucc 127999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1474 := Oom.fuse_both _ _ _ _ _ _ q1473 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q1475 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 128000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                                                          have q1476 := @Eq.refl ℤ (Int.negSucc 127999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                          have q1477 := Oom.fuse_right _ _ _ _ _ _ q1475 q58 (Int.negSucc 999999999999999999999999999999999999)
                                                            (Int.negSucc 127999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q1476
                                                          have q1478 := Oom.fuse_cancel _ _ _ _ _ _ q1477 (Oom.V c.R) (Int.negSucc 127999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1479 := Oom.fuse_both _ _ _ _ _ _ q1478 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q1480 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 128000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                            (Int.ofNat 128000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                          have q1481 := Oom.fuse_cancel _ _ _ _ _ _ q1480 q58 (Int.negSucc 127999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1)
                                                            (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1482 := @Eq.refl ℤ (Int.negSucc 128000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                          have q1483 := Oom.fuse_both _ _ _ _ _ _ q1481 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1482
                                                          have q1484 := Oom.fuse_pos _ _ _ _ _ _ q1483 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q77
                                                          have q1485 := Oom.fuse_pos _ _ _ _ _ _ q1479 rfl rfl rfl true _ q1484 q120
                                                          have q1486 := Oom.fuse_pos _ _ _ _ _ _ q1474 rfl rfl rfl true _ q1485 q135
                                                          have q1487 := Oom.fuse_pos _ _ _ _ _ _ q1470 rfl rfl rfl true _ q1486 q150
                                                          have q1488 := Oom.fuse_pos _ _ _ _ _ _ q1466 rfl rfl rfl true _ q1487 q165
                                                          have q1489 := Oom.fuse_cancel _ _ _ _ _ _ q1450 q1459 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q1490 := Oom.fuse_both _ _ _ _ _ _ q1489 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                          have q1491 := Oom.fuse_neg _ _ _ _ _ _ q1490 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1488
                                                          have q1492 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1459 (Oom.dot (Int.ofNat 128) q440 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                            (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1459 Oom.dotZ))) _ q1455 q1462 q1491
                                                          have q1493 := Oom.fuse_cancel _ _ _ _ _ _ q69 q24 (Int.negSucc 127) (Int.ofNat 128) rfl
                                                          have q1494 := Oom.fuse_cancel _ _ _ _ _ _ q1493 q1459 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1495 := Oom.fuse_both _ _ _ _ _ _ q1494 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q1496 := Oom.fuse_pos _ _ _ _ _ _ q1495 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1492)
                                                          have q1497 := Oom.fuse_left _ _ _ _ _ _ q1450 q1459 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1498 := Oom.fuse_cancel _ _ _ _ _ _ q1497 (Oom.L q1038) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q1499 := Oom.fuse_both _ _ _ _ _ _ q1498 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1500 := Oom.fuse_neg _ _ _ _ _ _ q1499 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1496
                                                          have q1501 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q1038) (Oom.dot (Int.ofNat 1) q1459 Oom.dotZ)))) _
                                                            (Oom.Laws.L_leRow _ _ q1454) q1500
                                                          have q1502 := Oom.fuse_cancel _ _ _ _ _ _ q1493 (Oom.L q1038) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1503 := Oom.fuse_both _ _ _ _ _ _ q1502 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q1504 := Oom.fuse_pos _ _ _ _ _ _ q1503 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1501)
                                                          have q1505 := Oom.fuse_neg _ _ _ _ _ _ q1453 rfl rfl rfl false false q1504
                                                          have q1506 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card (Fin q1038))) (Oom.dot (Int.ofNat 1)
                                                            (Oom.L q1038) Oom.dotZ)))) _ q1449 q1505
                                                          have q1507 := Oom.fuse_cancel _ _ _ _ _ _ q1493 (Oom.L (Nat.card (Fin q1038))) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1508 := Oom.fuse_both _ _ _ _ _ _ q1507 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q1509 := Oom.fuse_pos _ _ _ _ _ _ q1508 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1506)
                                                          have q1511 := peak_le (fun (q1510 : Fin q1038) => Nat.le_refl q1434)
                                                          have q1512 := @Eq.refl ℕ (width (Fin q1045) + width (Fin q1046))
                                                          have q1513 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@width_fin q1045))
                                                          let q1514 := Nat.clog 2 (2 * c.k)
                                                          let q1515 := c.P / c.q
                                                          let q1516 := Nat.clog 2 (q1515 / c.T)
                                                          have q1517 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q1514 + q1516))
                                                          have q1518 := Oom.fuse_left _ _ _ _ _ _ q462 q58 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1519 := Oom.fuse_right _ _ _ _ _ _ q1518 q22 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999) rfl
                                                          have q1520 := Oom.fuse_cancel _ _ _ _ _ _ q1519 q24 (Int.negSucc 9999) (Int.ofNat 1) rfl
                                                          have q1521 := Oom.fuse_both _ _ _ _ _ _ q1520 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1522 := Oom.fuse_left _ _ _ _ _ _ q466 q58 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1523 := Oom.fuse_right _ _ _ _ _ _ q1522 q50 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999999999999999999999) rfl
                                                          have q1524 := Oom.fuse_cancel _ _ _ _ _ _ q1523 q22 (Int.negSucc 9999999999999999999999) (Int.ofNat 1) rfl
                                                          have q1525 := Oom.fuse_both _ _ _ _ _ _ q1524 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1526 := Oom.fuse_left _ _ _ _ _ _ q470 q58 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1527 := Oom.fuse_right _ _ _ _ _ _ q1526 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999999999999999999999999999999999999999) rfl
                                                          have q1528 := Oom.fuse_cancel _ _ _ _ _ _ q1527 q50 (Int.negSucc 9999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1529 := Oom.fuse_both _ _ _ _ _ _ q1528 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1530 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000000000000000000000000000000000000000)
                                                            (Int.ofNat 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                          have q1531 := @Eq.refl ℤ (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998)
                                                          have q1532 := Oom.fuse_both _ _ _ _ _ _ q1530 q58 (Int.ofNat 1) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 0) q1531
                                                          have q1533 := Oom.fuse_cancel _ _ _ _ _ _ q1532 (Oom.V c.R) (Int.negSucc 9999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1534 := Oom.fuse_both _ _ _ _ _ _ q1533 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1535 := Oom.fuse_pos _ _ _ _ _ _ q1534 rfl rfl rfl true _ (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q228 q58 _ _ (@Eq.refl ℤ
                                                            (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg true (Int.negSucc 0) rfl) q77) q120
                                                          have q1536 := Oom.fuse_pos _ _ _ _ _ _ q1529 rfl rfl rfl true _ q1535 q135
                                                          have q1537 := Oom.fuse_pos _ _ _ _ _ _ q1525 rfl rfl rfl true _ q1536 q150
                                                          have q1538 := Oom.fuse_pos _ _ _ _ _ _ q1521 rfl rfl rfl true _ q1537 q165
                                                          have q1539 := Oom.fuse_left _ _ _ _ _ _ q1059 q24 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                                          have q1540 := Oom.fuse_cancel _ _ _ _ _ _ q1539 q1055 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1541 := Oom.fuse_both _ _ _ _ _ _ q1540 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1542 := Oom.fuse_pos _ _ _ _ _ _ q1541 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1538 (Oom.FM.Forward.toHolds _ _ q1105)
                                                          have q1543 := Oom.fuse_right _ _ _ _ _ _ q21 q1055 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          let q1544 := Oom.L (Nat.clog 2 2 + Nat.clog 2 c.k)
                                                          have q1545 := Oom.fuse_left _ _ _ _ _ _ q1543 q1544 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1546 := Oom.fuse_cancel _ _ _ _ _ _ q1545 (Oom.L q1514) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1547 := Oom.fuse_both _ _ _ _ _ _ q1546 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q1548 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (Nat.clog 2 2 + Nat.clog 2 c.k))
                                                          have q1549 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 59)
                                                          have q1550 := Oom.fuse_cancel _ _ _ _ _ _ q1549 q1055 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q1551 := Oom.fuse_both _ _ _ _ _ _ q1550 Oom.dotU (Int.ofNat 0) (Int.negSucc 58) (Int.negSucc 0) rfl
                                                          have q1552 := Oom.fuse_pos _ _ _ _ _ _ q1551 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1189
                                                          have q1553 := Oom.C.num _ _ (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                          have q1554 := Oom.fuse_cancel _ _ _ _ _ _ q1385 (Oom.L (Nat.clog 2 2)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q1555 := Oom.fuse_both _ _ _ _ _ _ q1554 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q1556 := Oom.fuse_neg _ _ _ _ _ _ q1555 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1390
                                                          have q1557 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 2)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _
                                                            (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q1553)) q1556
                                                          have q1558 := Oom.fuse_left _ _ _ _ _ _ q69 q1055 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q1559 := Oom.fuse_cancel _ _ _ _ _ _ q1558 (Oom.L (Nat.clog 2 2)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1560 := Oom.fuse_both _ _ _ _ _ _ q1559 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q1561 := Oom.fuse_pos _ _ _ _ _ _ q1560 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1552 (Oom.FM.Forward.toHolds _ _ q1557)
                                                          have q1562 := Oom.fuse_left _ _ _ _ _ _ q1543 (Oom.L (Nat.clog 2 2)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1563 := Oom.fuse_cancel _ _ _ _ _ _ q1562 q1544 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q1564 := Oom.fuse_both _ _ _ _ _ _ q1563 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1565 := Oom.fuse_neg _ _ _ _ _ _ q1564 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1561
                                                          have q1566 := Oom.fuse_cancel _ _ _ _ _ _ q69 q1055 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q1567 := Oom.fuse_cancel _ _ _ _ _ _ q1566 (Oom.L c.k) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1568 := Oom.fuse_both _ _ _ _ _ _ q1567 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q1569 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.k) (Oom.dot (Int.ofNat 1) q1055 Oom.dotZ))) (Oom.Laws.L_leRow _ _
                                                            (Scale.k_upper c))
                                                          have q1570 := Oom.fuse_pos _ _ _ _ _ _ q1568 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1569
                                                          have q1571 := Oom.fuse_left _ _ _ _ _ _ q1543 (Oom.L c.k) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1572 := Oom.fuse_cancel _ _ _ _ _ _ q1571 (Oom.L (Nat.clog 2 c.k)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q1573 := Oom.fuse_both _ _ _ _ _ _ q1572 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1574 := Oom.fuse_neg _ _ _ _ _ _ q1573 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1570
                                                          have q1575 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 c.k)) (Oom.dot (Int.ofNat 1) (Oom.L c.k) Oom.dotZ)))) _
                                                            (Oom.Laws.L_leRow _ _ (Oom.C.self c.k)) q1574
                                                          have q1576 := Oom.fuse_cancel _ _ _ _ _ _ q1566 (Oom.L (Nat.clog 2 c.k)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1577 := Oom.fuse_both _ _ _ _ _ _ q1576 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q1578 := Oom.fuse_pos _ _ _ _ _ _ q1577 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1575)
                                                          have q1579 := Oom.fuse_left _ _ _ _ _ _ q1543 (Oom.L (Nat.clog 2 c.k)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1580 := Oom.fuse_cancel _ _ _ _ _ _ q1579 q1544 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q1581 := Oom.fuse_both _ _ _ _ _ _ q1580 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1582 := Oom.fuse_neg _ _ _ _ _ _ q1581 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1578
                                                          have q1583 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1544 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 2)) Oom.dotZ))))
                                                            (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1544 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 c.k)) Oom.dotZ)))) _ (And.left q1548) q1565 q1582
                                                          have q1584 := Oom.fuse_cancel _ _ _ _ _ _ q1566 q1544 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1585 := Oom.fuse_both _ _ _ _ _ _ q1584 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                          have q1586 := Oom.fuse_pos _ _ _ _ _ _ q1585 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1583)
                                                          have q1587 := Oom.fuse_neg _ _ _ _ _ _ q1547 rfl rfl rfl false false q1586
                                                          have q1588 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q1514) (Oom.dot (Int.ofNat 1) q1544 Oom.dotZ)))) _
                                                            (@Oom.Laws.L_leRow q1514 _ (@Oom.C.mul _ _)) q1587
                                                          have q1589 := Oom.fuse_right _ _ _ _ _ _ q503 q1055 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1590 := Oom.fuse_cancel _ _ _ _ _ _ q1589 (Oom.L q1514) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1591 := Oom.fuse_both _ _ _ _ _ _ q1590 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1592 := Oom.fuse_pos _ _ _ _ _ _ q1591 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1542 (Oom.FM.Forward.toHolds _ _ q1588)
                                                          let q1593 := Oom.L (q1514 + q1516)
                                                          have q1594 := Oom.fuse_left _ _ _ _ _ _ q421 (Oom.L q1514) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1595 := Oom.fuse_cancel _ _ _ _ _ _ q1594 q1593 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1596 := Oom.fuse_both _ _ _ _ _ _ q1595 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q1597 := Oom.fuse_neg _ _ _ _ _ _ q1596 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1592
                                                          have q1598 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (Oom.eq_le _ _ (Scale.P_eq c)))
                                                          let q1599 := Nat.clog 2 q387
                                                          have q1600 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q1599 + Nat.clog 2 c.h))
                                                          have q1601 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.C.two c.h))
                                                          have q1602 := Oom.fuse_left _ _ _ _ _ _ q421 q416 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1603 := Oom.fuse_cancel _ _ _ _ _ _ q1602 (Oom.L q1599) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q1604 := Oom.fuse_both _ _ _ _ _ _ q1603 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1605 := Oom.fuse_cancel _ _ _ _ _ _ q411 q416 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1606 := Oom.fuse_both _ _ _ _ _ _ q1605 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q1607 := Oom.fuse_pos _ _ _ _ _ _ q1606 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q500)
                                                          have q1608 := Oom.fuse_neg _ _ _ _ _ _ q1604 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1607
                                                          have q1609 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q1599) (Oom.dot (Int.ofNat 1) q416 Oom.dotZ)))) _ q1601 q1608
                                                          have q1610 := Oom.fuse_cancel _ _ _ _ _ _ q411 (Oom.L q1599) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1611 := Oom.fuse_both _ _ _ _ _ _ q1610 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1612 := Oom.fuse_pos _ _ _ _ _ _ q1611 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1609)
                                                          let q1613 := Oom.L (q1599 + Nat.clog 2 c.h)
                                                          have q1614 := Oom.fuse_left _ _ _ _ _ _ q421 (Oom.L q1599) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1615 := Oom.fuse_cancel _ _ _ _ _ _ q1614 q1613 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1616 := Oom.fuse_both _ _ _ _ _ _ q1615 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1617 := Oom.fuse_neg _ _ _ _ _ _ q1616 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1612
                                                          let q1618 := Oom.L (Nat.clog 2 c.h)
                                                          have q1619 := Oom.fuse_left _ _ _ _ _ _ q1053 q24 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                                          have q1620 := Oom.fuse_right _ _ _ _ _ _ q1619 q1055 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1621 := Oom.fuse_cancel _ _ _ _ _ _ q1620 q1618 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1622 := Oom.fuse_both _ _ _ _ _ _ q1621 Oom.dotU (Int.ofNat 0) (Int.ofNat 14) (Int.ofNat 14) (@Eq.refl ℤ (Int.ofNat 14))
                                                          have q1623 := Oom.fuse_left _ _ _ _ _ _ q1518 q50 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1624 := Oom.fuse_right _ _ _ _ _ _ q1623 q22 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999) rfl
                                                          have q1625 := Oom.fuse_cancel _ _ _ _ _ _ q1624 q24 (Int.negSucc 9999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1626 := Oom.fuse_both _ _ _ _ _ _ q1625 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) (@Eq.refl ℤ (Int.ofNat 14))
                                                          have q1627 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9999999999999999999999999999999999999999) (Int.ofNat 1)
                                                          have q1628 := Oom.fuse_left _ _ _ _ _ _ q1627 q58 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1629 := Oom.fuse_right _ _ _ _ _ _ q1628 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999999999999999999998999999999999999999) rfl
                                                          have q1630 := Oom.fuse_cancel _ _ _ _ _ _ q1629 q50 (Int.negSucc 9999999999999999999999999999999999999998) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1631 := Oom.fuse_both _ _ _ _ _ _ q1630 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) rfl
                                                          have q1632 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9999999999999999999999999999999999999999000000000000000000) (Int.ofNat 1)
                                                          have q1633 := @Eq.refl ℤ (Int.negSucc 9999999999999999999999999999999999999998999999999999999999999999999999999999999999999999999998)
                                                          have q1634 := Oom.fuse_both _ _ _ _ _ _ q1632 q58 (Int.ofNat 1) (Int.negSucc 999999999999999999999999999999999999)
                                                            (Int.negSucc 9999999999999999999999999999999999999998999999999999999999999999999999999999999999999999999998) q1633
                                                          have q1635 := Oom.fuse_cancel _ _ _ _ _ _ q1634 (Oom.V c.R) (Int.negSucc 9999999999999999999999999999999999999998999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1636 := Oom.fuse_both _ _ _ _ _ _ q1635 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) (@Eq.refl ℤ (Int.ofNat 14))
                                                          have q1637 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9999999999999999999999999999999999999998999999999999999999999999999999999999999999999999999999)
                                                            (Int.ofNat 9999999999999999999999999999999999999998999999999999999999999999999999999999999999999999999998999999999999999986)
                                                          have q1638 := Oom.fuse_cancel _ _ _ _ _ _ q1637 q58 (Int.negSucc 9999999999999999999999999999999999999998999999999999999999999999999999999999999999999999999998) (Int.ofNat 1)
                                                            (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1639 := @Eq.refl ℤ (Int.negSucc 9999999999999999999999999999999999999998999999999999999999999999999999999999999999999999999998999999999999999985)
                                                          have q1640 := Oom.fuse_both _ _ _ _ _ _ q1638 Oom.dotU (Int.ofNat 14) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1639
                                                          have q1641 := Oom.fuse_pos _ _ _ _ _ _ q1640 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q77
                                                          have q1642 := Oom.fuse_pos _ _ _ _ _ _ q1636 rfl rfl rfl true _ q1641 q120
                                                          have q1643 := Oom.fuse_pos _ _ _ _ _ _ q1631 rfl rfl rfl true _ q1642 q135
                                                          have q1644 := Oom.fuse_both _ _ _ _ _ _ q1522 q50 (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999999999999999999998) rfl
                                                          have q1645 := Oom.fuse_cancel _ _ _ _ _ _ q1644 q22 (Int.negSucc 9999999999999999999999) (Int.ofNat 1) rfl
                                                          have q1646 := Oom.fuse_both _ _ _ _ _ _ q1645 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) (@Eq.refl ℤ (Int.ofNat 14))
                                                          have q1647 := Oom.fuse_pos _ _ _ _ _ _ q1646 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1643 q150
                                                          have q1648 := Oom.fuse_pos _ _ _ _ _ _ q1626 rfl rfl rfl true _ q1647 q165
                                                          have q1649 := Oom.fuse_left _ _ _ _ _ _ q1060 q24 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                                          have q1650 := Oom.fuse_cancel _ _ _ _ _ _ q1649 q1055 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1651 := Oom.fuse_both _ _ _ _ _ _ q1650 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) (@Eq.refl ℤ (Int.ofNat 14))
                                                          have q1652 := Oom.fuse_pos _ _ _ _ _ _ q1651 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1648 (Oom.FM.Forward.toHolds _ _ q1105)
                                                          let q1654 := Oom.L (Nat.clog 2 c.p * shield 10000)
                                                          have q1657 := fun (q1653 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1654 (Oom.dot (Int.ofNat 1) (Oom.L (shield 10000)) q1121))))
                                                            (q1655 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1654 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _
                                                            (@Oom.Order.ins _ q1654 _ _ _ (@Oom.Order.step _ _ q1120 _ _ q1121 rfl) rfl) q1653) q1655
                                                          have q1658 := Oom.fuse_left _ _ _ _ _ _ q1125 (Oom.L (shield 10000)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1659 := Oom.fuse_cancel _ _ _ _ _ _ q1658 q1654 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1660 := Oom.fuse_both _ _ _ _ _ _ q1659 Oom.dotU (Int.ofNat 0) (Int.ofNat 14) (Int.negSucc 13) (@Eq.refl ℤ (Int.negSucc 13))
                                                          have q1661 := Oom.fuse_cancel _ _ _ _ _ _ q1131 (Oom.L (shield 10000)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1662 := Oom.fuse_both _ _ _ _ _ _ q1661 Oom.dotU (Int.negSucc 13) (Int.ofNat 14) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1663 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (shield 10000)) Oom.dotZ)) (Oom.Laws.L_num_up _ _ (shield_eq 10000) 14 rfl)
                                                          have q1664 := Oom.fuse_pos _ _ _ _ _ _ q1662 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1224 q1663
                                                          have q1665 := Oom.fuse_neg _ _ _ _ _ _ q1660 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1664
                                                          have q1666 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 500000000000000000) (Int.ofNat 1)
                                                          have q1667 := Oom.fuse_right _ _ _ _ _ _ q1666 q58 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 499999999999999999999999999999999999999999999999999999) rfl
                                                          have q1668 := Oom.fuse_cancel _ _ _ _ _ _ q1667 (Oom.V c.R) (Int.negSucc 499999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1669 := Oom.fuse_both _ _ _ _ _ _ q1668 Oom.dotU (Int.negSucc 36) (Int.ofNat 0) (Int.negSucc 36) (@Eq.refl ℤ (Int.negSucc 36))
                                                          have q1670 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 500000000000000000000000000000000000000000000000000000)
                                                            (Int.ofNat 500000000000000000000000000000000000000000000000000000000000000000000037)
                                                          have q1671 := Oom.fuse_cancel _ _ _ _ _ _ q1670 q58 (Int.negSucc 499999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1672 := @Eq.refl ℤ (Int.negSucc 500000000000000000000000000000000000000000000000000000000000000000000036)
                                                          have q1673 := Oom.fuse_both _ _ _ _ _ _ q1671 Oom.dotU (Int.negSucc 36) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1672
                                                          have q1674 := Oom.fuse_pos _ _ _ _ _ _ q1673 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q77
                                                          have q1675 := Oom.fuse_pos _ _ _ _ _ _ q1669 rfl rfl rfl true _ q1674 q120
                                                          have q1676 := Oom.fuse_right _ _ _ _ _ _ q37 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 499999999999999999) rfl
                                                          have q1677 := Oom.fuse_cancel _ _ _ _ _ _ q1676 q50 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q1678 := Oom.fuse_both _ _ _ _ _ _ q1677 Oom.dotU (Int.negSucc 73) (Int.ofNat 0) (Int.negSucc 36) (@Eq.refl ℤ (Int.negSucc 73))
                                                          have q1679 := Oom.fuse_pos _ _ _ _ _ _ q1678 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1675 q135
                                                          have q1680 := Oom.fuse_both _ _ _ _ _ _ q1190 Oom.dotU (Int.negSucc 14) (Int.negSucc 58) (Int.negSucc 73) rfl
                                                          have q1681 := Oom.fuse_pos _ _ _ _ _ _ q1680 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1679 q1189
                                                          have q1682 := Oom.fuse_cancel _ _ _ _ _ _ q1109 q1654 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q1683 := Oom.fuse_both _ _ _ _ _ _ q1682 Oom.dotU (Int.negSucc 0) (Int.ofNat 14) (Int.negSucc 14) (@Eq.refl ℤ (Int.negSucc 14))
                                                          have q1684 := Oom.fuse_neg _ _ _ _ _ _ q1683 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1681
                                                          have q1685 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1657 q1665 q1684)
                                                          have q1686 := Oom.fuse_cancel _ _ _ _ _ _ q1115 q1654 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1687 := Oom.fuse_both _ _ _ _ _ _ q1686 Oom.dotU (Int.negSucc 13) (Int.ofNat 14) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1688 := Oom.fuse_pos _ _ _ _ _ _ q1687 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1685
                                                          let q1689 := Oom.L (Nat.clog 2 (c.p ^ shield 10000))
                                                          have q1690 := Oom.fuse_left _ _ _ _ _ _ q1109 q1654 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1691 := Oom.fuse_cancel _ _ _ _ _ _ q1690 q1689 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1692 := Oom.fuse_both _ _ _ _ _ _ q1691 Oom.dotU (Int.ofNat 0) (Int.ofNat 14) (Int.negSucc 13) (@Eq.refl ℤ (Int.negSucc 13))
                                                          have q1693 := Oom.fuse_neg _ _ _ _ _ _ q1692 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1688
                                                          have q1694 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1689 (Oom.dot (Int.ofNat 1) q1654 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _
                                                            (@Oom.C.pow _ _)) q1693
                                                          have q1695 := Oom.fuse_cancel _ _ _ _ _ _ q1115 q1689 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1696 := Oom.fuse_both _ _ _ _ _ _ q1695 Oom.dotU (Int.negSucc 13) (Int.ofNat 14) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1697 := Oom.fuse_pos _ _ _ _ _ _ q1696 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1694)
                                                          have q1698 := Oom.fuse_left _ _ _ _ _ _ q1109 q1689 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1699 := Oom.fuse_cancel _ _ _ _ _ _ q1698 q1618 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1700 := Oom.fuse_both _ _ _ _ _ _ q1699 Oom.dotU (Int.ofNat 0) (Int.ofNat 14) (Int.negSucc 13) (@Eq.refl ℤ (Int.negSucc 13))
                                                          have q1701 := Oom.fuse_neg _ _ _ _ _ _ q1700 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1697
                                                          have q1702 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1618 (Oom.dot (Int.ofNat 1) q1689 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _
                                                            (@Oom.Push.cLog _ _ (Oom.eq_le _ _ (Scale.h_eq c)))) q1701
                                                          have q1703 := Oom.fuse_pos _ _ _ _ _ _ q1622 rfl rfl rfl true _ q1652 (Oom.FM.Forward.toHolds _ _ q1702)
                                                          have q1704 := Oom.fuse_left _ _ _ _ _ _ q421 q1618 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1705 := Oom.fuse_cancel _ _ _ _ _ _ q1704 q1613 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q1706 := Oom.fuse_both _ _ _ _ _ _ q1705 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1707 := Oom.fuse_neg _ _ _ _ _ _ q1706 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1703
                                                          have q1708 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1613 (Oom.dot (Int.ofNat 1) (Oom.L q1599) Oom.dotZ)))) (Oom.Miss false
                                                            (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1613 (Oom.dot (Int.ofNat 1) q1618 Oom.dotZ)))) _ (And.left q1600) q1617 q1707
                                                          have q1709 := Oom.fuse_cancel _ _ _ _ _ _ q411 q1613 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1710 := Oom.fuse_both _ _ _ _ _ _ q1709 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                          have q1711 := Oom.fuse_pos _ _ _ _ _ _ q1710 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1708)
                                                          have q1712 := Oom.fuse_left _ _ _ _ _ _ q421 q1613 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          let q1713 := Oom.L (Nat.clog 2 q388)
                                                          have q1714 := Oom.fuse_cancel _ _ _ _ _ _ q1712 q1713 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q1715 := Oom.fuse_both _ _ _ _ _ _ q1714 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q1716 := Oom.fuse_neg _ _ _ _ _ _ q1715 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1711
                                                          have q1717 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1713 (Oom.dot (Int.ofNat 1) q1613 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _
                                                            (@Oom.C.mul q387 _)) q1716
                                                          have q1718 := Oom.fuse_cancel _ _ _ _ _ _ q411 q1713 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1719 := Oom.fuse_both _ _ _ _ _ _ q1718 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                          have q1720 := Oom.fuse_pos _ _ _ _ _ _ q1719 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1717)
                                                          have q1721 := Oom.fuse_left _ _ _ _ _ _ q421 q1713 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          let q1722 := Oom.L (Nat.clog 2 q389)
                                                          have q1723 := Oom.fuse_cancel _ _ _ _ _ _ q1721 q1722 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q1724 := Oom.fuse_both _ _ _ _ _ _ q1723 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q1725 := Oom.fuse_neg _ _ _ _ _ _ q1724 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1720
                                                          have q1726 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1722 (Oom.dot (Int.ofNat 1) q1713 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _
                                                            (@Oom.C.div q388 _)) q1725
                                                          have q1727 := Oom.fuse_cancel _ _ _ _ _ _ q411 q1722 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1728 := Oom.fuse_both _ _ _ _ _ _ q1727 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                          have q1729 := Oom.fuse_pos _ _ _ _ _ _ q1728 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1726)
                                                          have q1730 := Oom.fuse_left _ _ _ _ _ _ q421 q1722 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1731 := Oom.fuse_cancel _ _ _ _ _ _ q1730 (Oom.L (Nat.clog 2 c.P)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q1732 := Oom.fuse_both _ _ _ _ _ _ q1731 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q1733 := Oom.fuse_neg _ _ _ _ _ _ q1732 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1729
                                                          have q1734 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 c.P)) (Oom.dot
                                                            (Int.ofNat 1) q1722 Oom.dotZ)))) _ q1598 q1733
                                                          have q1735 := Oom.fuse_cancel _ _ _ _ _ _ q411 (Oom.L (Nat.clog 2 c.P)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1736 := Oom.fuse_both _ _ _ _ _ _ q1735 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                          have q1737 := Oom.fuse_pos _ _ _ _ _ _ q1736 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1734)
                                                          have q1738 := Oom.fuse_left _ _ _ _ _ _ q421 (Oom.L (Nat.clog 2 c.P)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1739 := Oom.fuse_cancel _ _ _ _ _ _ q1738 (Oom.L (Nat.clog 2 q1515)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q1740 := Oom.fuse_both _ _ _ _ _ _ q1739 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q1741 := Oom.fuse_neg _ _ _ _ _ _ q1740 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1737
                                                          let q1742 := Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 c.P)) Oom.dotZ
                                                          have q1743 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 q1515)) q1742))) _ (Oom.Laws.L_leRow _ _
                                                            (Oom.C.div c.P c.q)) q1741
                                                          have q1744 := Oom.fuse_cancel _ _ _ _ _ _ q411 (Oom.L (Nat.clog 2 q1515)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1745 := Oom.fuse_both _ _ _ _ _ _ q1744 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1746 := Oom.fuse_pos _ _ _ _ _ _ q1745 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1743)
                                                          let q1747 := Oom.L q1516
                                                          have q1748 := Oom.fuse_left _ _ _ _ _ _ q421 (Oom.L (Nat.clog 2 q1515)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1749 := Oom.fuse_cancel _ _ _ _ _ _ q1748 q1747 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1750 := Oom.fuse_both _ _ _ _ _ _ q1749 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q1751 := Oom.fuse_neg _ _ _ _ _ _ q1750 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1746
                                                          have q1752 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1747 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 q1515)) Oom.dotZ)))) _
                                                            (Oom.Laws.L_leRow _ _ (Oom.C.div q1515 c.T)) q1751
                                                          have q1753 := Oom.fuse_cancel _ _ _ _ _ _ q411 q1747 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1754 := Oom.fuse_both _ _ _ _ _ _ q1753 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                          have q1755 := Oom.fuse_pos _ _ _ _ _ _ q1754 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1752)
                                                          have q1756 := Oom.fuse_left _ _ _ _ _ _ q421 q1747 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1757 := Oom.fuse_cancel _ _ _ _ _ _ q1756 q1593 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q1758 := Oom.fuse_both _ _ _ _ _ _ q1757 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q1759 := Oom.fuse_neg _ _ _ _ _ _ q1758 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1755
                                                          have q1760 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1593 (Oom.dot (Int.ofNat 1) (Oom.L q1514) Oom.dotZ)))) (Oom.Miss false
                                                            (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1593 (Oom.dot (Int.ofNat 1) q1747 Oom.dotZ)))) _ (And.left q1517) q1597 q1759
                                                          have q1761 := Oom.fuse_cancel _ _ _ _ _ _ q411 q1593 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1762 := Oom.fuse_both _ _ _ _ _ _ q1761 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                                                          have q1763 := Oom.fuse_pos _ _ _ _ _ _ q1762 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1760)
                                                          have q1764 := Oom.fuse_left _ _ _ _ _ _ q421 q1593 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          let q1765 := Oom.L (Nat.clog 2 (2 * c.k * (q1515 / c.T)))
                                                          have q1766 := Oom.fuse_cancel _ _ _ _ _ _ q1764 q1765 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q1767 := Oom.fuse_both _ _ _ _ _ _ q1766 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                          have q1768 := Oom.fuse_neg _ _ _ _ _ _ q1767 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1763
                                                          have q1769 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1765 (Oom.dot (Int.ofNat 1) q1593 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _
                                                            (@Oom.C.mul _ _)) q1768
                                                          have q1770 := Oom.fuse_cancel _ _ _ _ _ _ q411 q1765 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1771 := Oom.fuse_both _ _ _ _ _ _ q1770 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                                                          have q1772 := Oom.fuse_pos _ _ _ _ _ _ q1771 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1769)
                                                          have q1773 := Oom.fuse_left _ _ _ _ _ _ q421 q1765 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1774 := Oom.fuse_cancel _ _ _ _ _ _ q1773 (Oom.L (Nat.clog 2 q1045)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q1775 := Oom.fuse_both _ _ _ _ _ _ q1774 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                          have q1776 := Oom.fuse_neg _ _ _ _ _ _ q1775 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1772
                                                          have q1777 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 q1045)) (Oom.dot (Int.ofNat 1) q1765 Oom.dotZ)))) _
                                                            (@Oom.Laws.L_leRow _ _ (@Oom.Push.cLog q1045 _ (@Oom.eq_le q1045 _ rfl))) q1776
                                                          have q1778 := Oom.fuse_cancel _ _ _ _ _ _ q411 (Oom.L (Nat.clog 2 q1045)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1779 := Oom.fuse_both _ _ _ _ _ _ q1778 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                                                          have q1780 := Oom.fuse_pos _ _ _ _ _ _ q1779 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1777)
                                                          have q1781 := Oom.fuse_left _ _ _ _ _ _ q421 (Oom.L (Nat.clog 2 q1045)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1782 := Oom.fuse_cancel _ _ _ _ _ _ q1781 (Oom.L (width (Fin q1045))) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q1783 := Oom.fuse_both _ _ _ _ _ _ q1782 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                          have q1784 := Oom.fuse_neg _ _ _ _ _ _ q1783 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1780
                                                          have q1785 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (width (Fin q1045))) (Oom.dot (Int.ofNat 1) (Oom.L
                                                            (Nat.clog 2 q1045)) Oom.dotZ)))) _ q1513 q1784
                                                          have q1786 := Oom.fuse_cancel _ _ _ _ _ _ q411 (Oom.L (width (Fin q1045))) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1787 := Oom.fuse_both _ _ _ _ _ _ q1786 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                                                          have q1788 := Oom.fuse_pos _ _ _ _ _ _ q1787 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1785)
                                                          have q1789 := Oom.fuse_left _ _ _ _ _ _ q421 (Oom.L (width (Fin q1045))) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          let q1790 := Oom.L (width (Fin q1045) + width (Fin q1046))
                                                          have q1791 := Oom.fuse_cancel _ _ _ _ _ _ q1789 q1790 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q1792 := Oom.fuse_both _ _ _ _ _ _ q1791 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                          have q1793 := Oom.fuse_neg _ _ _ _ _ _ q1792 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1788
                                                          have q1794 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 4)
                                                          have q1795 := Oom.fuse_right _ _ _ _ _ _ q1794 q50 (Int.ofNat 4) (Int.ofNat 1) rfl
                                                          have q1796 := Oom.fuse_left _ _ _ _ _ _ q1795 q24 (Int.negSucc 9999) (Int.negSucc 2499) rfl
                                                          let q1797 := Oom.L (width (Fin q1046))
                                                          have q1798 := Oom.fuse_cancel _ _ _ _ _ _ q1796 q1797 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1799 := Oom.fuse_both _ _ _ _ _ _ q1798 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                                                          have q1800 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2500) (Int.ofNat 1)
                                                          have q1801 := Oom.fuse_left _ _ _ _ _ _ q1800 q50 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1802 := Oom.fuse_right _ _ _ _ _ _ q1801 q22 (Int.negSucc 999999999999999999) (Int.negSucc 2499999999999999999999) rfl
                                                          have q1803 := Oom.fuse_cancel _ _ _ _ _ _ q1802 q24 (Int.negSucc 2499) (Int.ofNat 1) rfl
                                                          have q1804 := Oom.fuse_both _ _ _ _ _ _ q1803 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q1805 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2500000000000000000000) (Int.ofNat 2499999999999999999999999999999999999999)
                                                          have q1806 := Oom.fuse_both _ _ _ _ _ _ q1805 q50 (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                          have q1807 := Oom.fuse_cancel _ _ _ _ _ _ q1806 q22 (Int.negSucc 2499999999999999999999) (Int.ofNat 1) rfl
                                                          have q1808 := Oom.fuse_both _ _ _ _ _ _ q1807 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1809 := Oom.fuse_pos _ _ _ _ _ _ q1808 rfl rfl rfl true _ q240 q150
                                                          have q1810 := Oom.fuse_pos _ _ _ _ _ _ q1804 rfl rfl rfl true _ q1809 q165
                                                          have q1811 := Oom.fuse_right _ _ _ _ _ _ q21 q50 (Int.ofNat 4) (Int.negSucc 3) rfl
                                                          let q1812 := Oom.L (Nat.clog 2 q1046)
                                                          have q1813 := Oom.fuse_left _ _ _ _ _ _ q1811 q1812 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1814 := Oom.fuse_cancel _ _ _ _ _ _ q1813 q1797 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1815 := Oom.fuse_both _ _ _ _ _ _ q1814 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                          let q1816 := Nat.clog 2 (Scale.extFill c)
                                                          let q1817 := Nat.clog 2 (Scale.innerFill c)
                                                          let q1818 := max q1816 q1817
                                                          have q1819 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q1818 + 1)))
                                                          have q1820 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (Nat.clog 2 c.T * 2))
                                                          let q1821 := Oom.L (Nat.clog 2 c.T * 2)
                                                          have q1822 := Oom.fuse_left _ _ _ _ _ _ q1811 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          let q1823 := Oom.L (Nat.clog 2 c.T)
                                                          have q1824 := Oom.fuse_left _ _ _ _ _ _ q1822 q1823 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1825 := Oom.fuse_cancel _ _ _ _ _ _ q1824 q1821 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1826 := Oom.fuse_both _ _ _ _ _ _ q1825 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q1827 := Oom.fuse_cancel _ _ _ _ _ _ q69 q50 (Int.negSucc 3) (Int.ofNat 4) rfl
                                                          have q1828 := Oom.fuse_left _ _ _ _ _ _ q1827 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1829 := Oom.fuse_cancel _ _ _ _ _ _ q1828 q1823 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1830 := Oom.fuse_both _ _ _ _ _ _ q1829 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q1831 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (Oom.eq_le _ _ (Scale.T_eq c)))
                                                          have q1832 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.C.two c.dT))
                                                          have q1833 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.dT_eq c))
                                                          have q1834 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.S ^ 4 :)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
                                                          have q1835 := Oom.fuse_right _ _ _ _ _ _ q554 q50 (Int.ofNat 4) (Int.negSucc 0) rfl
                                                          have q1836 := Oom.fuse_left _ _ _ _ _ _ q1835 (Oom.L c.S) (Int.ofNat 4) (Int.ofNat 1) rfl
                                                          let q1837 := Oom.L (c.S ^ 4)
                                                          have q1838 := Oom.fuse_cancel _ _ _ _ _ _ q1836 q1837 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q1839 := Oom.fuse_both _ _ _ _ _ _ q1838 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1840 := Oom.fuse_neg _ _ _ _ _ _ q1839 rfl rfl rfl false false q1160
                                                          have q1841 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 1)
                                                          have q1842 := Oom.fuse_right _ _ _ _ _ _ q1841 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 3999999999999999999) rfl
                                                          have q1843 := Oom.fuse_cancel _ _ _ _ _ _ q1842 q50 (Int.negSucc 3) (Int.ofNat 1) rfl
                                                          have q1844 := Oom.fuse_both _ _ _ _ _ _ q1843 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q1845 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4000000000000000000) (Int.ofNat 1)
                                                          have q1846 := Oom.fuse_right _ _ _ _ _ _ q1845 q58 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 3999999999999999999999999999999999999999999999999999999) rfl
                                                          have q1847 := Oom.fuse_cancel _ _ _ _ _ _ q1846 (Oom.V c.R) (Int.negSucc 3999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1848 := Oom.fuse_both _ _ _ _ _ _ q1847 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q1849 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4000000000000000000000000000000000000000000000000000000)
                                                            (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000001)
                                                          have q1850 := Oom.fuse_cancel _ _ _ _ _ _ q1849 q58 (Int.negSucc 3999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1851 := @Eq.refl ℤ (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000000)
                                                          have q1852 := Oom.fuse_both _ _ _ _ _ _ q1850 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1851
                                                          have q1853 := Oom.fuse_pos _ _ _ _ _ _ q1852 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q77
                                                          have q1854 := Oom.fuse_pos _ _ _ _ _ _ q1848 rfl rfl rfl true _ q1853 q120
                                                          have q1855 := Oom.fuse_pos _ _ _ _ _ _ q1844 rfl rfl rfl true _ q1854 q135
                                                          have q1856 := Oom.fuse_cancel _ _ _ _ _ _ q1811 q1837 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q1857 := Oom.fuse_both _ _ _ _ _ _ q1856 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                          have q1858 := Oom.fuse_neg _ _ _ _ _ _ q1857 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1855
                                                          have q1859 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1837 (Oom.dot (Int.ofNat 4) (Oom.L c.S) Oom.dotZ)))) (Oom.Miss false
                                                            (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1837 Oom.dotZ))) _ q1834 q1840 q1858
                                                          have q1860 := Oom.fuse_cancel _ _ _ _ _ _ q1827 q1837 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1861 := Oom.fuse_both _ _ _ _ _ _ q1860 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q1862 := Oom.fuse_pos _ _ _ _ _ _ q1861 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1859)
                                                          have q1863 := Oom.fuse_left _ _ _ _ _ _ q1811 q1837 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1864 := Oom.fuse_cancel _ _ _ _ _ _ q1863 (Oom.L c.dT) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q1865 := Oom.fuse_both _ _ _ _ _ _ q1864 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1866 := Oom.fuse_neg _ _ _ _ _ _ q1865 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1862
                                                          have q1867 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.dT) (Oom.dot (Int.ofNat 1) q1837 Oom.dotZ)))) _ q1833 q1866
                                                          have q1868 := Oom.fuse_cancel _ _ _ _ _ _ q1827 (Oom.L c.dT) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1869 := Oom.fuse_both _ _ _ _ _ _ q1868 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q1870 := Oom.fuse_pos _ _ _ _ _ _ q1869 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1867)
                                                          have q1871 := Oom.fuse_left _ _ _ _ _ _ q1811 (Oom.L c.dT) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1872 := Oom.fuse_cancel _ _ _ _ _ _ q1871 (Oom.L (Nat.clog 2 q373)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q1873 := Oom.fuse_both _ _ _ _ _ _ q1872 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1874 := Oom.fuse_neg _ _ _ _ _ _ q1873 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1870
                                                          have q1875 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 q373)) (Oom.dot (Int.ofNat 1)
                                                            (Oom.L c.dT) Oom.dotZ)))) _ q1832 q1874
                                                          have q1876 := Oom.fuse_cancel _ _ _ _ _ _ q1827 (Oom.L (Nat.clog 2 q373)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1877 := Oom.fuse_both _ _ _ _ _ _ q1876 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1878 := Oom.fuse_pos _ _ _ _ _ _ q1877 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1875)
                                                          have q1879 := Oom.fuse_left _ _ _ _ _ _ q1811 (Oom.L (Nat.clog 2 q373)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1880 := Oom.fuse_cancel _ _ _ _ _ _ q1879 q1823 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1881 := Oom.fuse_both _ _ _ _ _ _ q1880 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1882 := Oom.fuse_neg _ _ _ _ _ _ q1881 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1878
                                                          have q1883 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1823 (Oom.dot (Int.ofNat 1) (Oom.L
                                                            (Nat.clog 2 q373)) Oom.dotZ)))) _ q1831 q1882
                                                          have q1884 := Oom.fuse_pos _ _ _ _ _ _ q1830 rfl rfl rfl true _ (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q69 _ _ _ (@Eq.refl ℤ
                                                            (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _
                                                            (@Oom.Laws.L_num_up _ 2 (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true)))) (Oom.FM.Forward.toHolds _ _ q1883)
                                                          have q1885 := Oom.fuse_neg _ _ _ _ _ _ q1826 rfl rfl rfl false false q1884
                                                          have q1886 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2)
                                                          have q1887 := Oom.fuse_right _ _ _ _ _ _ q1886 q50 (Int.ofNat 4) (Int.negSucc 1) rfl
                                                          have q1888 := Oom.fuse_cancel _ _ _ _ _ _ q1887 q1821 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q1889 := Oom.fuse_both _ _ _ _ _ _ q1888 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1890 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 1)
                                                          have q1891 := Oom.fuse_right _ _ _ _ _ _ q1890 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 1999999999999999999) rfl
                                                          have q1892 := Oom.fuse_cancel _ _ _ _ _ _ q1891 q50 (Int.negSucc 1) (Int.ofNat 1) rfl
                                                          have q1893 := Oom.fuse_both _ _ _ _ _ _ q1892 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q1894 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2000000000000000000) (Int.ofNat 1)
                                                          have q1895 := Oom.fuse_right _ _ _ _ _ _ q1894 q58 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 1999999999999999999999999999999999999999999999999999999) rfl
                                                          have q1896 := Oom.fuse_cancel _ _ _ _ _ _ q1895 (Oom.V c.R) (Int.negSucc 1999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1897 := Oom.fuse_both _ _ _ _ _ _ q1896 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q1898 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2000000000000000000000000000000000000000000000000000000)
                                                            (Int.ofNat 2000000000000000000000000000000000000000000000000000000000000000000000001)
                                                          have q1899 := Oom.fuse_cancel _ _ _ _ _ _ q1898 q58 (Int.negSucc 1999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1900 := @Eq.refl ℤ (Int.negSucc 2000000000000000000000000000000000000000000000000000000000000000000000000)
                                                          have q1901 := Oom.fuse_both _ _ _ _ _ _ q1899 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1900
                                                          have q1902 := Oom.fuse_pos _ _ _ _ _ _ q1901 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q77
                                                          have q1903 := Oom.fuse_pos _ _ _ _ _ _ q1897 rfl rfl rfl true _ q1902 q120
                                                          have q1904 := Oom.fuse_pos _ _ _ _ _ _ q1893 rfl rfl rfl true _ q1903 q135
                                                          have q1905 := Oom.fuse_neg _ _ _ _ _ _ q1889 rfl rfl rfl false false q1904
                                                          have q1906 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1821 (Oom.dot (Int.ofNat 1) q1823 (Oom.dot (Int.ofNat 1)
                                                            (Oom.L 2) Oom.dotZ))))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1821 Oom.dotZ))) _ (And.left q1820) q1885 q1905
                                                          have q1907 := Oom.fuse_cancel _ _ _ _ _ _ q1827 q1821 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1908 := Oom.fuse_both _ _ _ _ _ _ q1907 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                          have q1909 := Oom.fuse_pos _ _ _ _ _ _ q1908 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1906)
                                                          have q1910 := Oom.fuse_left _ _ _ _ _ _ q1811 q1821 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          let q1911 := c.T ^ 2
                                                          have q1912 := Oom.fuse_cancel _ _ _ _ _ _ q1910 (Oom.L (Nat.clog 2 q1911)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q1913 := Oom.fuse_both _ _ _ _ _ _ q1912 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q1914 := Oom.fuse_neg _ _ _ _ _ _ q1913 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1909
                                                          have q1915 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 q1911)) (Oom.dot (Int.ofNat 1) q1821 Oom.dotZ)))) _
                                                            (Oom.Laws.L_leRow _ _ (Oom.C.pow c.T 2)) q1914
                                                          have q1916 := Oom.fuse_cancel _ _ _ _ _ _ q1827 (Oom.L (Nat.clog 2 q1911)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1917 := Oom.fuse_both _ _ _ _ _ _ q1916 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1918 := Oom.fuse_pos _ _ _ _ _ _ q1917 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1915)
                                                          let q1919 := Oom.L (Nat.clog 2 (q1911 - q1911 / c.r ^ shield 1000))
                                                          have q1920 := Oom.fuse_left _ _ _ _ _ _ q1811 (Oom.L (Nat.clog 2 q1911)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1921 := Oom.fuse_cancel _ _ _ _ _ _ q1920 q1919 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1922 := Oom.fuse_both _ _ _ _ _ _ q1921 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q1923 := Oom.fuse_neg _ _ _ _ _ _ q1922 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1918
                                                          let q1924 := Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 q1911)) Oom.dotZ
                                                          have q1925 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1919 q1924))) _ (@Oom.Laws.L_leRow _ _ (@Oom.C.sub _ _)) q1923
                                                          have q1926 := Oom.fuse_cancel _ _ _ _ _ _ q1827 q1919 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1927 := Oom.fuse_both _ _ _ _ _ _ q1926 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                          have q1928 := Oom.fuse_pos _ _ _ _ _ _ q1927 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1925)
                                                          have q1929 := Oom.fuse_left _ _ _ _ _ _ q1811 q1919 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1930 := Oom.fuse_cancel _ _ _ _ _ _ q1929 (Oom.L q1816) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q1931 := Oom.fuse_both _ _ _ _ _ _ q1930 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q1932 := Oom.fuse_neg _ _ _ _ _ _ q1931 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1928
                                                          have q1933 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q1816) (Oom.dot (Int.ofNat 1) q1919 Oom.dotZ)))) _
                                                            (@Oom.Laws.L_leRow q1816 _ (@Oom.Push.cLog _ _ (@Oom.eq_le _ _ rfl))) q1932
                                                          have q1934 := Oom.fuse_cancel _ _ _ _ _ _ q1827 (Oom.L q1816) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1935 := Oom.fuse_both _ _ _ _ _ _ q1934 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                          have q1936 := Oom.fuse_pos _ _ _ _ _ _ q1935 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1933)
                                                          have q1937 := Oom.fuse_left _ _ _ _ _ _ q1811 (Oom.L q1816) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          let q1938 := Oom.L q1818
                                                          have q1939 := Oom.fuse_cancel _ _ _ _ _ _ q1937 q1938 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q1940 := Oom.fuse_both _ _ _ _ _ _ q1939 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q1941 := Oom.fuse_neg _ _ _ _ _ _ q1940 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1936
                                                          let q1942 := Oom.L (Nat.clog 2 (q1911 / c.r ^ shield 2000))
                                                          have q1943 := Oom.Laws.L_leRow _ _ (Oom.C.div q1911 (c.r ^ shield 2000 :))
                                                          have q1944 := Oom.fuse_cancel _ _ _ _ _ _ q1920 q1942 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q1945 := Oom.fuse_both _ _ _ _ _ _ q1944 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q1946 := Oom.fuse_neg _ _ _ _ _ _ q1945 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1918
                                                          have q1947 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1942 q1924))) _ q1943 q1946
                                                          have q1948 := Oom.fuse_cancel _ _ _ _ _ _ q1827 q1942 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1949 := Oom.fuse_both _ _ _ _ _ _ q1948 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                          have q1950 := Oom.fuse_pos _ _ _ _ _ _ q1949 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1947)
                                                          have q1951 := Oom.fuse_left _ _ _ _ _ _ q1811 q1942 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1952 := Oom.fuse_cancel _ _ _ _ _ _ q1951 (Oom.L q1817) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q1953 := Oom.fuse_both _ _ _ _ _ _ q1952 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q1954 := Oom.fuse_neg _ _ _ _ _ _ q1953 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1950
                                                          have q1955 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q1817) (Oom.dot (Int.ofNat 1) q1942 Oom.dotZ)))) _
                                                            (@Oom.Laws.L_leRow q1817 _ (@Oom.Push.cLog _ _ (@Oom.eq_le _ _ rfl))) q1954
                                                          have q1956 := Oom.fuse_cancel _ _ _ _ _ _ q1827 (Oom.L q1817) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1957 := Oom.fuse_both _ _ _ _ _ _ q1956 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                          have q1958 := Oom.fuse_pos _ _ _ _ _ _ q1957 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1955)
                                                          have q1959 := Oom.fuse_left _ _ _ _ _ _ q1811 (Oom.L q1817) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1960 := Oom.fuse_cancel _ _ _ _ _ _ q1959 q1938 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q1961 := Oom.fuse_both _ _ _ _ _ _ q1960 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q1962 := Oom.fuse_neg _ _ _ _ _ _ q1961 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1958
                                                          have q1963 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1938 (Oom.dot (Int.ofNat 1) (Oom.L q1816) Oom.dotZ)))) (Oom.Miss false
                                                            (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1938 (Oom.dot (Int.ofNat 1) (Oom.L q1817) Oom.dotZ)))) _ (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q1818)) q1941 q1962
                                                          have q1964 := Oom.fuse_cancel _ _ _ _ _ _ q1827 q1938 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1965 := Oom.fuse_both _ _ _ _ _ _ q1964 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                          have q1966 := Oom.fuse_pos _ _ _ _ _ _ q1965 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1963)
                                                          have q1967 := Oom.fuse_left _ _ _ _ _ _ q1811 q1938 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          let q1968 := Oom.L (q1818 + 1)
                                                          have q1969 := Oom.fuse_cancel _ _ _ _ _ _ q1967 q1968 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q1970 := Oom.fuse_both _ _ _ _ _ _ q1969 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q1971 := Oom.fuse_neg _ _ _ _ _ _ q1970 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1966
                                                          have q1972 := Oom.fuse_left _ _ _ _ _ _ q69 q50 (Int.negSucc 3) (Int.negSucc 3) rfl
                                                          have q1973 := Oom.fuse_cancel _ _ _ _ _ _ q1972 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1974 := Oom.fuse_both _ _ _ _ _ _ q1973 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                          have q1975 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true)
                                                          have q1976 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) q1975
                                                          have q1977 := Oom.fuse_pos _ _ _ _ _ _ q1974 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1855 q1976
                                                          have q1978 := Oom.fuse_left _ _ _ _ _ _ q1811 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1979 := Oom.fuse_cancel _ _ _ _ _ _ q1978 q1968 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q1980 := Oom.fuse_both _ _ _ _ _ _ q1979 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q1981 := Oom.fuse_neg _ _ _ _ _ _ q1980 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1977
                                                          have q1982 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1968 (Oom.dot (Int.ofNat 1) q1938 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                            (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1968 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ q1819 q1971 q1981
                                                          have q1983 := Oom.fuse_cancel _ _ _ _ _ _ q1827 q1968 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1984 := Oom.fuse_both _ _ _ _ _ _ q1983 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                                                          have q1985 := Oom.fuse_pos _ _ _ _ _ _ q1984 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1982)
                                                          have q1986 := Oom.fuse_left _ _ _ _ _ _ q1811 q1968 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1987 := Oom.fuse_cancel _ _ _ _ _ _ q1986 q1812 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q1988 := Oom.fuse_both _ _ _ _ _ _ q1987 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                          have q1989 := Oom.fuse_neg _ _ _ _ _ _ q1988 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1985
                                                          have q1990 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1812 (Oom.dot (Int.ofNat 1) q1968 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _
                                                            (@Oom.C.add _ _)) q1989
                                                          have q1991 := Oom.fuse_cancel _ _ _ _ _ _ q1827 q1812 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1992 := Oom.fuse_both _ _ _ _ _ _ q1991 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                                                          have q1993 := Oom.fuse_pos _ _ _ _ _ _ q1992 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1990)
                                                          have q1994 := Oom.fuse_neg _ _ _ _ _ _ q1815 rfl rfl rfl false false q1993
                                                          have q1995 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1797 (Oom.dot (Int.ofNat 1) q1812 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _
                                                            (@Oom.eq_le _ _ (@width_fin q1046))) q1994
                                                          have q1996 := Oom.fuse_pos _ _ _ _ _ _ q1799 rfl rfl rfl true _ q1810 (Oom.FM.Forward.toHolds _ _ q1995)
                                                          have q1997 := Oom.fuse_left _ _ _ _ _ _ q421 q1797 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1998 := Oom.fuse_cancel _ _ _ _ _ _ q1997 q1790 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q1999 := Oom.fuse_both _ _ _ _ _ _ q1998 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                          have q2000 := Oom.fuse_neg _ _ _ _ _ _ q1999 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1996
                                                          have q2001 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1790 (Oom.dot (Int.ofNat 1) (Oom.L (width (Fin q1045))) Oom.dotZ))))
                                                            (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1790 (Oom.dot (Int.ofNat 1) q1797 Oom.dotZ)))) _ (And.left (Oom.Laws.L_add_up _ _ _ q1512)) q1793 q2000
                                                          have q2002 := Oom.fuse_cancel _ _ _ _ _ _ q411 q1790 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q2003 := Oom.fuse_both _ _ _ _ _ _ q2002 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
                                                          have q2004 := Oom.fuse_pos _ _ _ _ _ _ q2003 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2001)
                                                          have q2005 := Oom.fuse_left _ _ _ _ _ _ q421 q1790 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          let q2006 := Oom.L q1434
                                                          have q2007 := Oom.fuse_cancel _ _ _ _ _ _ q2005 q2006 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q2008 := Oom.fuse_both _ _ _ _ _ _ q2007 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                                          have q2009 := Oom.fuse_neg _ _ _ _ _ _ q2008 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2004
                                                          have q2010 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2006 (Oom.dot (Int.ofNat 1) q1790 Oom.dotZ)))) _
                                                            (@Oom.Laws.L_leRow q1434 _ (@Oom.eq_le q1434 _ (@width_prod _ _ _ _ (@instFinitePinFin q1045) (@instFinitePinFin q1046)))) q2009
                                                          have q2011 := Oom.fuse_cancel _ _ _ _ _ _ q411 q2006 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q2012 := Oom.fuse_both _ _ _ _ _ _ q2011 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
                                                          have q2013 := Oom.fuse_pos _ _ _ _ _ _ q2012 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2010)
                                                          have q2014 := Oom.fuse_left _ _ _ _ _ _ q421 q2006 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q2015 := Oom.fuse_cancel _ _ _ _ _ _ q2014 q1437 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q2016 := Oom.fuse_both _ _ _ _ _ _ q2015 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                                          have q2017 := Oom.fuse_neg _ _ _ _ _ _ q2016 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2013
                                                          have q2018 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1437 (Oom.dot (Int.ofNat 1) q2006 Oom.dotZ)))) _
                                                            (Oom.Laws.L_leRow _ _ q1511) q2017
                                                          have q2019 := Oom.fuse_pos _ _ _ _ _ _ q1448 rfl rfl rfl true _ q1509 (Oom.FM.Forward.toHolds _ _ q2018)
                                                          have q2020 := Oom.fuse_neg _ _ _ _ _ _ q1444 rfl rfl rfl false false q2019
                                                          have q2021 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2532) (Int.ofNat 1)
                                                          have q2022 := Oom.fuse_right _ _ _ _ _ _ q2021 q22 (Int.negSucc 999999999999999999) (Int.negSucc 2531999999999999999999) rfl
                                                          have q2023 := Oom.fuse_cancel _ _ _ _ _ _ q2022 q24 (Int.negSucc 2531) (Int.ofNat 1) rfl
                                                          have q2024 := Oom.fuse_both _ _ _ _ _ _ q2023 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q2025 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2532000000000000000000) (Int.ofNat 1)
                                                          have q2026 := Oom.fuse_right _ _ _ _ _ _ q2025 q50 (Int.negSucc 999999999999999999) (Int.negSucc 2531999999999999999999999999999999999999) rfl
                                                          have q2027 := Oom.fuse_cancel _ _ _ _ _ _ q2026 q22 (Int.negSucc 2531999999999999999999) (Int.ofNat 1) rfl
                                                          have q2028 := Oom.fuse_both _ _ _ _ _ _ q2027 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q2029 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2532000000000000000000000000000000000000) (Int.ofNat 1)
                                                          have q2030 := Oom.fuse_right _ _ _ _ _ _ q2029 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 2531999999999999999999999999999999999999999999999999999999) rfl
                                                          have q2031 := Oom.fuse_cancel _ _ _ _ _ _ q2030 q50 (Int.negSucc 2531999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2032 := Oom.fuse_both _ _ _ _ _ _ q2031 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q2033 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2532000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                                                          have q2034 := @Eq.refl ℤ (Int.negSucc 2531999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                          have q2035 := Oom.fuse_right _ _ _ _ _ _ q2033 q58 (Int.negSucc 999999999999999999999999999999999999)
                                                            (Int.negSucc 2531999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q2034
                                                          have q2036 := Oom.fuse_cancel _ _ _ _ _ _ q2035 (Oom.V c.R) (Int.negSucc 2531999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2037 := Oom.fuse_both _ _ _ _ _ _ q2036 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q2038 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2532000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                            (Int.ofNat 2532000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                          have q2039 := Oom.fuse_cancel _ _ _ _ _ _ q2038 q58 (Int.negSucc 2531999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1)
                                                            (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2040 := @Eq.refl ℤ (Int.negSucc 2532000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                          have q2041 := Oom.fuse_both _ _ _ _ _ _ q2039 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q2040
                                                          have q2042 := Oom.fuse_pos _ _ _ _ _ _ q2041 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q77
                                                          have q2043 := Oom.fuse_pos _ _ _ _ _ _ q2037 rfl rfl rfl true _ q2042 q120
                                                          have q2044 := Oom.fuse_pos _ _ _ _ _ _ q2032 rfl rfl rfl true _ q2043 q135
                                                          have q2045 := Oom.fuse_pos _ _ _ _ _ _ q2028 rfl rfl rfl true _ q2044 q150
                                                          have q2046 := Oom.fuse_pos _ _ _ _ _ _ q2024 rfl rfl rfl true _ q2045 q165
                                                          have q2047 := Oom.fuse_right _ _ _ _ _ _ q554 q24 (Int.ofNat 10128) (Int.negSucc 2531) rfl
                                                          have q2048 := Oom.fuse_cancel _ _ _ _ _ _ q2047 q1436 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q2049 := Oom.fuse_both _ _ _ _ _ _ q2048 Oom.dotU (Int.negSucc 0) (Int.ofNat 3) (Int.negSucc 0) rfl
                                                          have q2050 := Oom.fuse_neg _ _ _ _ _ _ q2049 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2046
                                                          have q2051 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1440 q2020 q2050)
                                                          have q2052 := Oom.fuse_cancel _ _ _ _ _ _ q69 q24 (Int.negSucc 10127) (Int.ofNat 10128) rfl
                                                          have q2053 := Oom.fuse_cancel _ _ _ _ _ _ q2052 q1436 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q2054 := Oom.fuse_both _ _ _ _ _ _ q2053 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
                                                          have q2055 := Oom.fuse_pos _ _ _ _ _ _ q2054 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2051
                                                          have q2056 := Oom.fuse_left _ _ _ _ _ _ q1034 q1436 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          let q2057 := @Oom.L (@Finset.sum (Fin q1038) ℕ _ (@univ (Fin q1038) (Fintype.ofFinite (Fin q1038))) (fun i => q1434))
                                                          have q2058 := Oom.fuse_cancel _ _ _ _ _ _ q2056 q2057 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q2059 := Oom.fuse_both _ _ _ _ _ _ q2058 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                                          have q2060 := Oom.fuse_neg _ _ _ _ _ _ q2059 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2055
                                                          have q2061 := @Oom.sum_bound (Fin q1038) (Fintype.ofFinite (Fin q1038)) (fun i => q1434)
                                                          have q2062 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2057 (Oom.dot (Int.ofNat 1) q1436 Oom.dotZ)))) _
                                                            (Oom.Laws.L_leRow _ _ q2061) q2060
                                                          have q2063 := Oom.fuse_cancel _ _ _ _ _ _ q2052 q2057 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q2064 := Oom.fuse_both _ _ _ _ _ _ q2063 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
                                                          have q2065 := Oom.fuse_pos _ _ _ _ _ _ q2064 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2062)
                                                          have q2066 := Oom.fuse_left _ _ _ _ _ _ q1034 q2057 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          let q2067 := Oom.L (tally fun (i : Fin q1038) => q1434)
                                                          have q2068 := Oom.fuse_cancel _ _ _ _ _ _ q2066 q2067 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q2069 := Oom.fuse_both _ _ _ _ _ _ q2068 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                                          have q2070 := Oom.fuse_neg _ _ _ _ _ _ q2069 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2065
                                                          have q2071 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2067 (Oom.dot (Int.ofNat 1) q2057 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _
                                                            (@Oom.eq_le _ _ rfl)) q2070
                                                          have q2072 := Oom.fuse_cancel _ _ _ _ _ _ q2052 q2067 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q2073 := Oom.fuse_both _ _ _ _ _ _ q2072 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
                                                          have q2074 := Oom.fuse_pos _ _ _ _ _ _ q2073 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2071)
                                                          have q2075 := Oom.fuse_left _ _ _ _ _ _ q1034 q2067 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          let q2076 := Oom.L q1273
                                                          have q2077 := Oom.fuse_cancel _ _ _ _ _ _ q2075 q2076 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q2078 := Oom.fuse_both _ _ _ _ _ _ q2077 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                                          have q2079 := Oom.fuse_neg _ _ _ _ _ _ q2078 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2074
                                                          have q2080 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2076 (Oom.dot (Int.ofNat 1) q2067 Oom.dotZ)))) _
                                                            (@Oom.Laws.L_leRow q1273 _ (@Oom.eq_le q1273 _ (@width_pi _ _ _ q1043 (fun (q1044 : Fin q1038) => q1047)))) q2079
                                                          have q2081 := Oom.fuse_cancel _ _ _ _ _ _ q2052 q2076 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q2082 := Oom.fuse_both _ _ _ _ _ _ q2081 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
                                                          have q2083 := Oom.fuse_pos _ _ _ _ _ _ q2082 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2080)
                                                          have q2084 := Oom.fuse_left _ _ _ _ _ _ q1034 q2076 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q2085 := Oom.fuse_cancel _ _ _ _ _ _ q2084 q1429 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q2086 := Oom.fuse_both _ _ _ _ _ _ q2085 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                                          have q2087 := Oom.fuse_neg _ _ _ _ _ _ q2086 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2083
                                                          have q2088 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1429 (Oom.dot (Int.ofNat 1) (Oom.L q1272) Oom.dotZ)))) (Oom.Miss false
                                                            (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1429 (Oom.dot (Int.ofNat 1) q2076 Oom.dotZ)))) _ (And.left q1274) q1432 q2087
                                                          have q2089 := Oom.fuse_cancel _ _ _ _ _ _ q2052 q1429 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q2090 := Oom.fuse_both _ _ _ _ _ _ q2089 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
                                                          have q2091 := Oom.fuse_pos _ _ _ _ _ _ q2090 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2088)
                                                          have q2092 := Oom.fuse_left _ _ _ _ _ _ q1034 q1429 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          let q2093 := Oom.L q1050
                                                          have q2094 := Oom.fuse_cancel _ _ _ _ _ _ q2092 q2093 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q2095 := Oom.fuse_both _ _ _ _ _ _ q2094 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                                                          have q2096 := Oom.fuse_neg _ _ _ _ _ _ q2095 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2091
                                                          have q2097 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2093 (Oom.dot (Int.ofNat 1) q1429 Oom.dotZ)))) _
                                                            (@Oom.Laws.L_leRow q1050 _ (@Oom.eq_le q1050 _ (@width_prod _ _ _ _ q1042 q1048))) q2096
                                                          have q2098 := Oom.fuse_cancel _ _ _ _ _ _ q2052 q2093 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q2099 := Oom.fuse_both _ _ _ _ _ _ q2098 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
                                                          have q2100 := Oom.fuse_pos _ _ _ _ _ _ q2099 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2097)
                                                          have q2101 := Oom.fuse_left _ _ _ _ _ _ q1034 q2093 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q2102 := Oom.fuse_cancel _ _ _ _ _ _ q2101 q1268 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q2103 := Oom.fuse_both _ _ _ _ _ _ q2102 Oom.dotU (Int.ofNat 1) (Int.ofNat 5) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                                                          have q2104 := Oom.fuse_neg _ _ _ _ _ _ q2103 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2100
                                                          have q2105 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1268 (Oom.dot (Int.ofNat 1) q1052 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                            (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1268 (Oom.dot (Int.ofNat 1) q2093 Oom.dotZ)))) _ (And.left q1051) q1271 q2104
                                                          have q2106 := Oom.fuse_cancel _ _ _ _ _ _ q2052 q1268 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q2107 := Oom.fuse_both _ _ _ _ _ _ q2106 Oom.dotU (Int.negSucc 4) (Int.ofNat 5) (Int.ofNat 0) rfl
                                                          have q2108 := Oom.fuse_pos _ _ _ _ _ _ q2107 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2105)
                                                          have q2109 := Oom.fuse_left _ _ _ _ _ _ q1034 q1268 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          let q2110 := Oom.L (width (Fin q1038 × (Fin q1039 → Bool) × (Fin q1038 → Fin q1045 × Fin q1046)))
                                                          have q2111 := Oom.fuse_cancel _ _ _ _ _ _ q2109 q2110 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q2112 := Oom.fuse_both _ _ _ _ _ _ q2111 Oom.dotU (Int.ofNat 0) (Int.ofNat 5) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
                                                          have q2113 := Oom.fuse_neg _ _ _ _ _ _ q2112 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2108
                                                          have q2114 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2110 (Oom.dot (Int.ofNat 1) q1268 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
                                                            (Oom.eq_le _ _ q1049)) q2113
                                                          have q2115 := Oom.fuse_cancel _ _ _ _ _ _ q2052 q2110 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q2116 := Oom.fuse_both _ _ _ _ _ _ q2115 Oom.dotU (Int.negSucc 4) (Int.ofNat 5) (Int.ofNat 0) rfl
                                                          have q2117 := Oom.fuse_pos _ _ _ _ _ _ q2116 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2114)
                                                          have q2118 := Oom.fuse_left _ _ _ _ _ _ q1034 q2110 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q2119 := Oom.fuse_cancel _ _ _ _ _ _ q2118 (Oom.L (width (Scale.Job c))) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q2120 := Oom.fuse_both _ _ _ _ _ _ q2119 Oom.dotU (Int.ofNat 0) (Int.ofNat 5) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
                                                          have q2121 := Oom.fuse_neg _ _ _ _ _ _ q2120 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2117
                                                          have q2122 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (width (Scale.Job c))) (Oom.dot (Int.ofNat 1) q2110 Oom.dotZ)))) _
                                                            (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@Scale.Job.bus_width c))) q2121
                                                          have q2123 := Oom.fuse_cancel _ _ _ _ _ _ q2052 (Oom.L (width (Scale.Job c))) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q2124 := Oom.fuse_both _ _ _ _ _ _ q2123 Oom.dotU (Int.negSucc 4) (Int.ofNat 5) (Int.ofNat 0) rfl
                                                          have q2125 := Oom.fuse_pos _ _ _ _ _ _ q2124 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2122)
                                                          have q2126 := Oom.fuse_neg _ _ _ _ _ _ q1037 rfl rfl rfl false false q2125
                                                          have q2127 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1001 (Oom.dot (Int.ofNat 1) (Oom.L (width (Scale.Job c))) Oom.dotZ)))) _
                                                            (Oom.Laws.L_leRow _ _ (peak_le q1033)) q2126
                                                          have q2128 := Oom.fuse_pos _ _ _ _ _ _ q1015 rfl rfl rfl true _ q1031 (Oom.FM.Forward.toHolds _ _ q2127)
                                                          have q2129 := Oom.fuse_neg _ _ _ _ _ _ q1008 rfl rfl rfl false false q2128
                                                          have q2130 := Oom.fuse_left _ _ _ _ _ _ q205 q24 (Int.negSucc 2000020127) (Int.negSucc 2000020127) rfl
                                                          have q2131 := Oom.fuse_left _ _ _ _ _ _ q2130 q26 (Int.ofNat 10) (Int.ofNat 10) rfl
                                                          have q2132 := Oom.fuse_both _ _ _ _ _ _ q2131 q28 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000) (@Eq.refl ℤ (Int.negSucc 1000000000000000000))
                                                          have q2133 := Oom.fuse_cancel _ _ _ _ _ _ q2132 q30 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2134 := Oom.fuse_both _ _ _ _ _ _ q2133 Oom.dotU (Int.negSucc 5) (Int.ofNat 0) (Int.negSucc 5) rfl
                                                          have q2135 := Oom.fuse_left _ _ _ _ _ _ q213 q24 (Int.negSucc 2000020127) (Int.negSucc 1000010063) rfl
                                                          have q2136 := Oom.fuse_both _ _ _ _ _ _ q2135 q26 (Int.ofNat 10) (Int.negSucc 999999999999999999) (Int.negSucc 500000000000000000499999999999999994) rfl
                                                          have q2137 := Oom.fuse_cancel _ _ _ _ _ _ q2136 q28 (Int.negSucc 1000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2138 := Oom.fuse_both _ _ _ _ _ _ q2137 Oom.dotU (Int.negSucc 5) (Int.ofNat 0) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 5))
                                                          have q2139 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 500000000000000000499999999999999995000000001000010064) (Int.ofNat 3)
                                                          have q2140 := @Eq.refl ℤ (Int.negSucc 500000000000000000499999999999999995000000001000010063999999999999999997)
                                                          have q2141 := Oom.fuse_both _ _ _ _ _ _ q2139 q22 (Int.ofNat 2) (Int.negSucc 999999999999999999)
                                                            (Int.negSucc 166666666666666666833333333333333331666666667000003354666666666666666665) q2140
                                                          have q2142 := Oom.fuse_cancel _ _ _ _ _ _ q2141 q24 (Int.negSucc 500000000000000000499999999999999995000000001000010063) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2143 := Oom.fuse_both _ _ _ _ _ _ q2142 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 2))
                                                          have q2144 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 166666666666666666833333333333333331666666667000003354666666666666666666) (Int.ofNat 1)
                                                          have q2145 := @Eq.refl ℤ (Int.negSucc 166666666666666666833333333333333331666666667000003354666666666666666665999999999999999999)
                                                          have q2146 := Oom.fuse_right _ _ _ _ _ _ q2144 q50 (Int.negSucc 999999999999999999)
                                                            (Int.negSucc 166666666666666666833333333333333331666666667000003354666666666666666665999999999999999999) q2145
                                                          have q2147 := Oom.fuse_cancel _ _ _ _ _ _ q2146 q22 (Int.negSucc 166666666666666666833333333333333331666666667000003354666666666666666665) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2148 := Oom.fuse_both _ _ _ _ _ _ q2147 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q2149 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 166666666666666666833333333333333331666666667000003354666666666666666666000000000000000000) (Int.ofNat 1)
                                                          have q2150 := @Eq.refl ℤ (Int.negSucc 166666666666666666833333333333333331666666667000003354666666666666666665999999999999999999999999999999999999)
                                                          have q2151 := Oom.fuse_right _ _ _ _ _ _ q2149 (Oom.V c.R) (Int.negSucc 999999999999999999)
                                                            (Int.negSucc 166666666666666666833333333333333331666666667000003354666666666666666665999999999999999999999999999999999999) q2150
                                                          have q2152 := Oom.fuse_cancel _ _ _ _ _ _ q2151 q50 (Int.negSucc 166666666666666666833333333333333331666666667000003354666666666666666665999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ
                                                            (Int.ofNat 0))
                                                          have q2153 := Oom.fuse_both _ _ _ _ _ _ q2152 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q2154 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 166666666666666666833333333333333331666666667000003354666666666666666666000000000000000000000000000000000000) (Int.ofNat 1)
                                                          have q2155 := @Eq.refl ℤ (Int.negSucc 166666666666666666833333333333333331666666667000003354666666666666666665999999999999999999999999999999999999999999999999999999999999999999999999)
                                                          have q2156 := Oom.fuse_right _ _ _ _ _ _ q2154 q58 (Int.negSucc 999999999999999999999999999999999999)
                                                            (Int.negSucc 166666666666666666833333333333333331666666667000003354666666666666666665999999999999999999999999999999999999999999999999999999999999999999999999) q2155
                                                          have q2157 := Oom.fuse_cancel _ _ _ _ _ _ q2156 (Oom.V c.R) (Int.negSucc 166666666666666666833333333333333331666666667000003354666666666666666665999999999999999999999999999999999999)
                                                            (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2158 := Oom.fuse_both _ _ _ _ _ _ q2157 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q2159 := Oom.fuse_nil (Int.ofNat 1)
                                                            (Int.ofNat 166666666666666666833333333333333331666666667000003354666666666666666666000000000000000000000000000000000000000000000000000000000000000000000000)
                                                            (Int.ofNat 166666666666666666833333333333333331666666667000003354666666666666666666000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                          have q2160 := Oom.fuse_cancel _ _ _ _ _ _ q2159 q58
                                                            (Int.negSucc 166666666666666666833333333333333331666666667000003354666666666666666665999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1)
                                                            (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2161 := @Eq.refl ℤ (Int.negSucc 166666666666666666833333333333333331666666667000003354666666666666666666000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                          have q2162 := Oom.fuse_both _ _ _ _ _ _ q2160 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q2161
                                                          have q2163 := Oom.fuse_pos _ _ _ _ _ _ q2162 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q77
                                                          have q2164 := Oom.fuse_pos _ _ _ _ _ _ q2158 rfl rfl rfl true _ q2163 q120
                                                          have q2165 := Oom.fuse_pos _ _ _ _ _ _ q2153 rfl rfl rfl true _ q2164 q135
                                                          have q2166 := Oom.fuse_pos _ _ _ _ _ _ q2148 rfl rfl rfl true _ q2165 q150
                                                          have q2167 := Oom.fuse_pos _ _ _ _ _ _ q2143 rfl rfl rfl true _ q2166 q165
                                                          have q2168 := Oom.fuse_both _ _ _ _ _ _ q866 q24 (Int.negSucc 1000010063) (Int.negSucc 999999999999999999) (Int.negSucc 500000000000000000499999999999999995000000001000010063) rfl
                                                          have q2169 := Oom.fuse_cancel _ _ _ _ _ _ q2168 q26 (Int.negSucc 500000000000000000499999999999999994) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2170 := Oom.fuse_both _ _ _ _ _ _ q2169 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                                          have q2171 := Oom.fuse_pos _ _ _ _ _ _ q2170 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2167 q256
                                                          have q2172 := Oom.fuse_pos _ _ _ _ _ _ q2138 rfl rfl rfl true _ q2171 q271
                                                          have q2173 := Oom.fuse_pos _ _ _ _ _ _ q2134 rfl rfl rfl true _ q2172 q286
                                                          have q2174 := Oom.fuse_cancel _ _ _ _ _ _ q31 q1000 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q2175 := Oom.fuse_both _ _ _ _ _ _ q2174 Oom.dotU (Int.negSucc 0) (Int.ofNat 5) (Int.negSucc 5) (@Eq.refl ℤ (Int.negSucc 5))
                                                          have q2176 := Oom.fuse_neg _ _ _ _ _ _ q2175 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2173
                                                          have q2177 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1004 q2129 q2176)
                                                          have q2178 := Oom.fuse_cancel _ _ _ _ _ _ q921 q1000 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q2179 := Oom.fuse_both _ _ _ _ _ _ q2178 Oom.dotU (Int.negSucc 4) (Int.ofNat 5) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2180 := Oom.fuse_pos _ _ _ _ _ _ q2179 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2177
                                                          have q2181 := Oom.fuse_left _ _ _ _ _ _ q31 q1000 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q2182 := Oom.fuse_cancel _ _ _ _ _ _ q2181 (@Oom.L (@Finset.sum (Fin (Nat.card I)) ℕ _ (@univ (Fin (Nat.card I)) (Fintype.ofFinite (Fin (Nat.card I)))) (fun i => width
                                                            (Scale.Job c)))) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2183 := Oom.fuse_both _ _ _ _ _ _ q2182 Oom.dotU (Int.ofNat 0) (Int.ofNat 5) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
                                                          have q2184 := Oom.fuse_neg _ _ _ _ _ _ q2183 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2180
                                                          have q2185 := @Oom.sum_bound (Fin (Nat.card I)) (Fintype.ofFinite (Fin (Nat.card I))) (fun i => width (Scale.Job c))
                                                          have q2186 := Oom.FM.Forward.lift1 (@Oom.Miss false (@Oom.dot (Int.ofNat 0) Oom.dotU (@Oom.dot (Int.negSucc 0) (@Oom.L (@Finset.sum (Fin (Nat.card I)) ℕ _ (@univ (Fin (Nat.card I))
                                                            (Fintype.ofFinite (Fin (Nat.card I)))) (fun i => width (Scale.Job c)))) (Oom.dot (Int.ofNat 1) q1000 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q2185) q2184
                                                          have q2187 := Oom.fuse_cancel _ _ _ _ _ _ q921 (@Oom.L (@Finset.sum (Fin (Nat.card I)) ℕ _ (@univ (Fin (Nat.card I)) (Fintype.ofFinite (Fin (Nat.card I)))) (fun i => width
                                                            (Scale.Job c)))) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q2188 := Oom.fuse_both _ _ _ _ _ _ q2187 Oom.dotU (Int.negSucc 4) (Int.ofNat 5) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2189 := Oom.fuse_pos _ _ _ _ _ _ q2188 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2186)
                                                          have q2190 := Oom.fuse_left _ _ _ _ _ _ q31 (@Oom.L (@Finset.sum (Fin (Nat.card I)) ℕ _ (@univ (Fin (Nat.card I)) (Fintype.ofFinite (Fin (Nat.card I)))) (fun i => width
                                                            (Scale.Job c)))) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q2191 := Oom.fuse_cancel _ _ _ _ _ _ q2190 (Oom.L q996) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2192 := Oom.fuse_both _ _ _ _ _ _ q2191 Oom.dotU (Int.ofNat 0) (Int.ofNat 5) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
                                                          have q2193 := Oom.fuse_neg _ _ _ _ _ _ q2192 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2189
                                                          have q2194 := Oom.FM.Forward.lift1 (@Oom.Miss false (@Oom.dot (Int.ofNat 0) Oom.dotU (@Oom.dot (Int.negSucc 0) (Oom.L q996) (@Oom.dot (Int.ofNat 1) (@Oom.L (@Finset.sum (Fin
                                                            (Nat.card I)) ℕ _ (@univ (Fin (Nat.card I)) (Fintype.ofFinite (Fin (Nat.card I)))) (fun i => width (Scale.Job c)))) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
                                                            (Oom.eq_le q996 _ q997)) q2193
                                                          have q2195 := Oom.fuse_cancel _ _ _ _ _ _ q921 (Oom.L q996) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q2196 := Oom.fuse_both _ _ _ _ _ _ q2195 Oom.dotU (Int.negSucc 4) (Int.ofNat 5) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2197 := Oom.fuse_pos _ _ _ _ _ _ q2196 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2194)
                                                          have q2198 := Oom.fuse_left _ _ _ _ _ _ q31 (Oom.L q996) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q2199 := Oom.fuse_cancel _ _ _ _ _ _ q2198 (Oom.L q993) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2200 := Oom.fuse_both _ _ _ _ _ _ q2199 Oom.dotU (Int.ofNat 0) (Int.ofNat 5) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
                                                          have q2201 := Oom.fuse_neg _ _ _ _ _ _ q2200 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2197
                                                          have q2202 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q993) (Oom.dot (Int.ofNat 1) (Oom.L q996) Oom.dotZ)))) _ q995 q2201
                                                          have q2203 := Oom.fuse_cancel _ _ _ _ _ _ q921 (Oom.L q993) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q2204 := Oom.fuse_both _ _ _ _ _ _ q2203 Oom.dotU (Int.negSucc 4) (Int.ofNat 5) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2205 := Oom.fuse_pos _ _ _ _ _ _ q2204 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2202)
                                                          let q2206 := Oom.L (q993 + width (Signed q991))
                                                          have q2207 := Oom.fuse_left _ _ _ _ _ _ q31 (Oom.L q993) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q2208 := Oom.fuse_cancel _ _ _ _ _ _ q2207 q2206 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2209 := Oom.fuse_both _ _ _ _ _ _ q2208 Oom.dotU (Int.ofNat 1) (Int.ofNat 6) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
                                                          have q2210 := Oom.fuse_neg _ _ _ _ _ _ q2209 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2205
                                                          have q2211 := Oom.fuse_both _ _ _ _ _ _ q205 q24 (Int.negSucc 2000020127) (Int.ofNat 10000) (Int.negSucc 2000010127) rfl
                                                          have q2212 := Oom.fuse_left _ _ _ _ _ _ q2211 q26 (Int.ofNat 10) (Int.ofNat 10) rfl
                                                          have q2213 := Oom.fuse_left _ _ _ _ _ _ q2212 q28 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q2214 := Oom.fuse_left _ _ _ _ _ _ q2213 q30 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          let q2215 := Oom.L (width (Signed q991))
                                                          have q2216 := Oom.fuse_cancel _ _ _ _ _ _ q2214 q2215 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q2217 := Oom.fuse_both _ _ _ _ _ _ q2216 Oom.dotU (Int.negSucc 4) (Int.ofNat 5) (Int.ofNat 0) rfl
                                                          have q2218 := Oom.fuse_left _ _ _ _ _ _ q205 q24 (Int.negSucc 2000010127) (Int.negSucc 2000010127) rfl
                                                          have q2219 := Oom.fuse_left _ _ _ _ _ _ q2218 q26 (Int.ofNat 10) (Int.ofNat 10) rfl
                                                          have q2220 := Oom.fuse_both _ _ _ _ _ _ q2219 q28 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000) (@Eq.refl ℤ (Int.negSucc 1000000000000000000))
                                                          have q2221 := Oom.fuse_cancel _ _ _ _ _ _ q2220 q30 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2222 := Oom.fuse_both _ _ _ _ _ _ q2221 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q2223 := Oom.fuse_left _ _ _ _ _ _ q213 q24 (Int.negSucc 2000010127) (Int.negSucc 1000005063) rfl
                                                          have q2224 := Oom.fuse_both _ _ _ _ _ _ q2223 q26 (Int.ofNat 10) (Int.negSucc 999999999999999999) (Int.negSucc 500000000000000000499999999999999994) rfl
                                                          have q2225 := Oom.fuse_cancel _ _ _ _ _ _ q2224 q28 (Int.negSucc 1000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2226 := Oom.fuse_both _ _ _ _ _ _ q2225 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2227 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 250000000000000000249999999999999997500000000500002532)
                                                            (Int.ofNat 250000000000000000249999999999999997500000000500002531999999999999999999)
                                                          have q2228 := @Eq.refl ℤ (Int.negSucc 250000000000000000249999999999999997500000000500002531999999999999999998)
                                                          have q2229 := Oom.fuse_both _ _ _ _ _ _ q2227 q22 (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 0) q2228
                                                          have q2230 := Oom.fuse_cancel _ _ _ _ _ _ q2229 q24 (Int.negSucc 250000000000000000249999999999999997500000000500002531) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2231 := Oom.fuse_both _ _ _ _ _ _ q2230 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2232 := Oom.fuse_pos _ _ _ _ _ _ q2231 rfl rfl rfl true _ q241 q165
                                                          have q2233 := Oom.fuse_both _ _ _ _ _ _ q219 q24 (Int.negSucc 1000005063) (Int.negSucc 999999999999999999) (Int.negSucc 250000000000000000249999999999999997500000000500002531) rfl
                                                          have q2234 := Oom.fuse_cancel _ _ _ _ _ _ q2233 q26 (Int.negSucc 500000000000000000499999999999999994) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2235 := Oom.fuse_both _ _ _ _ _ _ q2234 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2236 := Oom.fuse_pos _ _ _ _ _ _ q2235 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2232 q256
                                                          have q2237 := Oom.fuse_pos _ _ _ _ _ _ q2226 rfl rfl rfl true _ q2236 q271
                                                          have q2238 := Oom.fuse_pos _ _ _ _ _ _ q2222 rfl rfl rfl true _ q2237 q286
                                                          let q2239 := 2 * q991
                                                          let q2240 := max (Nat.clog 2 q2239) (Nat.clog 2 1)
                                                          have q2241 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q2240 + 1)))
                                                          let q2242 := Nat.clog 2 q991
                                                          have q2243 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (Nat.clog 2 2 + q2242))
                                                          have q2244 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                            (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003)
                                                          have q2245 := Oom.fuse_cancel _ _ _ _ _ _ q2244 q58 (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1)
                                                            (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2246 := @Eq.refl ℤ (Int.negSucc 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002)
                                                          have q2247 := Oom.fuse_both _ _ _ _ _ _ q2245 Oom.dotU (Int.negSucc 2) (Int.negSucc 999999999999999999) (Int.negSucc 0) q2246
                                                          have q2248 := Oom.fuse_pos _ _ _ _ _ _ q2247 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q77
                                                          have q2249 := Oom.fuse_both _ _ _ _ _ _ q477 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) rfl
                                                          have q2250 := Oom.fuse_pos _ _ _ _ _ _ q2249 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2248 q120
                                                          have q2251 := Oom.fuse_both _ _ _ _ _ _ q472 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) rfl
                                                          have q2252 := Oom.fuse_pos _ _ _ _ _ _ q2251 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2250 q135
                                                          have q2253 := Oom.fuse_both _ _ _ _ _ _ q468 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) rfl
                                                          have q2254 := Oom.fuse_pos _ _ _ _ _ _ q2253 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2252 q150
                                                          have q2255 := Oom.fuse_both _ _ _ _ _ _ q464 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) rfl
                                                          have q2256 := Oom.fuse_pos _ _ _ _ _ _ q2255 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2254 q165
                                                          have q2257 := Oom.fuse_cancel _ _ _ _ _ _ q503 (Oom.L (Nat.clog 2 2)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q2258 := Oom.fuse_both _ _ _ _ _ _ q2257 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) rfl
                                                          have q2259 := Oom.fuse_pos _ _ _ _ _ _ q2258 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2256 (Oom.FM.Forward.toHolds _ _ q1557)
                                                          have q2260 := Oom.fuse_left _ _ _ _ _ _ q421 (Oom.L (Nat.clog 2 2)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          let q2261 := Oom.L (Nat.clog 2 2 + q2242)
                                                          have q2262 := Oom.fuse_cancel _ _ _ _ _ _ q2260 q2261 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q2263 := Oom.fuse_both _ _ _ _ _ _ q2262 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                                          have q2264 := Oom.fuse_neg _ _ _ _ _ _ q2263 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2259
                                                          let q2265 := Nat.clog 2 (c.r ^ 3)
                                                          have q2266 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q2265 + Nat.clog 2 c.E))
                                                          have q2267 := Oom.fuse_right _ _ _ _ _ _ q69 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q2268 := Oom.fuse_left _ _ _ _ _ _ q2267 q24 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                                          have q2269 := Oom.fuse_cancel _ _ _ _ _ _ q2268 (Oom.L c.R) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q2270 := Oom.fuse_both _ _ _ _ _ _ q2269 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2271 := Oom.fuse_left _ _ _ _ _ _ q462 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q2272 := Oom.fuse_right _ _ _ _ _ _ q2271 q22 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999) rfl
                                                          have q2273 := Oom.fuse_cancel _ _ _ _ _ _ q2272 q24 (Int.negSucc 9999) (Int.ofNat 1) rfl
                                                          have q2274 := Oom.fuse_both _ _ _ _ _ _ q2273 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2275 := Oom.fuse_left _ _ _ _ _ _ q466 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q2276 := Oom.fuse_right _ _ _ _ _ _ q2275 q50 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999999999999999999999) rfl
                                                          have q2277 := Oom.fuse_cancel _ _ _ _ _ _ q2276 q22 (Int.negSucc 9999999999999999999999) (Int.ofNat 1) rfl
                                                          have q2278 := Oom.fuse_both _ _ _ _ _ _ q2277 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2279 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000000000000000000000) (Int.ofNat 9999999999999999999999999999999999999999999999999999999999)
                                                          have q2280 := @Eq.refl ℤ (Int.negSucc 9999999999999999999999999999999999999999999999999999999998)
                                                          have q2281 := Oom.fuse_both _ _ _ _ _ _ q2279 (Oom.V c.R) (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 0) q2280
                                                          have q2282 := Oom.fuse_cancel _ _ _ _ _ _ q2281 q50 (Int.negSucc 9999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2283 := Oom.fuse_both _ _ _ _ _ _ q2282 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2284 := Oom.fuse_pos _ _ _ _ _ _ q2283 rfl rfl rfl true _ q236 q135
                                                          have q2285 := Oom.fuse_pos _ _ _ _ _ _ q2278 rfl rfl rfl true _ q2284 q150
                                                          have q2286 := Oom.fuse_pos _ _ _ _ _ _ q2274 rfl rfl rfl true _ q2285 q165
                                                          have q2287 := Oom.fuse_right _ _ _ _ _ _ q21 (Oom.V c.R) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q2288 := Oom.fuse_left _ _ _ _ _ _ q2287 (Oom.L (2 ^ c.R) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q2289 := Oom.fuse_cancel _ _ _ _ _ _ q2288 (Oom.L c.R) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q2290 := Oom.fuse_both _ _ _ _ _ _ q2289 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2291 := Oom.fuse_cancel _ _ _ _ _ _ q69 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q2292 := Oom.fuse_cancel _ _ _ _ _ _ q2291 (Oom.L (2 ^ c.R) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q2293 := Oom.fuse_both _ _ _ _ _ _ q2292 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q2294 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.R :))
                                                          have q2295 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.R)) (Oom.dot (Int.ofNat 1) (Oom.V c.R) Oom.dotZ)) :) q2294
                                                          have q2296 := Oom.fuse_pos _ _ _ _ _ _ q2293 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2295
                                                          have q2297 := Oom.fuse_neg _ _ _ _ _ _ q2290 rfl rfl rfl false false q2296
                                                          have q2298 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.R) (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.R)) Oom.dotZ))) :) _
                                                            (Oom.Laws.L_leRow _ _ (Scale.R_upper c)) q2297
                                                          have q2299 := Oom.fuse_pos _ _ _ _ _ _ q2270 rfl rfl rfl true _ q2286 (Oom.FM.Forward.toHolds _ _ q2298)
                                                          have q2300 := Oom.fuse_right _ _ _ _ _ _ q21 (Oom.L c.R) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          let q2301 := Oom.L (Nat.clog 2 c.r * 3)
                                                          have q2302 := Oom.fuse_left _ _ _ _ _ _ q2300 q2301 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q2303 := Oom.fuse_cancel _ _ _ _ _ _ q2302 (Oom.L q2265) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2304 := Oom.fuse_both _ _ _ _ _ _ q2303 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                          have q2307 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (Nat.clog 2 c.r * 3))
                                                          have q2309 := fun (q2305 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2301 (Oom.dot (Int.ofNat 1) (Oom.L 3) (Oom.dot (Int.ofNat 1) (Oom.L
                                                            (Nat.clog 2 c.r)) Oom.dotZ))))) (q2306 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2301 Oom.dotZ))) => And.left q2307 (@Oom.Order.restore _ _ _ _
                                                            (@Oom.Order.ins _ q2301 _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q2305) q2306
                                                          have q2310 := Oom.fuse_left _ _ _ _ _ _ q2300 (Oom.L (Nat.clog 2 c.r)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q2311 := Oom.fuse_left _ _ _ _ _ _ q2310 (Oom.L 3) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q2312 := Oom.fuse_cancel _ _ _ _ _ _ q2311 q2301 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2313 := Oom.fuse_both _ _ _ _ _ _ q2312 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                          have q2314 := Oom.fuse_left _ _ _ _ _ _ q69 (Oom.L c.R) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q2315 := Oom.fuse_left _ _ _ _ _ _ q2314 (Oom.L (Nat.clog 2 c.r)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q2316 := Oom.fuse_cancel _ _ _ _ _ _ q2315 (Oom.L 3) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q2317 := Oom.fuse_both _ _ _ _ _ _ q2316 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2318 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (Oom.eq_le _ _ (Scale.r_eq c)))
                                                          have q2319 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.C.two c.R))
                                                          have q2320 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 (2 ^ c.R))) (Oom.dot (Int.ofNat 1) (Oom.L c.R) Oom.dotZ)) :) q2319
                                                          have q2321 := Oom.fuse_cancel _ _ _ _ _ _ q69 (Oom.L c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q2322 := Oom.fuse_cancel _ _ _ _ _ _ q2321 (Oom.L (Nat.clog 2 (2 ^ c.R)) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q2323 := Oom.fuse_both _ _ _ _ _ _ q2322 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2324 := Oom.fuse_pos _ _ _ _ _ _ q2323 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2320
                                                          have q2325 := Oom.fuse_left _ _ _ _ _ _ q2300 (Oom.L (Nat.clog 2 (2 ^ c.R)) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q2326 := Oom.fuse_cancel _ _ _ _ _ _ q2325 (Oom.L (Nat.clog 2 c.r)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2327 := Oom.fuse_both _ _ _ _ _ _ q2326 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2328 := Oom.fuse_neg _ _ _ _ _ _ q2327 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2324
                                                          have q2329 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 c.r)) (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2
                                                            (2 ^ c.R))) Oom.dotZ))) :) _ q2318 q2328
                                                          have q2330 := Oom.fuse_cancel _ _ _ _ _ _ q2321 (Oom.L (Nat.clog 2 c.r)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q2331 := Oom.fuse_both _ _ _ _ _ _ q2330 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q2332 := Oom.fuse_pos _ _ _ _ _ _ q2331 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2329)
                                                          have q2333 := Oom.fuse_pos _ _ _ _ _ _ q2317 rfl rfl rfl true _ q2332 (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 3 rfl 2 (@Eq.refl Bool true)))
                                                          have q2334 := Oom.fuse_neg _ _ _ _ _ _ q2313 rfl rfl rfl false false q2333
                                                          have q2335 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 180)
                                                          have q2336 := Oom.fuse_cancel _ _ _ _ _ _ q2335 q1055 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q2337 := Oom.fuse_both _ _ _ _ _ _ q2336 Oom.dotU (Int.negSucc 120) (Int.negSucc 58) (Int.negSucc 0) rfl
                                                          have q2338 := Oom.fuse_pos _ _ _ _ _ _ q2337 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1189
                                                          let q2340 := Oom.L (shield 1000000000000000000 * c.R0)
                                                          have q2342 := fun (q2339 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.R) (Oom.dot (Int.negSucc 0) q2340 Oom.dotZ)))) => Oom.Laws.L_leRow _ _
                                                            (Scale.R_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q2340 _ _ _ rfl) q2339)
                                                          have q2343 := Oom.fuse_right _ _ _ _ _ _ q21 q1055 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q2344 := Oom.fuse_left _ _ _ _ _ _ q2343 q2340 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q2345 := Oom.fuse_cancel _ _ _ _ _ _ q2344 (Oom.L c.R) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q2346 := Oom.fuse_both _ _ _ _ _ _ q2345 Oom.dotU (Int.ofNat 0) (Int.negSucc 117) (Int.ofNat 118) (@Eq.refl ℤ (Int.ofNat 118))
                                                          have q2351 := fun (q2347 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q2340 (Oom.dot (Int.negSucc 0) (Oom.L c.R0) (Oom.dot (Int.negSucc 0) (Oom.L
                                                            (shield 1000000000000000000)) Oom.dotZ))))) (q2348 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (shield 1000000000000000000)) Oom.dotZ)))
                                                            (q2349 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.R0) Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _
                                                            (@Oom.Order.ins _ q2340 _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q2347) q2348 q2349
                                                          have q2352 := Oom.fuse_right _ _ _ _ _ _ q1180 q1055 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q2353 := Oom.fuse_left _ _ _ _ _ _ q2352 (Oom.L c.R0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q2354 := Oom.fuse_cancel _ _ _ _ _ _ q2353 q2340 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2355 := Oom.fuse_both _ _ _ _ _ _ q2354 Oom.dotU (Int.ofNat 0) (Int.negSucc 117) (Int.ofNat 118) (@Eq.refl ℤ (Int.ofNat 118))
                                                          have q2356 := Oom.fuse_left _ _ _ _ _ _ q69 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q2357 := Oom.fuse_cancel _ _ _ _ _ _ q2356 q1055 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q2358 := Oom.fuse_cancel _ _ _ _ _ _ q2357 (Oom.L c.R0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2359 := Oom.fuse_both _ _ _ _ _ _ q2358 Oom.dotU (Int.ofNat 118) (Int.negSucc 58) (Int.ofNat 59) (@Eq.refl ℤ (Int.ofNat 59))
                                                          let q2361 := Oom.L (shield 1000000000000000000 * c.M)
                                                          have q2363 := fun (q2360 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.R0) (Oom.dot (Int.negSucc 0) q2361 Oom.dotZ)))) => Oom.Laws.L_leRow _ _
                                                            (Scale.R0_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q2361 _ _ _ rfl) q2360)
                                                          let q2367 := Oom.dot (Int.negSucc 0) q1055 Oom.dotZ
                                                          have q2369 := fun (q2364 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q2361 (Oom.dot (Int.negSucc 0) q1055 (Oom.dot (Int.negSucc 0) (Oom.L
                                                            (shield 1000000000000000000)) Oom.dotZ))))) (q2365 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (shield 1000000000000000000)) Oom.dotZ)))
                                                            (q2366 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q2367)) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q2361 _ _ _
                                                            (@Oom.Order.step _ _ _ q1055 _ _ rfl) rfl) q2364) q2365 q2366
                                                          have q2370 := Oom.fuse_cancel _ _ _ _ _ _ q1180 q1055 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q2371 := Oom.fuse_cancel _ _ _ _ _ _ q2370 q2361 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2372 := Oom.fuse_both _ _ _ _ _ _ q2371 Oom.dotU (Int.ofNat 0) (Int.negSucc 58) (Int.ofNat 59) (@Eq.refl ℤ (Int.ofNat 59))
                                                          have q2373 := Oom.fuse_neg _ _ _ _ _ _ q2372 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1187
                                                          have q2374 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 60)
                                                          have q2375 := Oom.fuse_cancel _ _ _ _ _ _ q2374 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q2376 := Oom.fuse_both _ _ _ _ _ _ q2375 Oom.dotU (Int.negSucc 0) (Int.negSucc 58) (Int.negSucc 0) rfl
                                                          have q2377 := Oom.fuse_pos _ _ _ _ _ _ q2376 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q1186
                                                          let q2378 := Oom.dot (Int.negSucc 58) Oom.dotU (Oom.dot (Int.ofNat 1) q2361 q2367)
                                                          have q2379 := Oom.FM.Forward.constImp (Oom.Miss false q2378) _ q2377
                                                          have q2380 := Oom.fuse_cancel _ _ _ _ _ _ q2374 q1055 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q2381 := Oom.fuse_both _ _ _ _ _ _ q2380 Oom.dotU (Int.negSucc 0) (Int.negSucc 58) (Int.negSucc 0) rfl
                                                          have q2382 := Oom.fuse_pos _ _ _ _ _ _ q2381 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q1189
                                                          have q2383 := Oom.FM.Forward.constImp (Oom.Miss false q2378) _ q2382
                                                          have q2384 := Oom.FM.Forward.lift3 _ _ _ _ q2369 q2373 q2379 q2383
                                                          have q2385 := Oom.fuse_cancel _ _ _ _ _ _ q69 q1055 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q2386 := Oom.fuse_cancel _ _ _ _ _ _ q2385 q2361 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q2387 := Oom.fuse_both _ _ _ _ _ _ q2386 Oom.dotU (Int.ofNat 59) (Int.negSucc 58) (Int.ofNat 0) rfl
                                                          have q2388 := Oom.fuse_pos _ _ _ _ _ _ q2387 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2384)
                                                          have q2389 := Oom.fuse_left _ _ _ _ _ _ q2343 q2361 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q2390 := Oom.fuse_cancel _ _ _ _ _ _ q2389 (Oom.L c.R0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q2391 := Oom.fuse_both _ _ _ _ _ _ q2390 Oom.dotU (Int.ofNat 0) (Int.negSucc 58) (Int.ofNat 59) (@Eq.refl ℤ (Int.ofNat 59))
                                                          have q2392 := Oom.fuse_neg _ _ _ _ _ _ q2391 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2388
                                                          have q2393 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q2363 q2392)
                                                          have q2394 := Oom.fuse_pos _ _ _ _ _ _ q2359 rfl rfl rfl true _ q1187 q2393
                                                          have q2395 := Oom.fuse_neg _ _ _ _ _ _ q2355 rfl rfl rfl false false q2394
                                                          have q2396 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 119)
                                                          have q2397 := Oom.fuse_cancel _ _ _ _ _ _ q2396 q1055 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q2398 := Oom.fuse_both _ _ _ _ _ _ q2397 Oom.dotU (Int.negSucc 59) (Int.negSucc 58) (Int.negSucc 0) rfl
                                                          have q2399 := Oom.fuse_pos _ _ _ _ _ _ q2398 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q1189
                                                          have q2400 := Oom.fuse_right _ _ _ _ _ _ q69 q1055 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q2401 := Oom.fuse_cancel _ _ _ _ _ _ q2400 (Oom.L c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q2402 := Oom.fuse_both _ _ _ _ _ _ q2401 Oom.dotU (Int.negSucc 0) (Int.negSucc 58) (Int.negSucc 59) rfl
                                                          have q2403 := Oom.fuse_pos _ _ _ _ _ _ q2402 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2399 q2393
                                                          have q2404 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 117) Oom.dotU (Oom.dot (Int.ofNat 1) q2340 q2367))) _ q2403
                                                          have q2405 := Oom.FM.Forward.lift3 _ _ _ _ q2351 q2395 (@Oom.FM.Forward.constImp _ _ q2377) q2404
                                                          have q2406 := Oom.fuse_cancel _ _ _ _ _ _ q2385 q2340 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q2407 := Oom.fuse_both _ _ _ _ _ _ q2406 Oom.dotU (Int.ofNat 118) (Int.negSucc 117) (Int.ofNat 0) rfl
                                                          have q2408 := Oom.fuse_pos _ _ _ _ _ _ q2407 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2405)
                                                          have q2409 := Oom.fuse_neg _ _ _ _ _ _ q2346 rfl rfl rfl false false q2408
                                                          have q2410 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q2342 q2409)
                                                          have q2411 := Oom.fuse_cancel _ _ _ _ _ _ q2400 (Oom.L c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q2412 := Oom.fuse_both _ _ _ _ _ _ q2411 Oom.dotU (Int.negSucc 2) (Int.negSucc 117) (Int.negSucc 120) rfl
                                                          have q2413 := Oom.fuse_pos _ _ _ _ _ _ q2412 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2338 q2410
                                                          have q2414 := Oom.fuse_cancel _ _ _ _ _ _ q2300 q2301 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q2415 := Oom.fuse_both _ _ _ _ _ _ q2414 Oom.dotU (Int.negSucc 0) (Int.ofNat 2) (Int.negSucc 2) rfl
                                                          have q2416 := Oom.fuse_neg _ _ _ _ _ _ q2415 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2413
                                                          have q2417 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q2309 q2334 q2416)
                                                          have q2418 := Oom.fuse_cancel _ _ _ _ _ _ q2321 q2301 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q2419 := Oom.fuse_both _ _ _ _ _ _ q2418 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                                                          have q2420 := Oom.fuse_pos _ _ _ _ _ _ q2419 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2417
                                                          have q2421 := Oom.fuse_neg _ _ _ _ _ _ q2304 rfl rfl rfl false false q2420
                                                          have q2422 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q2265) (Oom.dot (Int.ofNat 1) q2301 Oom.dotZ)))) _
                                                            (Oom.Laws.L_leRow _ _ (Oom.C.pow c.r 3)) q2421
                                                          have q2423 := Oom.fuse_right _ _ _ _ _ _ q503 (Oom.L c.R) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q2424 := Oom.fuse_cancel _ _ _ _ _ _ q2423 (Oom.L q2265) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q2425 := Oom.fuse_both _ _ _ _ _ _ q2424 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2426 := Oom.fuse_pos _ _ _ _ _ _ q2425 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2299 (Oom.FM.Forward.toHolds _ _ q2422)
                                                          let q2427 := Oom.L (q2265 + Nat.clog 2 c.E)
                                                          have q2428 := Oom.fuse_left _ _ _ _ _ _ q421 (Oom.L q2265) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q2429 := Oom.fuse_cancel _ _ _ _ _ _ q2428 q2427 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2430 := Oom.fuse_both _ _ _ _ _ _ q2429 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                          have q2431 := Oom.fuse_neg _ _ _ _ _ _ q2430 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2426
                                                          have q2432 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (Oom.eq_le _ _ (Scale.E_eq c)))
                                                          have q2433 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (Nat.clog 2 c.T + Nat.clog 2 c.P))
                                                          have q2434 := Oom.fuse_right _ _ _ _ _ _ q69 q50 (Int.ofNat 4) (Int.ofNat 4) rfl
                                                          have q2435 := Oom.fuse_left _ _ _ _ _ _ q2434 q24 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                                          have q2436 := Oom.fuse_cancel _ _ _ _ _ _ q2435 q1823 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q2437 := Oom.fuse_both _ _ _ _ _ _ q2436 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q2438 := Oom.fuse_left _ _ _ _ _ _ q462 q50 (Int.ofNat 4) (Int.ofNat 4) rfl
                                                          have q2439 := Oom.fuse_right _ _ _ _ _ _ q2438 q22 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999) rfl
                                                          have q2440 := Oom.fuse_cancel _ _ _ _ _ _ q2439 q24 (Int.negSucc 9999) (Int.ofNat 1) rfl
                                                          have q2441 := Oom.fuse_both _ _ _ _ _ _ q2440 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q2442 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9999999999999999999999999999999999999996) (Int.ofNat 1)
                                                          have q2443 := Oom.fuse_right _ _ _ _ _ _ q2442 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999999999999999999995999999999999999999) rfl
                                                          have q2444 := Oom.fuse_cancel _ _ _ _ _ _ q2443 q50 (Int.negSucc 9999999999999999999999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2445 := Oom.fuse_both _ _ _ _ _ _ q2444 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q2446 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9999999999999999999999999999999999999996000000000000000000) (Int.ofNat 1)
                                                          have q2447 := @Eq.refl ℤ (Int.negSucc 9999999999999999999999999999999999999995999999999999999999999999999999999999999999999999999999)
                                                          have q2448 := Oom.fuse_right _ _ _ _ _ _ q2446 q58 (Int.negSucc 999999999999999999999999999999999999)
                                                            (Int.negSucc 9999999999999999999999999999999999999995999999999999999999999999999999999999999999999999999999) q2447
                                                          have q2449 := Oom.fuse_cancel _ _ _ _ _ _ q2448 (Oom.V c.R) (Int.negSucc 9999999999999999999999999999999999999995999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2450 := Oom.fuse_both _ _ _ _ _ _ q2449 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q2451 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9999999999999999999999999999999999999996000000000000000000000000000000000000000000000000000000)
                                                            (Int.ofNat 9999999999999999999999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000001)
                                                          have q2452 := Oom.fuse_cancel _ _ _ _ _ _ q2451 q58 (Int.negSucc 9999999999999999999999999999999999999995999999999999999999999999999999999999999999999999999999) (Int.ofNat 1)
                                                            (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2453 := @Eq.refl ℤ (Int.negSucc 9999999999999999999999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000)
                                                          have q2454 := Oom.fuse_both _ _ _ _ _ _ q2452 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q2453
                                                          have q2455 := Oom.fuse_pos _ _ _ _ _ _ q2454 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q77
                                                          have q2456 := Oom.fuse_pos _ _ _ _ _ _ q2450 rfl rfl rfl true _ q2455 q120
                                                          have q2457 := Oom.fuse_pos _ _ _ _ _ _ q2445 rfl rfl rfl true _ q2456 q135
                                                          have q2458 := Oom.fuse_both _ _ _ _ _ _ q466 q50 (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999999999999999999995) rfl
                                                          have q2459 := Oom.fuse_cancel _ _ _ _ _ _ q2458 q22 (Int.negSucc 9999999999999999999999) (Int.ofNat 1) rfl
                                                          have q2460 := Oom.fuse_both _ _ _ _ _ _ q2459 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q2461 := Oom.fuse_pos _ _ _ _ _ _ q2460 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2457 q150
                                                          have q2462 := Oom.fuse_pos _ _ _ _ _ _ q2441 rfl rfl rfl true _ q2461 q165
                                                          have q2463 := Oom.fuse_pos _ _ _ _ _ _ q2437 rfl rfl rfl true _ q2462 (Oom.FM.Forward.toHolds _ _ q1883)
                                                          have q2464 := Oom.fuse_left _ _ _ _ _ _ q421 q1823 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          let q2465 := Oom.L (Nat.clog 2 c.T + Nat.clog 2 c.P)
                                                          have q2466 := Oom.fuse_cancel _ _ _ _ _ _ q2464 q2465 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q2467 := Oom.fuse_both _ _ _ _ _ _ q2466 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q2468 := Oom.fuse_neg _ _ _ _ _ _ q2467 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2463
                                                          have q2469 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2465 (Oom.dot (Int.ofNat 1) q1823 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                            (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2465 q1742))) _ (And.left q2433) q2468 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _
                                                            (@Oom.fuse_cancel _ _ _ q1742 _ _ q1738 q2465 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0))) (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                            (@Eq.refl Bool true) _ _ q1737)
                                                          have q2470 := Oom.fuse_cancel _ _ _ _ _ _ q411 q2465 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q2471 := Oom.fuse_both _ _ _ _ _ _ q2470 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                                                          have q2472 := Oom.fuse_pos _ _ _ _ _ _ q2471 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2469)
                                                          have q2473 := Oom.fuse_left _ _ _ _ _ _ q421 q2465 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q2474 := Oom.fuse_cancel _ _ _ _ _ _ q2473 (Oom.L (Nat.clog 2 (c.T * c.P))) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q2475 := Oom.fuse_both _ _ _ _ _ _ q2474 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                          have q2476 := Oom.fuse_neg _ _ _ _ _ _ q2475 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2472
                                                          have q2477 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 (c.T * c.P))) (Oom.dot
                                                            (Int.ofNat 1) q2465 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.C.mul _ _)) q2476
                                                          have q2478 := Oom.fuse_cancel _ _ _ _ _ _ q411 (Oom.L (Nat.clog 2 (c.T * c.P))) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q2479 := Oom.fuse_both _ _ _ _ _ _ q2478 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2480 := Oom.fuse_pos _ _ _ _ _ _ q2479 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2477)
                                                          have q2481 := Oom.fuse_left _ _ _ _ _ _ q421 (Oom.L (Nat.clog 2 (c.T * c.P))) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q2482 := Oom.fuse_cancel _ _ _ _ _ _ q2481 (Oom.L (Nat.clog 2 c.E)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2483 := Oom.fuse_both _ _ _ _ _ _ q2482 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                          have q2484 := Oom.fuse_neg _ _ _ _ _ _ q2483 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2480
                                                          have q2485 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 c.E)) (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2
                                                            (c.T * c.P))) Oom.dotZ)))) _ q2432 q2484
                                                          have q2486 := Oom.fuse_cancel _ _ _ _ _ _ q411 (Oom.L (Nat.clog 2 c.E)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q2487 := Oom.fuse_both _ _ _ _ _ _ q2486 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                                                          have q2488 := Oom.fuse_pos _ _ _ _ _ _ q2487 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2485)
                                                          have q2489 := Oom.fuse_left _ _ _ _ _ _ q421 (Oom.L (Nat.clog 2 c.E)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q2490 := Oom.fuse_cancel _ _ _ _ _ _ q2489 q2427 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q2491 := Oom.fuse_both _ _ _ _ _ _ q2490 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                          have q2492 := Oom.fuse_neg _ _ _ _ _ _ q2491 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2488
                                                          have q2493 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2427 (Oom.dot (Int.ofNat 1) (Oom.L q2265) Oom.dotZ)))) (Oom.Miss false
                                                            (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2427 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 c.E)) Oom.dotZ)))) _ (And.left q2266) q2431 q2492
                                                          have q2494 := Oom.fuse_cancel _ _ _ _ _ _ q411 q2427 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q2495 := Oom.fuse_both _ _ _ _ _ _ q2494 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
                                                          have q2496 := Oom.fuse_pos _ _ _ _ _ _ q2495 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2493)
                                                          have q2497 := Oom.fuse_left _ _ _ _ _ _ q421 q2427 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          let q2498 := Oom.L (Nat.clog 2 (c.r ^ 3 * c.E))
                                                          have q2499 := Oom.fuse_cancel _ _ _ _ _ _ q2497 q2498 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q2500 := Oom.fuse_both _ _ _ _ _ _ q2499 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                                          have q2501 := Oom.fuse_neg _ _ _ _ _ _ q2500 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2496
                                                          have q2502 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2498 (Oom.dot (Int.ofNat 1) q2427 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _
                                                            (@Oom.C.mul _ _)) q2501
                                                          have q2503 := Oom.fuse_cancel _ _ _ _ _ _ q411 q2498 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q2504 := Oom.fuse_both _ _ _ _ _ _ q2503 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
                                                          have q2505 := Oom.fuse_pos _ _ _ _ _ _ q2504 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2502)
                                                          have q2506 := Oom.fuse_left _ _ _ _ _ _ q421 q2498 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q2507 := Oom.fuse_cancel _ _ _ _ _ _ q2506 (Oom.L q2242) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q2508 := Oom.fuse_both _ _ _ _ _ _ q2507 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                                          have q2509 := Oom.fuse_neg _ _ _ _ _ _ q2508 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2505
                                                          have q2510 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q2242) (Oom.dot (Int.ofNat 1) q2498 Oom.dotZ)))) _
                                                            (@Oom.Laws.L_leRow q2242 _ (@Oom.Push.cLog q991 _ (@Oom.eq_le q991 _ rfl))) q2509
                                                          have q2511 := Oom.fuse_cancel _ _ _ _ _ _ q411 (Oom.L q2242) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q2512 := Oom.fuse_both _ _ _ _ _ _ q2511 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
                                                          have q2513 := Oom.fuse_pos _ _ _ _ _ _ q2512 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2510)
                                                          have q2514 := Oom.fuse_left _ _ _ _ _ _ q421 (Oom.L q2242) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q2515 := Oom.fuse_cancel _ _ _ _ _ _ q2514 q2261 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q2516 := Oom.fuse_both _ _ _ _ _ _ q2515 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                                          have q2517 := Oom.fuse_neg _ _ _ _ _ _ q2516 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2513
                                                          have q2518 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2261 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 2)) Oom.dotZ))))
                                                            (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2261 (Oom.dot (Int.ofNat 1) (Oom.L q2242) Oom.dotZ)))) _ (And.left q2243) q2264 q2517
                                                          have q2519 := Oom.fuse_cancel _ _ _ _ _ _ q411 q2261 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q2520 := Oom.fuse_both _ _ _ _ _ _ q2519 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
                                                          have q2521 := Oom.fuse_pos _ _ _ _ _ _ q2520 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2518)
                                                          have q2522 := Oom.fuse_left _ _ _ _ _ _ q421 q2261 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          let q2523 := Oom.L (Nat.clog 2 q2239)
                                                          have q2524 := Oom.fuse_cancel _ _ _ _ _ _ q2522 q2523 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q2525 := Oom.fuse_both _ _ _ _ _ _ q2524 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                                                          have q2526 := Oom.fuse_neg _ _ _ _ _ _ q2525 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2521
                                                          have q2527 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2523 (Oom.dot (Int.ofNat 1) q2261 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _
                                                            (@Oom.C.mul _ q991)) q2526
                                                          have q2528 := Oom.fuse_cancel _ _ _ _ _ _ q411 q2523 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q2529 := Oom.fuse_both _ _ _ _ _ _ q2528 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
                                                          have q2530 := Oom.fuse_pos _ _ _ _ _ _ q2529 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2527)
                                                          have q2531 := Oom.fuse_left _ _ _ _ _ _ q421 q2523 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          let q2532 := Oom.L q2240
                                                          have q2533 := Oom.fuse_cancel _ _ _ _ _ _ q2531 q2532 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q2534 := Oom.fuse_both _ _ _ _ _ _ q2533 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                                                          have q2535 := Oom.fuse_neg _ _ _ _ _ _ q2534 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2530
                                                          have q2536 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 5)
                                                          have q2537 := Oom.fuse_left _ _ _ _ _ _ q2536 q24 (Int.negSucc 9999) (Int.negSucc 1999) rfl
                                                          have q2538 := Oom.fuse_cancel _ _ _ _ _ _ q2537 (Oom.L (Nat.clog 2 1)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q2539 := Oom.fuse_both _ _ _ _ _ _ q2538 Oom.dotU (Int.negSucc 3) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q2540 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2000) (Int.ofNat 1)
                                                          have q2541 := Oom.fuse_right _ _ _ _ _ _ q2540 q22 (Int.negSucc 999999999999999999) (Int.negSucc 1999999999999999999999) rfl
                                                          have q2542 := Oom.fuse_cancel _ _ _ _ _ _ q2541 q24 (Int.negSucc 1999) (Int.ofNat 1) rfl
                                                          have q2543 := Oom.fuse_both _ _ _ _ _ _ q2542 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q2544 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2000000000000000000000) (Int.ofNat 1)
                                                          have q2545 := Oom.fuse_right _ _ _ _ _ _ q2544 q50 (Int.negSucc 999999999999999999) (Int.negSucc 1999999999999999999999999999999999999999) rfl
                                                          have q2546 := Oom.fuse_cancel _ _ _ _ _ _ q2545 q22 (Int.negSucc 1999999999999999999999) (Int.ofNat 1) rfl
                                                          have q2547 := Oom.fuse_both _ _ _ _ _ _ q2546 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q2548 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2000000000000000000000000000000000000000) (Int.ofNat 1)
                                                          have q2549 := Oom.fuse_right _ _ _ _ _ _ q2548 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 1999999999999999999999999999999999999999999999999999999999) rfl
                                                          have q2550 := Oom.fuse_cancel _ _ _ _ _ _ q2549 q50 (Int.negSucc 1999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2551 := Oom.fuse_both _ _ _ _ _ _ q2550 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q2552 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                                                          have q2553 := @Eq.refl ℤ (Int.negSucc 1999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                          have q2554 := Oom.fuse_right _ _ _ _ _ _ q2552 q58 (Int.negSucc 999999999999999999999999999999999999)
                                                            (Int.negSucc 1999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q2553
                                                          have q2555 := Oom.fuse_cancel _ _ _ _ _ _ q2554 (Oom.V c.R) (Int.negSucc 1999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2556 := Oom.fuse_both _ _ _ _ _ _ q2555 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q2557 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                            (Int.ofNat 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                          have q2558 := Oom.fuse_cancel _ _ _ _ _ _ q2557 q58 (Int.negSucc 1999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1)
                                                            (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2559 := @Eq.refl ℤ (Int.negSucc 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                          have q2560 := Oom.fuse_both _ _ _ _ _ _ q2558 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q2559
                                                          have q2561 := Oom.fuse_pos _ _ _ _ _ _ q2560 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q77
                                                          have q2562 := Oom.fuse_pos _ _ _ _ _ _ q2556 rfl rfl rfl true _ q2561 q120
                                                          have q2563 := Oom.fuse_pos _ _ _ _ _ _ q2551 rfl rfl rfl true _ q2562 q135
                                                          have q2564 := Oom.fuse_pos _ _ _ _ _ _ q2547 rfl rfl rfl true _ q2563 q150
                                                          have q2565 := Oom.fuse_pos _ _ _ _ _ _ q2543 rfl rfl rfl true _ q2564 q165
                                                          have q2566 := Oom.C.num _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                          have q2567 := Oom.fuse_left _ _ _ _ _ _ q21 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q2568 := Oom.fuse_cancel _ _ _ _ _ _ q2567 (Oom.L (Nat.clog 2 1)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q2569 := Oom.fuse_both _ _ _ _ _ _ q2568 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q2570 := Oom.fuse_both _ _ _ _ _ _ q911 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                                          have q2571 := Oom.fuse_pos _ _ _ _ _ _ q2570 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                                                          have q2572 := Oom.fuse_neg _ _ _ _ _ _ q2569 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2571
                                                          have q2573 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 1)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _
                                                            (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q2566)) q2572
                                                          have q2574 := Oom.fuse_pos _ _ _ _ _ _ q2539 rfl rfl rfl true _ q2565 (Oom.FM.Forward.toHolds _ _ q2573)
                                                          have q2575 := Oom.fuse_left _ _ _ _ _ _ q421 (Oom.L (Nat.clog 2 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q2576 := Oom.fuse_cancel _ _ _ _ _ _ q2575 q2532 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q2577 := Oom.fuse_both _ _ _ _ _ _ q2576 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                                                          have q2578 := Oom.fuse_neg _ _ _ _ _ _ q2577 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2574
                                                          have q2579 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2532 (Oom.dot (Int.ofNat 1) q2523 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                            (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2532 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) Oom.dotZ)))) _ (@Oom.Laws.L_max_up _ _ q2240 rfl) q2535 q2578
                                                          have q2580 := Oom.fuse_cancel _ _ _ _ _ _ q411 q2532 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q2581 := Oom.fuse_both _ _ _ _ _ _ q2580 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
                                                          have q2582 := Oom.fuse_pos _ _ _ _ _ _ q2581 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2579)
                                                          have q2583 := Oom.fuse_left _ _ _ _ _ _ q421 q2532 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          let q2584 := Oom.L (q2240 + 1)
                                                          have q2585 := Oom.fuse_cancel _ _ _ _ _ _ q2583 q2584 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q2586 := Oom.fuse_both _ _ _ _ _ _ q2585 Oom.dotU (Int.ofNat 1) (Int.ofNat 5) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                                                          have q2587 := Oom.fuse_neg _ _ _ _ _ _ q2586 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2582
                                                          have q2588 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2500000000000000000000) (Int.ofNat 1)
                                                          have q2589 := Oom.fuse_right _ _ _ _ _ _ q2588 q50 (Int.negSucc 999999999999999999) (Int.negSucc 2499999999999999999999999999999999999999) rfl
                                                          have q2590 := Oom.fuse_cancel _ _ _ _ _ _ q2589 q22 (Int.negSucc 2499999999999999999999) (Int.ofNat 1) rfl
                                                          have q2591 := Oom.fuse_both _ _ _ _ _ _ q2590 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q2592 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2500000000000000000000000000000000000000) (Int.ofNat 1)
                                                          have q2593 := Oom.fuse_right _ _ _ _ _ _ q2592 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 2499999999999999999999999999999999999999999999999999999999) rfl
                                                          have q2594 := Oom.fuse_cancel _ _ _ _ _ _ q2593 q50 (Int.negSucc 2499999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2595 := Oom.fuse_both _ _ _ _ _ _ q2594 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q2596 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2500000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                                                          have q2597 := @Eq.refl ℤ (Int.negSucc 2499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                          have q2598 := Oom.fuse_right _ _ _ _ _ _ q2596 q58 (Int.negSucc 999999999999999999999999999999999999)
                                                            (Int.negSucc 2499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q2597
                                                          have q2599 := Oom.fuse_cancel _ _ _ _ _ _ q2598 (Oom.V c.R) (Int.negSucc 2499999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2600 := Oom.fuse_both _ _ _ _ _ _ q2599 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q2601 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                            (Int.ofNat 2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                          have q2602 := Oom.fuse_cancel _ _ _ _ _ _ q2601 q58 (Int.negSucc 2499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1)
                                                            (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2603 := @Eq.refl ℤ (Int.negSucc 2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                          have q2604 := Oom.fuse_both _ _ _ _ _ _ q2602 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q2603
                                                          have q2605 := Oom.fuse_pos _ _ _ _ _ _ q2604 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q77
                                                          have q2606 := Oom.fuse_pos _ _ _ _ _ _ q2600 rfl rfl rfl true _ q2605 q120
                                                          have q2607 := Oom.fuse_pos _ _ _ _ _ _ q2595 rfl rfl rfl true _ q2606 q135
                                                          have q2608 := Oom.fuse_pos _ _ _ _ _ _ q2591 rfl rfl rfl true _ q2607 q150
                                                          have q2609 := Oom.fuse_right _ _ _ _ _ _ q1800 q22 (Int.negSucc 999999999999999999) (Int.negSucc 2499999999999999999999) rfl
                                                          have q2610 := Oom.fuse_cancel _ _ _ _ _ _ q2609 q24 (Int.negSucc 2499) (Int.ofNat 1) rfl
                                                          have q2611 := Oom.fuse_both _ _ _ _ _ _ q2610 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q2612 := Oom.fuse_pos _ _ _ _ _ _ q2611 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2608 q165
                                                          have q2613 := Oom.fuse_left _ _ _ _ _ _ q1794 q24 (Int.negSucc 9999) (Int.negSucc 2499) rfl
                                                          have q2614 := Oom.fuse_cancel _ _ _ _ _ _ q2613 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q2615 := Oom.fuse_both _ _ _ _ _ _ q2614 Oom.dotU (Int.negSucc 3) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                          have q2616 := Oom.fuse_pos _ _ _ _ _ _ q2615 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2612 q1976
                                                          have q2617 := Oom.fuse_left _ _ _ _ _ _ q421 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q2618 := Oom.fuse_cancel _ _ _ _ _ _ q2617 q2584 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q2619 := Oom.fuse_both _ _ _ _ _ _ q2618 Oom.dotU (Int.ofNat 1) (Int.ofNat 5) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                                                          have q2620 := Oom.fuse_neg _ _ _ _ _ _ q2619 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2616
                                                          have q2621 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2584 (Oom.dot (Int.ofNat 1) q2532 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                            (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2584 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ q2241 q2587 q2620
                                                          have q2622 := Oom.fuse_cancel _ _ _ _ _ _ q411 q2584 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q2623 := Oom.fuse_both _ _ _ _ _ _ q2622 Oom.dotU (Int.negSucc 4) (Int.ofNat 5) (Int.ofNat 0) rfl
                                                          have q2624 := Oom.fuse_pos _ _ _ _ _ _ q2623 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2621)
                                                          have q2625 := Oom.fuse_left _ _ _ _ _ _ q421 q2584 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          let q2626 := Oom.L (Nat.clog 2 (q2239 + 1))
                                                          have q2627 := Oom.fuse_cancel _ _ _ _ _ _ q2625 q2626 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q2628 := Oom.fuse_both _ _ _ _ _ _ q2627 Oom.dotU (Int.ofNat 0) (Int.ofNat 5) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
                                                          have q2629 := Oom.fuse_neg _ _ _ _ _ _ q2628 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2624
                                                          have q2630 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2626 (Oom.dot (Int.ofNat 1) q2584 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _
                                                            (@Oom.C.add _ _)) q2629
                                                          have q2631 := Oom.fuse_cancel _ _ _ _ _ _ q411 q2626 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q2632 := Oom.fuse_both _ _ _ _ _ _ q2631 Oom.dotU (Int.negSucc 4) (Int.ofNat 5) (Int.ofNat 0) rfl
                                                          have q2633 := Oom.fuse_pos _ _ _ _ _ _ q2632 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2630)
                                                          have q2634 := Oom.fuse_left _ _ _ _ _ _ q421 q2626 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q2635 := Oom.fuse_cancel _ _ _ _ _ _ q2634 q2215 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q2636 := Oom.fuse_both _ _ _ _ _ _ q2635 Oom.dotU (Int.ofNat 0) (Int.ofNat 5) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
                                                          have q2637 := Oom.fuse_neg _ _ _ _ _ _ q2636 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2633
                                                          have q2638 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2215 (Oom.dot (Int.ofNat 1) q2626 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _
                                                            (@Oom.eq_le _ _ (@Signed.width_eq q991))) q2637
                                                          have q2639 := Oom.fuse_pos _ _ _ _ _ _ q2217 rfl rfl rfl true _ q2238 (Oom.FM.Forward.toHolds _ _ q2638)
                                                          have q2640 := Oom.fuse_left _ _ _ _ _ _ q31 q2215 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q2641 := Oom.fuse_cancel _ _ _ _ _ _ q2640 q2206 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2642 := Oom.fuse_both _ _ _ _ _ _ q2641 Oom.dotU (Int.ofNat 1) (Int.ofNat 6) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
                                                          have q2643 := Oom.fuse_neg _ _ _ _ _ _ q2642 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2639
                                                          have q2644 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2206 (Oom.dot (Int.ofNat 1) (Oom.L q993) Oom.dotZ)))) (Oom.Miss false
                                                            (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2206 (Oom.dot (Int.ofNat 1) q2215 Oom.dotZ)))) _ (And.left q994) q2210 q2643
                                                          have q2645 := Oom.fuse_cancel _ _ _ _ _ _ q921 q2206 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q2646 := Oom.fuse_both _ _ _ _ _ _ q2645 Oom.dotU (Int.negSucc 5) (Int.ofNat 6) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2647 := Oom.fuse_pos _ _ _ _ _ _ q2646 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2644)
                                                          let q2648 := Oom.L (width ((Fin (Nat.card I) → Scale.Job c) × Signed q991))
                                                          have q2649 := Oom.fuse_left _ _ _ _ _ _ q31 q2206 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q2650 := Oom.fuse_cancel _ _ _ _ _ _ q2649 q2648 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2651 := Oom.fuse_both _ _ _ _ _ _ q2650 Oom.dotU (Int.ofNat 0) (Int.ofNat 6) (Int.negSucc 5) (@Eq.refl ℤ (Int.negSucc 5))
                                                          have q2652 := Oom.fuse_neg _ _ _ _ _ _ q2651 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2647
                                                          have q2653 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2648 (Oom.dot (Int.ofNat 1) q2206 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
                                                            (Oom.eq_le _ _ q992)) q2652
                                                          have q2654 := Oom.fuse_cancel _ _ _ _ _ _ q921 q2648 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q2655 := Oom.fuse_both _ _ _ _ _ _ q2654 Oom.dotU (Int.negSucc 5) (Int.ofNat 6) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2656 := Oom.fuse_pos _ _ _ _ _ _ q2655 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2653)
                                                          have q2657 := Oom.fuse_left _ _ _ _ _ _ q31 q2648 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q2658 := Oom.fuse_cancel _ _ _ _ _ _ q2657 (Oom.L q987) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2659 := Oom.fuse_both _ _ _ _ _ _ q2658 Oom.dotU (Int.ofNat 0) (Int.ofNat 6) (Int.negSucc 5) (@Eq.refl ℤ (Int.negSucc 5))
                                                          have q2660 := Oom.fuse_neg _ _ _ _ _ _ q2659 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2656
                                                          have q2661 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q987) (Oom.dot (Int.ofNat 1) q2648 Oom.dotZ)))) _
                                                            (@Oom.Laws.L_leRow q987 _ (@Oom.eq_le q987 _ (@Scale.Roster.bus_width c _))) q2660
                                                          have q2662 := Oom.fuse_cancel _ _ _ _ _ _ q921 (Oom.L q987) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q2663 := Oom.fuse_both _ _ _ _ _ _ q2662 Oom.dotU (Int.negSucc 5) (Int.ofNat 6) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2664 := Oom.fuse_pos _ _ _ _ _ _ q2663 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2661)
                                                          let q2665 := Oom.L (q987 + 1)
                                                          have q2666 := Oom.fuse_left _ _ _ _ _ _ q31 (Oom.L q987) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q2667 := Oom.fuse_cancel _ _ _ _ _ _ q2666 q2665 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2668 := Oom.fuse_both _ _ _ _ _ _ q2667 Oom.dotU (Int.ofNat 1) (Int.ofNat 7) (Int.negSucc 5) (@Eq.refl ℤ (Int.negSucc 5))
                                                          have q2669 := Oom.fuse_neg _ _ _ _ _ _ q2668 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2664
                                                          have q2670 := Oom.fuse_left _ _ _ _ _ _ q2131 q28 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q2671 := Oom.fuse_left _ _ _ _ _ _ q2670 q30 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q2672 := Oom.fuse_cancel _ _ _ _ _ _ q2671 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2673 := Oom.fuse_both _ _ _ _ _ _ q2672 Oom.dotU (Int.negSucc 5) (Int.ofNat 0) (Int.negSucc 5) (@Eq.refl ℤ (Int.negSucc 5))
                                                          have q2674 := Oom.fuse_pos _ _ _ _ _ _ q2673 rfl rfl rfl true _ q2173 q1976
                                                          have q2675 := Oom.fuse_left _ _ _ _ _ _ q31 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q2676 := Oom.fuse_cancel _ _ _ _ _ _ q2675 q2665 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2677 := Oom.fuse_both _ _ _ _ _ _ q2676 Oom.dotU (Int.ofNat 1) (Int.ofNat 7) (Int.negSucc 5) (@Eq.refl ℤ (Int.negSucc 5))
                                                          have q2678 := Oom.fuse_neg _ _ _ _ _ _ q2677 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2674
                                                          have q2679 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2665 (Oom.dot (Int.ofNat 1) (Oom.L q987) Oom.dotZ)))) (Oom.Miss false
                                                            (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2665 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ q988 q2669 q2678
                                                          have q2680 := Oom.fuse_cancel _ _ _ _ _ _ q921 q2665 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q2681 := Oom.fuse_both _ _ _ _ _ _ q2680 Oom.dotU (Int.negSucc 6) (Int.ofNat 7) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2682 := Oom.fuse_pos _ _ _ _ _ _ q2681 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2679)
                                                          have q2683 := Oom.fuse_left _ _ _ _ _ _ q31 q2665 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q2684 := Oom.fuse_cancel _ _ _ _ _ _ q2683 (Oom.L q12) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2685 := Oom.fuse_both _ _ _ _ _ _ q2684 Oom.dotU (Int.ofNat 0) (Int.ofNat 7) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
                                                          have q2686 := Oom.fuse_neg _ _ _ _ _ _ q2685 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2682
                                                          have q2687 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q12) (Oom.dot (Int.ofNat 1) q2665 Oom.dotZ)))) _ q986 q2686
                                                          have q2688 := Oom.fuse_left _ _ _ _ _ _ q921 (Oom.L 4) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q2689 := Oom.fuse_cancel _ _ _ _ _ _ q2688 (Oom.L q12) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2690 := Oom.fuse_both _ _ _ _ _ _ q2689 Oom.dotU (Int.negSucc 8) (Int.ofNat 7) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                          have q2691 := Oom.fuse_cancel _ _ _ _ _ _ q69 (Oom.L 4) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q2692 := Oom.fuse_both _ _ _ _ _ _ q2691 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                                                          have q2693 := Oom.fuse_pos _ _ _ _ _ _ q2692 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 4 (@Eq.refl ℕ 4) 2 (@Eq.refl Bool true)))
                                                          have q2694 := Oom.fuse_pos _ _ _ _ _ _ q2690 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2693 (Oom.FM.Forward.toHolds _ _ q2687)
                                                          have q2695 := Oom.fuse_neg _ _ _ _ _ _ q985 rfl rfl rfl false false q2694
                                                          have q2696 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 500000000000000000499999999999999995000000001000010064) (Int.ofNat 1)
                                                          have q2697 := Oom.fuse_both _ _ _ _ _ _ q2696 q22 (Int.ofNat 2) (Int.negSucc 999999999999999999)
                                                            (Int.negSucc 500000000000000000499999999999999995000000001000010063999999999999999997) q2140
                                                          have q2698 := Oom.fuse_cancel _ _ _ _ _ _ q2697 q24 (Int.negSucc 500000000000000000499999999999999995000000001000010063) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2699 := Oom.fuse_both _ _ _ _ _ _ q2698 Oom.dotU (Int.negSucc 4) (Int.ofNat 0) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
                                                          have q2700 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 500000000000000000499999999999999995000000001000010063999999999999999998) (Int.ofNat 5)
                                                          have q2701 := @Eq.refl ℤ (Int.negSucc 500000000000000000499999999999999995000000001000010063999999999999999997999999999999999999)
                                                          have q2702 := Oom.fuse_right _ _ _ _ _ _ q2700 q50 (Int.negSucc 999999999999999999)
                                                            (Int.negSucc 100000000000000000099999999999999999000000000200002012799999999999999999599999999999999999) q2701
                                                          have q2703 := Oom.fuse_cancel _ _ _ _ _ _ q2702 q22 (Int.negSucc 500000000000000000499999999999999995000000001000010063999999999999999997) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2704 := Oom.fuse_both _ _ _ _ _ _ q2703 Oom.dotU (Int.negSucc 4) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 4))
                                                          have q2705 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 100000000000000000099999999999999999000000000200002012799999999999999999600000000000000000) (Int.ofNat 1)
                                                          have q2706 := @Eq.refl ℤ (Int.negSucc 100000000000000000099999999999999999000000000200002012799999999999999999599999999999999999999999999999999999)
                                                          have q2707 := Oom.fuse_right _ _ _ _ _ _ q2705 (Oom.V c.R) (Int.negSucc 999999999999999999)
                                                            (Int.negSucc 100000000000000000099999999999999999000000000200002012799999999999999999599999999999999999999999999999999999) q2706
                                                          have q2708 := Oom.fuse_cancel _ _ _ _ _ _ q2707 q50 (Int.negSucc 100000000000000000099999999999999999000000000200002012799999999999999999599999999999999999) (Int.ofNat 1) (@Eq.refl ℤ
                                                            (Int.ofNat 0))
                                                          have q2709 := Oom.fuse_both _ _ _ _ _ _ q2708 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q2710 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 100000000000000000099999999999999999000000000200002012799999999999999999600000000000000000000000000000000000) (Int.ofNat 1)
                                                          have q2711 := @Eq.refl ℤ (Int.negSucc 100000000000000000099999999999999999000000000200002012799999999999999999599999999999999999999999999999999999999999999999999999999999999999999999)
                                                          have q2712 := Oom.fuse_right _ _ _ _ _ _ q2710 q58 (Int.negSucc 999999999999999999999999999999999999)
                                                            (Int.negSucc 100000000000000000099999999999999999000000000200002012799999999999999999599999999999999999999999999999999999999999999999999999999999999999999999) q2711
                                                          have q2713 := Oom.fuse_cancel _ _ _ _ _ _ q2712 (Oom.V c.R) (Int.negSucc 100000000000000000099999999999999999000000000200002012799999999999999999599999999999999999999999999999999999)
                                                            (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2714 := Oom.fuse_both _ _ _ _ _ _ q2713 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q2715 := Oom.fuse_nil (Int.ofNat 1)
                                                            (Int.ofNat 100000000000000000099999999999999999000000000200002012799999999999999999600000000000000000000000000000000000000000000000000000000000000000000000)
                                                            (Int.ofNat 100000000000000000099999999999999999000000000200002012799999999999999999600000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                          have q2716 := Oom.fuse_cancel _ _ _ _ _ _ q2715 q58
                                                            (Int.negSucc 100000000000000000099999999999999999000000000200002012799999999999999999599999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1)
                                                            (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2717 := @Eq.refl ℤ (Int.negSucc 100000000000000000099999999999999999000000000200002012799999999999999999600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                          have q2718 := Oom.fuse_both _ _ _ _ _ _ q2716 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q2717
                                                          have q2719 := Oom.fuse_pos _ _ _ _ _ _ q2718 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q77
                                                          have q2720 := Oom.fuse_pos _ _ _ _ _ _ q2714 rfl rfl rfl true _ q2719 q120
                                                          have q2721 := Oom.fuse_pos _ _ _ _ _ _ q2709 rfl rfl rfl true _ q2720 q135
                                                          have q2722 := Oom.fuse_pos _ _ _ _ _ _ q2704 rfl rfl rfl true _ q2721 q150
                                                          have q2723 := Oom.fuse_pos _ _ _ _ _ _ q2699 rfl rfl rfl true _ q2722 q165
                                                          have q2724 := Oom.fuse_both _ _ _ _ _ _ q2169 Oom.dotU (Int.negSucc 4) (Int.ofNat 0) (Int.negSucc 4) rfl
                                                          have q2725 := Oom.fuse_pos _ _ _ _ _ _ q2724 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2723 q256
                                                          have q2726 := Oom.fuse_both _ _ _ _ _ _ q2137 Oom.dotU (Int.negSucc 9) (Int.ofNat 0) (Int.negSucc 4) rfl
                                                          have q2727 := Oom.fuse_pos _ _ _ _ _ _ q2726 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2725 q271
                                                          have q2728 := Oom.fuse_both _ _ _ _ _ _ q2133 Oom.dotU (Int.negSucc 9) (Int.ofNat 0) (Int.negSucc 9) rfl
                                                          have q2729 := Oom.fuse_pos _ _ _ _ _ _ q2728 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2727 q286
                                                          have q2730 := Oom.fuse_cancel _ _ _ _ _ _ q31 q978 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q2731 := Oom.fuse_both _ _ _ _ _ _ q2730 Oom.dotU (Int.negSucc 0) (Int.ofNat 9) (Int.negSucc 9) (@Eq.refl ℤ (Int.negSucc 9))
                                                          have q2732 := Oom.fuse_neg _ _ _ _ _ _ q2731 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2729
                                                          have q2733 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q981 q2695 q2732)
                                                          have q2734 := Oom.fuse_cancel _ _ _ _ _ _ q921 q978 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q2735 := Oom.fuse_both _ _ _ _ _ _ q2734 Oom.dotU (Int.negSucc 8) (Int.ofNat 9) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2736 := Oom.fuse_pos _ _ _ _ _ _ q2735 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2733
                                                          let q2737 := Oom.L q14
                                                          have q2738 := Oom.fuse_left _ _ _ _ _ _ q31 q978 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q2739 := Oom.fuse_cancel _ _ _ _ _ _ q2738 q2737 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2740 := Oom.fuse_both _ _ _ _ _ _ q2739 Oom.dotU (Int.ofNat 0) (Int.ofNat 9) (Int.negSucc 8) (@Eq.refl ℤ (Int.negSucc 8))
                                                          have q2741 := Oom.fuse_neg _ _ _ _ _ _ q2740 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2736
                                                          have q2742 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q11))
                                                          have q2743 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q10))
                                                          have q2744 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q9))
                                                          have q2745 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q8))
                                                          have q2746 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q7))
                                                          have q2747 := @Eq.refl ℕ (@Finset.sum (Fin (Nat.card I)) ℕ _ (@univ (Fin (Nat.card I)) (Fintype.ofFinite (Fin (Nat.card I)))) (fun i => 0))
                                                          have q2748 := Oom.eq_le (tally fun (i : Fin (Nat.card I)) => OfNat.ofNat (nat_lit 0)) _ q2747
                                                          have q2749 := @Eq.refl ℕ (q999 * peak fun (i : Fin (Nat.card I)) => OfNat.ofNat (nat_lit 0))
                                                          have q2750 := And.right (And.right (Oom.Laws.L_mulRow_up _ _ _ q2749))
                                                          have q2752 := peak_le (fun (q2751 : Fin (Nat.card I)) => Nat.le_refl 0)
                                                          have q2753 := Oom.fuse_cancel _ _ _ _ _ _ q2567 (Oom.L (peak fun (i : Fin (Nat.card I)) => OfNat.ofNat (nat_lit 0))) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q2754 := Oom.fuse_both _ _ _ _ _ _ q2753 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q2755 := Oom.fuse_neg _ _ _ _ _ _ q2754 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2571
                                                          have q2756 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) (Oom.L (peak fun (i : Fin (Nat.card I)) => OfNat.ofNat
                                                            (nat_lit 0))) (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L (OfNat.ofNat (nat_lit 0))) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q2752) q2755
                                                          have q2757 := Oom.fuse_cancel _ _ _ _ _ _ q69 (Oom.L (peak fun (i : Fin (Nat.card I)) => OfNat.ofNat (nat_lit 0))) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q2758 := Oom.fuse_both _ _ _ _ _ _ q2757 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q2759 := Oom.fuse_pos _ _ _ _ _ _ q2758 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl)
                                                            (Oom.FM.Forward.toHolds _ _ q2756)
                                                          let q2760 := Oom.L (q999 * peak fun (i : Fin (Nat.card I)) => OfNat.ofNat (nat_lit 0))
                                                          let q2761 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2760 Oom.dotZ)
                                                          have q2762 := Oom.FM.Forward.constImp (Oom.Miss false q2761) _ q2759
                                                          have q2763 := Oom.FM.Forward.lift2 (Oom.Miss false q2761) _ _ q2750 (@Oom.FM.Forward.trivialImp _) q2762
                                                          have q2764 := Oom.fuse_cancel _ _ _ _ _ _ q69 q2760 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q2765 := Oom.fuse_both _ _ _ _ _ _ q2764 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                                          have q2766 := Oom.fuse_pos _ _ _ _ _ _ q2765 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2763)
                                                          have q2767 := Oom.fuse_left _ _ _ _ _ _ q21 q2760 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q2768 := Oom.fuse_cancel _ _ _ _ _ _ q2767 (@Oom.L (@Finset.sum (Fin (Nat.card I)) ℕ _ (@univ (Fin (Nat.card I)) (Fintype.ofFinite (Fin (Nat.card I)))) (fun i => 0)))
                                                            (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q2769 := Oom.fuse_both _ _ _ _ _ _ q2768 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                          have q2770 := Oom.fuse_neg _ _ _ _ _ _ q2769 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2766
                                                          have q2771 := @Oom.sum_bound (Fin (Nat.card I)) (Fintype.ofFinite (Fin (Nat.card I))) (fun i => 0)
                                                          have q2772 := Oom.FM.Forward.lift1 (@Oom.Miss false (@Oom.dot (Int.ofNat 0) Oom.dotU (@Oom.dot (Int.negSucc 0) (@Oom.L (@Finset.sum (Fin (Nat.card I)) ℕ _ (@univ (Fin (Nat.card I))
                                                            (Fintype.ofFinite (Fin (Nat.card I)))) (fun i => 0))) (Oom.dot (Int.ofNat 1) q2760 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q2771) q2770
                                                          have q2773 := Oom.fuse_cancel _ _ _ _ _ _ q69 (@Oom.L (@Finset.sum (Fin (Nat.card I)) ℕ _ (@univ (Fin (Nat.card I)) (Fintype.ofFinite (Fin (Nat.card I)))) (fun i => 0)))
                                                            (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q2774 := Oom.fuse_both _ _ _ _ _ _ q2773 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                                          have q2775 := Oom.fuse_pos _ _ _ _ _ _ q2774 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2772)
                                                          have q2776 := Oom.fuse_left _ _ _ _ _ _ q21 (@Oom.L (@Finset.sum (Fin (Nat.card I)) ℕ _ (@univ (Fin (Nat.card I)) (Fintype.ofFinite (Fin (Nat.card I)))) (fun i => 0))) (Int.ofNat 1)
                                                            (Int.ofNat 1) rfl
                                                          have q2777 := Oom.fuse_cancel _ _ _ _ _ _ q2776 (Oom.L (tally fun (i : Fin (Nat.card I)) => OfNat.ofNat (nat_lit 0))) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q2778 := Oom.fuse_both _ _ _ _ _ _ q2777 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                          have q2779 := Oom.fuse_neg _ _ _ _ _ _ q2778 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2775
                                                          have q2780 := Oom.FM.Forward.lift1 (@Oom.Miss false (@Oom.dot (Int.ofNat 0) Oom.dotU (@Oom.dot (Int.negSucc 0) (Oom.L (tally fun (i : Fin (Nat.card I)) => OfNat.ofNat (nat_lit 0)))
                                                            (@Oom.dot (Int.ofNat 1) (@Oom.L (@Finset.sum (Fin (Nat.card I)) ℕ _ (@univ (Fin (Nat.card I)) (Fintype.ofFinite (Fin (Nat.card I)))) (fun i => 0))) Oom.dotZ)))) _
                                                            (Oom.Laws.L_leRow _ _ q2748) q2779
                                                          have q2781 := Oom.fuse_cancel _ _ _ _ _ _ q69 (Oom.L (tally fun (i : Fin (Nat.card I)) => OfNat.ofNat (nat_lit 0))) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q2782 := Oom.fuse_both _ _ _ _ _ _ q2781 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q2783 := Oom.fuse_pos _ _ _ _ _ _ q2782 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl)
                                                            (Oom.FM.Forward.toHolds _ _ q2780)
                                                          have q2784 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q7) Oom.dotZ))) _ q2783
                                                          have q2785 := Oom.fuse_cancel _ _ _ _ _ _ q2567 (Oom.L q7) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q2786 := Oom.fuse_both _ _ _ _ _ _ q2785 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                          have q2787 := Oom.fuse_neg _ _ _ _ _ _ q2786 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2571
                                                          have q2788 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q7) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _
                                                            (And.right q2746) q2787 q2784
                                                          have q2789 := Oom.fuse_cancel _ _ _ _ _ _ q69 (Oom.L q7) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q2790 := Oom.fuse_both _ _ _ _ _ _ q2789 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q2791 := Oom.fuse_pos _ _ _ _ _ _ q2790 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl)
                                                            (Oom.FM.Forward.toHolds _ _ q2788)
                                                          let q2792 := Oom.L q8
                                                          have q2793 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2792 Oom.dotZ))) _ q2791
                                                          have q2794 := Oom.fuse_cancel _ _ _ _ _ _ q2567 q2792 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q2795 := Oom.fuse_both _ _ _ _ _ _ q2794 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q2796 := Oom.fuse_neg _ _ _ _ _ _ q2795 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2571
                                                          have q2797 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2792 (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _
                                                            (And.right q2745) q2796 q2793
                                                          have q2798 := Oom.fuse_cancel _ _ _ _ _ _ q69 q2792 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q2799 := Oom.fuse_both _ _ _ _ _ _ q2798 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q2800 := Oom.fuse_pos _ _ _ _ _ _ q2799 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl)
                                                            (Oom.FM.Forward.toHolds _ _ q2797)
                                                          let q2801 := Oom.L q9
                                                          have q2802 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2801 Oom.dotZ))) _ q2800
                                                          have q2803 := Oom.fuse_cancel _ _ _ _ _ _ q2567 q2801 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q2804 := Oom.fuse_both _ _ _ _ _ _ q2803 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q2805 := Oom.fuse_neg _ _ _ _ _ _ q2804 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2571
                                                          have q2806 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2801 (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _
                                                            (And.right q2744) q2805 q2802
                                                          have q2807 := Oom.fuse_cancel _ _ _ _ _ _ q69 q2801 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q2808 := Oom.fuse_both _ _ _ _ _ _ q2807 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q2809 := Oom.fuse_pos _ _ _ _ _ _ q2808 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl)
                                                            (Oom.FM.Forward.toHolds _ _ q2806)
                                                          let q2810 := Oom.L q10
                                                          have q2811 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2810 Oom.dotZ))) _ q2809
                                                          have q2812 := Oom.fuse_cancel _ _ _ _ _ _ q2567 q2810 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q2813 := Oom.fuse_both _ _ _ _ _ _ q2812 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q2814 := Oom.fuse_neg _ _ _ _ _ _ q2813 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2571
                                                          have q2815 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2810 (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _
                                                            (And.right q2743) q2814 q2811
                                                          have q2816 := Oom.fuse_cancel _ _ _ _ _ _ q69 q2810 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q2817 := Oom.fuse_both _ _ _ _ _ _ q2816 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                                          have q2818 := Oom.fuse_pos _ _ _ _ _ _ q2817 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2815)
                                                          have q2819 := Oom.fuse_left _ _ _ _ _ _ q21 q2810 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          let q2820 := Oom.L q11
                                                          have q2821 := Oom.fuse_cancel _ _ _ _ _ _ q2819 q2820 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q2822 := Oom.fuse_both _ _ _ _ _ _ q2821 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                          have q2823 := Oom.fuse_neg _ _ _ _ _ _ q2822 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2818
                                                          have q2824 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2820 (Oom.dot (Int.ofNat 1) q2810 Oom.dotZ)))) _ _
                                                            (And.right q2742) q2823 (@Oom.FM.Forward.constImp _ _ q913)
                                                          have q2825 := Oom.fuse_cancel _ _ _ _ _ _ q69 q2820 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q2826 := Oom.fuse_both _ _ _ _ _ _ q2825 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q2827 := Oom.fuse_pos _ _ _ _ _ _ q2826 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl)
                                                            (Oom.FM.Forward.toHolds _ _ q2824)
                                                          let q2828 := Oom.dot (Int.ofNat 1) q30 (Oom.dot (Int.ofNat 1) q28 (Oom.dot (Int.negSucc 9) q26 (Oom.dot (Int.ofNat 2000020128) q24 (Oom.dot (Int.negSucc 3) q22 Oom.dotZ))))
                                                          have q2829 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot (Int.negSucc 0) q2737 q2828))) _ q2827
                                                          let q2830 := Oom.dot (Int.ofNat 1) q978 Oom.dotZ
                                                          have q2831 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2737 q2830))) _ _ (And.right q976) q2741 q2829
                                                          have q2832 := Oom.fuse_cancel _ _ _ _ _ _ q921 q2737 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q2833 := Oom.fuse_both _ _ _ _ _ _ q2832 Oom.dotU (Int.negSucc 8) (Int.ofNat 9) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2834 := Oom.fuse_pos _ _ _ _ _ _ q2833 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2831)
                                                          have q2835 := Oom.fuse_left _ _ _ _ _ _ q31 q2737 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q2836 := Oom.fuse_cancel _ _ _ _ _ _ q2835 q971 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2837 := Oom.fuse_both _ _ _ _ _ _ q2836 Oom.dotU (Int.ofNat 1) (Int.ofNat 10) (Int.negSucc 8) (@Eq.refl ℤ (Int.negSucc 8))
                                                          have q2838 := Oom.fuse_neg _ _ _ _ _ _ q2837 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2834
                                                          have q2839 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q971 (Oom.dot (Int.ofNat 1) q935 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                            (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q971 (Oom.dot (Int.ofNat 1) q2737 Oom.dotZ)))) _ q928 q975 q2838
                                                          have q2840 := Oom.fuse_cancel _ _ _ _ _ _ q921 q971 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q2841 := Oom.fuse_both _ _ _ _ _ _ q2840 Oom.dotU (Int.negSucc 9) (Int.ofNat 10) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2842 := Oom.fuse_pos _ _ _ _ _ _ q2841 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2839)
                                                          let q2843 := Oom.L q16
                                                          have q2844 := Oom.fuse_left _ _ _ _ _ _ q31 q971 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q2845 := Oom.fuse_cancel _ _ _ _ _ _ q2844 q2843 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2846 := Oom.fuse_both _ _ _ _ _ _ q2845 Oom.dotU (Int.ofNat 0) (Int.ofNat 10) (Int.negSucc 9) (@Eq.refl ℤ (Int.negSucc 9))
                                                          have q2847 := Oom.fuse_neg _ _ _ _ _ _ q2846 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2842
                                                          have q2848 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2843 (Oom.dot (Int.ofNat 1) q971 Oom.dotZ)))) _ _ (And.left q927) q2847
                                                            (@Oom.FM.Forward.constImp _ _ q913)
                                                          have q2849 := Oom.fuse_cancel _ _ _ _ _ _ q921 q2843 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q2850 := Oom.fuse_both _ _ _ _ _ _ q2849 Oom.dotU (Int.negSucc 9) (Int.ofNat 10) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2851 := Oom.fuse_pos _ _ _ _ _ _ q2850 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2848)
                                                          let q2852 := Oom.L q17
                                                          have q2853 := Oom.fuse_left _ _ _ _ _ _ q31 q2843 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q2854 := Oom.fuse_cancel _ _ _ _ _ _ q2853 q2852 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2855 := Oom.fuse_both _ _ _ _ _ _ q2854 Oom.dotU (Int.ofNat 0) (Int.ofNat 10) (Int.negSucc 9) (@Eq.refl ℤ (Int.negSucc 9))
                                                          have q2856 := Oom.fuse_neg _ _ _ _ _ _ q2855 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2851
                                                          have q2857 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0 + 0)))
                                                          have q2858 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0)))
                                                          have q2859 := Oom.fuse_cancel _ _ _ _ _ _ q2567 (Oom.L (0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q2860 := Oom.fuse_both _ _ _ _ _ _ q2859 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q2861 := Oom.fuse_neg _ _ _ _ _ _ q2860 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2571
                                                          have q2862 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) Oom.dotZ))) _ q913
                                                          have q2863 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _
                                                            (And.right q2858) q2861 q2862
                                                          have q2864 := Oom.fuse_cancel _ _ _ _ _ _ q69 (Oom.L (0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q2865 := Oom.fuse_both _ _ _ _ _ _ q2864 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q2866 := Oom.fuse_pos _ _ _ _ _ _ q2865 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl)
                                                            (Oom.FM.Forward.toHolds _ _ q2863)
                                                          have q2867 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + 0)) Oom.dotZ))) _ q2866
                                                          have q2868 := Oom.fuse_cancel _ _ _ _ _ _ q2567 (Oom.L (0 + 0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q2869 := Oom.fuse_both _ _ _ _ _ _ q2868 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                          have q2870 := Oom.fuse_neg _ _ _ _ _ _ q2869 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2571
                                                          have q2871 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _
                                                            (And.right q2857) q2870 q2867
                                                          have q2872 := Oom.fuse_cancel _ _ _ _ _ _ q69 (Oom.L (0 + 0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q2873 := Oom.fuse_both _ _ _ _ _ _ q2872 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q2874 := Oom.fuse_pos _ _ _ _ _ _ q2873 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl)
                                                            (Oom.FM.Forward.toHolds _ _ q2871)
                                                          have q2875 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 10) Oom.dotU (Oom.dot (Int.negSucc 0) q2852 q2828))) _ q2874
                                                          have q2876 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2852 (Oom.dot (Int.ofNat 1) q2843 Oom.dotZ)))) _ _ q926 q2856 q2875
                                                          have q2877 := Oom.fuse_cancel _ _ _ _ _ _ q921 q2852 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q2878 := Oom.fuse_both _ _ _ _ _ _ q2877 Oom.dotU (Int.negSucc 9) (Int.ofNat 10) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2879 := Oom.fuse_pos _ _ _ _ _ _ q2878 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2876)
                                                          have q2880 := Oom.fuse_left _ _ _ _ _ _ q31 q2852 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q2881 := Oom.fuse_cancel _ _ _ _ _ _ q2880 q922 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2882 := Oom.fuse_both _ _ _ _ _ _ q2881 Oom.dotU (Int.ofNat 1) (Int.ofNat 11) (Int.negSucc 9) (@Eq.refl ℤ (Int.negSucc 9))
                                                          have q2883 := Oom.fuse_neg _ _ _ _ _ _ q2882 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2879
                                                          have q2884 := Oom.fuse_cancel _ _ _ _ _ _ q2738 q922 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q2885 := Oom.fuse_both _ _ _ _ _ _ q2884 Oom.dotU (Int.ofNat 1) (Int.ofNat 11) (Int.negSucc 9) (@Eq.refl ℤ (Int.negSucc 9))
                                                          have q2886 := Oom.fuse_both _ _ _ _ _ _ q2734 Oom.dotU (Int.negSucc 9) (Int.ofNat 9) (Int.negSucc 0) rfl
                                                          have q2887 := Oom.fuse_pos _ _ _ _ _ _ q2886 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q2733
                                                          have q2888 := Oom.fuse_neg _ _ _ _ _ _ q2885 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2887
                                                          have q2889 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q922 (Oom.dot (Int.ofNat 1) q2852 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                            (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q922 q2830))) _ q925 q2883 q2888
                                                          have q2890 := Oom.fuse_pos _ _ _ _ _ _ q924 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2889)
                                                          have q2891 := Oom.fuse_left _ _ _ _ _ _ q31 q922 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q2892 := Oom.fuse_cancel _ _ _ _ _ _ q2891 q34 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2893 := Oom.fuse_both _ _ _ _ _ _ q2892 Oom.dotU (Int.ofNat 1) (Int.ofNat 12) (Int.negSucc 10) (@Eq.refl ℤ (Int.negSucc 10))
                                                          have q2894 := Oom.fuse_neg _ _ _ _ _ _ q2893 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2890
                                                          have q2895 := Oom.fuse_cancel _ _ _ _ _ _ q69 q22 (Int.negSucc 3) (Int.ofNat 4) rfl
                                                          have q2896 := Oom.fuse_both _ _ _ _ _ _ q2895 q24 (Int.ofNat 2000020128) (Int.negSucc 9999) (Int.ofNat 2000010128) rfl
                                                          have q2897 := Oom.fuse_both _ _ _ _ _ _ q2896 q26 (Int.negSucc 9) (Int.ofNat 9) (Int.negSucc 0) rfl
                                                          have q2898 := Oom.fuse_cancel _ _ _ _ _ _ q2897 q28 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2899 := Oom.fuse_cancel _ _ _ _ _ _ q2898 q30 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q2900 := Oom.fuse_cancel _ _ _ _ _ _ q2899 q34 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q2901 := Oom.fuse_both _ _ _ _ _ _ q2900 Oom.dotU (Int.ofNat 12) (Int.ofNat 0) (Int.ofNat 12) rfl
                                                          have q2902 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 249999999499997468) (Int.ofNat 1)
                                                          have q2903 := Oom.fuse_right _ _ _ _ _ _ q2902 q22 (Int.negSucc 999999999999999999) (Int.negSucc 249999999499997467999999999999999999) rfl
                                                          have q2904 := Oom.fuse_cancel _ _ _ _ _ _ q2903 q24 (Int.negSucc 249999999499997467) (Int.ofNat 1) rfl
                                                          have q2905 := Oom.fuse_both _ _ _ _ _ _ q2904 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
                                                          have q2906 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 249999999499997468000000000000000000) (Int.ofNat 1)
                                                          have q2907 := Oom.fuse_right _ _ _ _ _ _ q2906 q50 (Int.negSucc 999999999999999999) (Int.negSucc 249999999499997467999999999999999999999999999999999999) rfl
                                                          have q2908 := Oom.fuse_cancel _ _ _ _ _ _ q2907 q22 (Int.negSucc 249999999499997467999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2909 := Oom.fuse_both _ _ _ _ _ _ q2908 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
                                                          have q2910 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 249999999499997468000000000000000000000000000000000000) (Int.ofNat 1)
                                                          have q2911 := @Eq.refl ℤ (Int.negSucc 249999999499997467999999999999999999999999999999999999999999999999999999)
                                                          have q2912 := Oom.fuse_right _ _ _ _ _ _ q2910 (Oom.V c.R) (Int.negSucc 999999999999999999)
                                                            (Int.negSucc 249999999499997467999999999999999999999999999999999999999999999999999999) q2911
                                                          have q2913 := Oom.fuse_cancel _ _ _ _ _ _ q2912 q50 (Int.negSucc 249999999499997467999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2914 := Oom.fuse_both _ _ _ _ _ _ q2913 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
                                                          have q2915 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 249999999499997468000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                                                          have q2916 := @Eq.refl ℤ (Int.negSucc 249999999499997467999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                          have q2917 := Oom.fuse_right _ _ _ _ _ _ q2915 q58 (Int.negSucc 999999999999999999999999999999999999)
                                                            (Int.negSucc 249999999499997467999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q2916
                                                          have q2918 := Oom.fuse_cancel _ _ _ _ _ _ q2917 (Oom.V c.R) (Int.negSucc 249999999499997467999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ
                                                            (Int.ofNat 0))
                                                          have q2919 := Oom.fuse_both _ _ _ _ _ _ q2918 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
                                                          have q2920 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 249999999499997468000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                            (Int.ofNat 249999999499997467999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997)
                                                          have q2921 := Oom.fuse_cancel _ _ _ _ _ _ q2920 q58 (Int.negSucc 249999999499997467999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                            (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2922 := @Eq.refl ℤ (Int.negSucc 249999999499997467999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999996)
                                                          have q2923 := Oom.fuse_both _ _ _ _ _ _ q2921 Oom.dotU (Int.ofNat 3) (Int.negSucc 999999999999999999) (Int.negSucc 0) q2922
                                                          have q2924 := Oom.fuse_pos _ _ _ _ _ _ q2923 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q77
                                                          have q2925 := Oom.fuse_pos _ _ _ _ _ _ q2919 rfl rfl rfl true _ q2924 q120
                                                          have q2926 := Oom.fuse_pos _ _ _ _ _ _ q2914 rfl rfl rfl true _ q2925 q135
                                                          have q2927 := Oom.fuse_pos _ _ _ _ _ _ q2909 rfl rfl rfl true _ q2926 q150
                                                          have q2928 := Oom.fuse_pos _ _ _ _ _ _ q2905 rfl rfl rfl true _ q2927 q165
                                                          have q2929 := Oom.fuse_both _ _ _ _ _ _ q1794 q24 (Int.ofNat 2000010128) (Int.negSucc 999999999999999999) (Int.negSucc 249999999499997467) rfl
                                                          have q2930 := Oom.fuse_cancel _ _ _ _ _ _ q2929 q26 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q2931 := Oom.fuse_both _ _ _ _ _ _ q2930 Oom.dotU (Int.ofNat 12) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 12))
                                                          have q2932 := Oom.fuse_pos _ _ _ _ _ _ q2931 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2928 q256
                                                          have q2936 := Oom.fuse_right _ _ _ _ _ _ q21 q22 (Int.ofNat 4) (Int.negSucc 3) rfl
                                                          have q2937 := Oom.fuse_right _ _ _ _ _ _ q2936 q24 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                                                          have q2938 := Oom.fuse_right _ _ _ _ _ _ q2937 q26 (Int.ofNat 9) (Int.negSucc 8) rfl
                                                          have q2939 := Oom.fuse_right _ _ _ _ _ _ q2938 q28 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                          have q2940 := Oom.fuse_right _ _ _ _ _ _ q2939 q30 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q2941 := Oom.fuse_left _ _ _ _ _ _ q2940 (Oom.L q2) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q2942 := Oom.fuse_cancel _ _ _ _ _ _ q2941 q34 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q2943 := Oom.fuse_both _ _ _ _ _ _ q2942 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q2944 := Oom.fuse_cancel _ _ _ _ _ _ q2895 q24 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                                                          have q2945 := Oom.fuse_cancel _ _ _ _ _ _ q2944 q26 (Int.negSucc 8) (Int.ofNat 9) rfl
                                                          have q2946 := Oom.fuse_cancel _ _ _ _ _ _ q2945 q28 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2947 := Oom.fuse_cancel _ _ _ _ _ _ q2946 q30 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2948 := Oom.fuse_cancel _ _ _ _ _ _ q2947 (Oom.L q2) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q2949 := Oom.fuse_both _ _ _ _ _ _ q2948 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          let q2951 := Oom.L (c.E / c.J ^ 9)
                                                          have q2953 := fun (q2950 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q2) (Oom.dot (Int.negSucc 0) q2951 Oom.dotZ)))) => Oom.Laws.L_leRow _ _
                                                            (Oom.eq_le _ q2 (@Eq.refl ℕ (c.E / c.J ^ 9 :))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q2951 _ _ _ rfl) q2950)
                                                          let q2955 := Oom.L (c.J ^ 9)
                                                          let q2957 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2955 Oom.dotZ)
                                                          have q2958 := Oom.binary_num _ _ (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true)
                                                          have q2959 := Oom.binary_eq _ _ (Scale.T_eq c) (Binary.pow c.dT q2958)
                                                          have q2960 := Oom.binary_eq _ _ (Scale.p_eq c) (Binary.pow c.dp q2958)
                                                          have q2961 := Oom.binary_eq _ _ (Scale.h_eq c) (Binary.pow (shield 10000) q2960)
                                                          have q2962 := Oom.binary_eq _ _ (Scale.s_eq c) (Binary.pow c.S q2958)
                                                          have q2963 := Binary.div (Binary.mul (Binary.pow c.h q2958) q2961) (Binary.pow 4 q2962)
                                                          have q2964 := Binary.mul q2959 (Oom.binary_eq _ _ (Scale.P_eq c) q2963)
                                                          have q2965 := Oom.binary_eq _ _ (Scale.J_eq c) (Binary.pow c.dJ q2958)
                                                          have q2967 := fun (q2954 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q2951 (Oom.dot (Int.ofNat 1) q2955 (Oom.dot (Int.negSucc 0) q323 Oom.dotZ)))))
                                                            (q2956 : Oom.Miss false q2957) => Oom.Laws.L_div_exact _ _ _ rfl (Oom.binary_eq _ _ (Scale.E_eq c) q2964) (Binary.pow 9 q2965) (@Oom.Order.restore _ _ _ _
                                                            (@Oom.Order.ins _ q2951 _ _ _ (@Oom.Order.step _ _ q323 q2955 _ _ rfl) rfl) q2954) q2956
                                                          have q2968 := Oom.fuse_left _ _ _ _ _ _ q2940 q323 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q2969 := Oom.fuse_left _ _ _ _ _ _ q2968 q2955 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                          have q2970 := Oom.fuse_cancel _ _ _ _ _ _ q2969 q2951 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2971 := Oom.fuse_both _ _ _ _ _ _ q2970 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2972 := Oom.fuse_left _ _ _ _ _ _ q69 q22 (Int.negSucc 3) (Int.negSucc 3) rfl
                                                          have q2973 := Oom.fuse_left _ _ _ _ _ _ q2972 q24 (Int.ofNat 10000) (Int.ofNat 10000) rfl
                                                          have q2974 := Oom.fuse_cancel _ _ _ _ _ _ q2973 q26 (Int.negSucc 8) (Int.ofNat 9) rfl
                                                          have q2975 := Oom.fuse_left _ _ _ _ _ _ q2974 q28 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                          have q2976 := Oom.fuse_left _ _ _ _ _ _ q2975 q30 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q2977 := Oom.fuse_left _ _ _ _ _ _ q2976 q323 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q2978 := Oom.fuse_cancel _ _ _ _ _ _ q2977 q2955 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q2979 := Oom.fuse_both _ _ _ _ _ _ q2978 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q2980 := Oom.fuse_cancel _ _ _ _ _ _ q2944 q28 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q2981 := Oom.fuse_cancel _ _ _ _ _ _ q2980 q30 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2982 := Oom.fuse_cancel _ _ _ _ _ _ q2981 q323 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2983 := Oom.fuse_both _ _ _ _ _ _ q2982 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2986 := fun (q2984 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q323 q357))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.E_eq c)))
                                                            (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q347 q323 _ q357 rfl) q2984)
                                                          have q2987 := Oom.fuse_right _ _ _ _ _ _ q2937 q28 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q2988 := Oom.fuse_right _ _ _ _ _ _ q2987 q30 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                          have q2989 := Oom.fuse_left _ _ _ _ _ _ q2988 q347 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q2990 := Oom.fuse_cancel _ _ _ _ _ _ q2989 q323 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q2991 := Oom.fuse_both _ _ _ _ _ _ q2990 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q2996 := fun (q2992 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q347 (Oom.dot (Int.negSucc 0) q354 (Oom.dot (Int.negSucc 0) q355 Oom.dotZ)))))
                                                            (q2993 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q355 Oom.dotZ))) (q2994 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                                            (Int.negSucc 0) q354 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q347 _ _ _
                                                            (@Oom.Order.step _ _ q355 q354 _ _ rfl) rfl) q2992) q2993 q2994
                                                          have q2997 := Oom.fuse_left _ _ _ _ _ _ q2987 q355 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q2998 := Oom.fuse_right _ _ _ _ _ _ q2997 q30 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                          have q2999 := Oom.fuse_left _ _ _ _ _ _ q2998 q354 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q3000 := Oom.fuse_cancel _ _ _ _ _ _ q2999 q347 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q3001 := Oom.fuse_both _ _ _ _ _ _ q3000 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q3002 := Oom.fuse_left _ _ _ _ _ _ q2944 q28 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q3003 := Oom.fuse_left _ _ _ _ _ _ q3002 q355 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q3004 := Oom.fuse_cancel _ _ _ _ _ _ q3003 q30 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q3005 := Oom.fuse_cancel _ _ _ _ _ _ q3004 q354 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q3006 := Oom.fuse_both _ _ _ _ _ _ q3005 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q3009 := fun (q3007 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q355 (Oom.dot (Int.negSucc 0) (Oom.L q373) Oom.dotZ)))) => Oom.Laws.L_leRow _ _
                                                            (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.T_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q355 _ _ rfl) q3007)
                                                          have q3010 := Oom.fuse_right _ _ _ _ _ _ q21 q28 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q3011 := Oom.fuse_left _ _ _ _ _ _ q3010 (Oom.L q373) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q3012 := Oom.fuse_cancel _ _ _ _ _ _ q3011 q355 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q3013 := Oom.fuse_both _ _ _ _ _ _ q3012 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q3014 := Oom.fuse_cancel _ _ _ _ _ _ q69 q28 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q3015 := Oom.fuse_cancel _ _ _ _ _ _ q3014 (Oom.L q373) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q3016 := Oom.fuse_both _ _ _ _ _ _ q3015 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q3017 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q373) (Oom.dot (Int.negSucc 0) q28 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _
                                                            (@Eq.refl ℕ q373))
                                                          have q3018 := Oom.fuse_pos _ _ _ _ _ _ q3016 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q3017
                                                          have q3019 := Oom.fuse_neg _ _ _ _ _ _ q3013 rfl rfl rfl false false q3018
                                                          have q3020 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q3009 q3019)
                                                          have q3021 := Oom.fuse_cancel _ _ _ _ _ _ q3014 q355 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q3022 := Oom.fuse_both _ _ _ _ _ _ q3021 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q3023 := Oom.fuse_pos _ _ _ _ _ _ q3022 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q3020
                                                          have q3026 := fun (q3024 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q354 q399))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.P_eq c)))
                                                            (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q390 q354 _ q399 rfl) q3024)
                                                          have q3027 := Oom.fuse_right _ _ _ _ _ _ q2937 q30 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q3028 := Oom.fuse_left _ _ _ _ _ _ q3027 q390 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q3029 := Oom.fuse_cancel _ _ _ _ _ _ q3028 q354 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q3030 := Oom.fuse_both _ _ _ _ _ _ q3029 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          let q3033 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q396 Oom.dotZ)
                                                          have q3035 := fun (q3031 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q390 (Oom.dot (Int.ofNat 1) q396 q418)))) (q3032 : Oom.Miss false q3033) =>
                                                            Oom.Laws.L_div_exact _ _ _ rfl (Binary.mul (Binary.pow c.h q2958) q2961) (Binary.pow 4 q2962) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q390 _ _ _
                                                            (@Oom.Order.step _ _ q397 q396 _ q418 rfl) rfl) q3031) q3032
                                                          have q3036 := Oom.fuse_left _ _ _ _ _ _ q3027 q397 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q3037 := Oom.fuse_left _ _ _ _ _ _ q3036 q396 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                          have q3038 := Oom.fuse_cancel _ _ _ _ _ _ q3037 q390 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q3039 := Oom.fuse_both _ _ _ _ _ _ q3038 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q3040 := Oom.fuse_left _ _ _ _ _ _ q2895 q24 (Int.ofNat 10000) (Int.ofNat 10000) rfl
                                                          have q3041 := Oom.fuse_left _ _ _ _ _ _ q3040 q30 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q3042 := Oom.fuse_left _ _ _ _ _ _ q3041 q397 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q3043 := Oom.fuse_cancel _ _ _ _ _ _ q3042 q396 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q3044 := Oom.fuse_both _ _ _ _ _ _ q3043 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q3045 := Oom.fuse_cancel _ _ _ _ _ _ q69 q24 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                                                          have q3046 := Oom.fuse_cancel _ _ _ _ _ _ q3045 q30 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q3047 := Oom.fuse_cancel _ _ _ _ _ _ q3046 q397 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q3048 := Oom.fuse_both _ _ _ _ _ _ q3047 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          let q3050 := Oom.dot (Int.negSucc 0) (Oom.L q387) Oom.dotZ
                                                          have q3054 := fun (q3049 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q397 (Oom.dot (Int.negSucc 0) q416 q3050)))) (q3051 : Oom.Miss false (Oom.dot
                                                            (Int.negSucc 0) Oom.dotU q3050)) (q3052 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q416 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl
                                                            (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q397 _ _ _ (@Oom.Order.step _ _ _ q416 _ q3050 rfl) rfl) q3049) q3051 q3052
                                                          have q3055 := Oom.fuse_right _ _ _ _ _ _ q21 q24 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                                                          have q3056 := Oom.fuse_right _ _ _ _ _ _ q3055 q30 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q3057 := Oom.fuse_left _ _ _ _ _ _ q3056 (Oom.L q387) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q3058 := Oom.fuse_left _ _ _ _ _ _ q3057 q416 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q3059 := Oom.fuse_cancel _ _ _ _ _ _ q3058 q397 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q3060 := Oom.fuse_both _ _ _ _ _ _ q3059 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q3061 := Oom.fuse_left _ _ _ _ _ _ q3045 q30 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q3062 := Oom.fuse_left _ _ _ _ _ _ q3061 (Oom.L q387) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q3063 := Oom.fuse_cancel _ _ _ _ _ _ q3062 q416 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q3064 := Oom.fuse_both _ _ _ _ _ _ q3063 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q3065 := Oom.fuse_cancel _ _ _ _ _ _ q69 q30 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q3066 := Oom.fuse_cancel _ _ _ _ _ _ q3065 (Oom.L q387) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q3067 := Oom.fuse_both _ _ _ _ _ _ q3066 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q3068 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q387) (Oom.dot (Int.negSucc 0) q30 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _
                                                            (@Eq.refl ℕ q387))
                                                          have q3069 := Oom.fuse_pos _ _ _ _ _ _ q3067 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q3068
                                                          have q3072 := fun (q3070 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q416 q491))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.h_eq c)))
                                                            (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q442 q416 _ q491 rfl) q3070)
                                                          have q3073 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.p ^ shield 10000 :)) _ (shield_eq 10000) (@Eq.refl Bool true)
                                                          have q3074 := Oom.fuse_right _ _ _ _ _ _ q438 q24 (Int.negSucc 9999) (Int.ofNat 1) rfl
                                                          have q3075 := Oom.fuse_left _ _ _ _ _ _ q3074 q440 (Int.negSucc 9999) (Int.negSucc 0) rfl
                                                          have q3076 := Oom.fuse_cancel _ _ _ _ _ _ q3075 q442 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q3077 := Oom.fuse_both _ _ _ _ _ _ q3076 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q3080 := fun (q3078 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q440 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dp)) Oom.dotZ))) :)) =>
                                                            Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.p_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q440 _ _ rfl) q3078)
                                                          have q3081 := Oom.fuse_right _ _ _ _ _ _ q21 q24 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q3082 := Oom.fuse_left _ _ _ _ _ _ q3081 (Oom.L (2 ^ c.dp) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q3083 := Oom.fuse_cancel _ _ _ _ _ _ q3082 q440 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q3084 := Oom.fuse_both _ _ _ _ _ _ q3083 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q3085 := Oom.fuse_cancel _ _ _ _ _ _ q69 q24 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q3086 := Oom.fuse_cancel _ _ _ _ _ _ q3085 (Oom.L (2 ^ c.dp) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q3087 := Oom.fuse_both _ _ _ _ _ _ q3086 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q3088 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dp :))
                                                          have q3089 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dp)) (Oom.dot (Int.negSucc 0) q24 Oom.dotZ)) :) q3088
                                                          have q3090 := Oom.fuse_pos _ _ _ _ _ _ q3087 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q3089
                                                          have q3091 := Oom.fuse_neg _ _ _ _ _ _ q3084 rfl rfl rfl false false q3090
                                                          have q3092 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q3080 q3091)
                                                          have q3093 := Oom.fuse_cancel _ _ _ _ _ _ q3085 q440 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q3094 := Oom.fuse_both _ _ _ _ _ _ q3093 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q3095 := Oom.fuse_pos _ _ _ _ _ _ q3094 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q3092
                                                          have q3096 := Oom.fuse_neg _ _ _ _ _ _ q3077 rfl rfl rfl false false q3095
                                                          have q3097 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q442 (Oom.dot (Int.negSucc 9999) q440 Oom.dotZ)))) _ q3073 q3096
                                                          have q3098 := Oom.fuse_cancel _ _ _ _ _ _ q3045 q442 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q3099 := Oom.fuse_both _ _ _ _ _ _ q3098 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q3100 := Oom.fuse_pos _ _ _ _ _ _ q3099 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q3097)
                                                          have q3101 := Oom.fuse_left _ _ _ _ _ _ q3055 q442 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q3102 := Oom.fuse_cancel _ _ _ _ _ _ q3101 q416 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q3103 := Oom.fuse_both _ _ _ _ _ _ q3102 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q3104 := Oom.fuse_neg _ _ _ _ _ _ q3103 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q3100
                                                          have q3105 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q3072 q3104)
                                                          have q3106 := Oom.fuse_pos _ _ _ _ _ _ q3064 rfl rfl rfl true _ q3069 q3105
                                                          have q3107 := Oom.fuse_neg _ _ _ _ _ _ q3060 rfl rfl rfl false false q3106
                                                          have q3108 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                                                          have q3109 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                          have q3110 := Oom.fuse_right _ _ _ _ _ _ q3108 q22 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) q3109
                                                          have q3111 := Oom.fuse_cancel _ _ _ _ _ _ q3110 q24 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q3112 := Oom.fuse_both _ _ _ _ _ _ q3111 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q3113 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                                                          have q3114 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                          have q3115 := Oom.fuse_right _ _ _ _ _ _ q3113 q50 (Int.negSucc 999999999999999999)
                                                            (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q3114
                                                          have q3116 := Oom.fuse_cancel _ _ _ _ _ _ q3115 q22 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q3117 := Oom.fuse_both _ _ _ _ _ _ q3116 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q3118 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                                                          have q3119 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                          have q3120 := Oom.fuse_right _ _ _ _ _ _ q3118 (Oom.V c.R) (Int.negSucc 999999999999999999)
                                                            (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q3119
                                                          have q3121 := Oom.fuse_cancel _ _ _ _ _ _ q3120 q50 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ
                                                            (Int.ofNat 0))
                                                          have q3122 := Oom.fuse_both _ _ _ _ _ _ q3121 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q3123 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                                                          have q3124 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                          have q3125 := Oom.fuse_right _ _ _ _ _ _ q3123 q58 (Int.negSucc 999999999999999999999999999999999999)
                                                            (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q3124
                                                          have q3126 := Oom.fuse_cancel _ _ _ _ _ _ q3125 (Oom.V c.R) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                            (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q3127 := Oom.fuse_both _ _ _ _ _ _ q3126 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q3128 := Oom.fuse_nil (Int.ofNat 1)
                                                            (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                            (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                          have q3129 := Oom.fuse_cancel _ _ _ _ _ _ q3128 q58
                                                            (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1)
                                                            (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q3130 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                          have q3131 := Oom.fuse_both _ _ _ _ _ _ q3129 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q3130
                                                          have q3132 := Oom.fuse_pos _ _ _ _ _ _ q3131 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q77
                                                          have q3133 := Oom.fuse_pos _ _ _ _ _ _ q3127 rfl rfl rfl false _ q3132 q120
                                                          have q3134 := Oom.fuse_pos _ _ _ _ _ _ q3122 rfl rfl rfl false _ q3133 q135
                                                          have q3135 := Oom.fuse_pos _ _ _ _ _ _ q3117 rfl rfl rfl false _ q3134 q150
                                                          have q3136 := Oom.fuse_pos _ _ _ _ _ _ q3112 rfl rfl rfl false _ q3135 q165
                                                          have q3137 := Oom.fuse_right _ _ _ _ _ _ q512 q24 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                                                          have q3138 := Oom.fuse_cancel _ _ _ _ _ _ q3137 q26 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q3139 := Oom.fuse_both _ _ _ _ _ _ q3138 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q3140 := Oom.fuse_pos _ _ _ _ _ _ q3139 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3136 q256
                                                          have q3141 := Oom.fuse_right _ _ _ _ _ _ q507 q26 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
                                                          have q3142 := Oom.fuse_cancel _ _ _ _ _ _ q3141 q28 (Int.negSucc 999999999999999999) (Int.ofNat 1) rfl
                                                          have q3143 := Oom.fuse_both _ _ _ _ _ _ q3142 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q3144 := Oom.fuse_pos _ _ _ _ _ _ q3143 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3140 q271
                                                          have q3145 := Oom.fuse_right _ _ _ _ _ _ q69 q28 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                                                          have q3146 := Oom.fuse_cancel _ _ _ _ _ _ q3145 q30 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q3147 := Oom.fuse_both _ _ _ _ _ _ q3146 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q3148 := Oom.fuse_pos _ _ _ _ _ _ q3147 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3144 q286
                                                          have q3149 := Oom.fuse_right _ _ _ _ _ _ q69 q30 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q3150 := Oom.fuse_cancel _ _ _ _ _ _ q3149 (Oom.L q387) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q3151 := Oom.fuse_both _ _ _ _ _ _ q3150 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                          have q3152 := Oom.fuse_pos _ _ _ _ _ _ q3151 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3148 q3068
                                                          let q3153 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q397 (Oom.dot (Int.negSucc 0) q30 (Oom.dot (Int.negSucc 9999) q24 Oom.dotZ)))
                                                          have q3154 := Oom.FM.Forward.constImp (Oom.Miss false q3153) _ q3152
                                                          have q3155 := Oom.fuse_pos _ _ _ _ _ _ q482 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q77
                                                          have q3156 := Oom.fuse_pos _ _ _ _ _ _ q478 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3155 q120
                                                          have q3157 := Oom.fuse_pos _ _ _ _ _ _ q473 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3156 q135
                                                          have q3158 := Oom.fuse_pos _ _ _ _ _ _ q469 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3157 q150
                                                          have q3159 := Oom.fuse_pos _ _ _ _ _ _ q465 rfl rfl rfl false _ q3158 q165
                                                          have q3160 := Oom.fuse_right _ _ _ _ _ _ q69 q24 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                                          have q3161 := Oom.fuse_cancel _ _ _ _ _ _ q3160 q416 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q3162 := Oom.fuse_both _ _ _ _ _ _ q3161 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                          have q3163 := Oom.fuse_pos _ _ _ _ _ _ q3162 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3159 q3105
                                                          have q3164 := Oom.FM.Forward.constImp (Oom.Miss false q3153) _ q3163
                                                          have q3165 := Oom.FM.Forward.lift3 _ _ _ _ q3054 q3107 q3154 q3164
                                                          have q3166 := Oom.fuse_pos _ _ _ _ _ _ q3048 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q3165)
                                                          have q3167 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.s ^ 4 :)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
                                                          have q3168 := Oom.fuse_right _ _ _ _ _ _ q554 q22 (Int.ofNat 4) (Int.negSucc 0) rfl
                                                          have q3169 := Oom.fuse_left _ _ _ _ _ _ q3168 (Oom.L c.s) (Int.ofNat 4) (Int.ofNat 1) rfl
                                                          have q3170 := Oom.fuse_cancel _ _ _ _ _ _ q3169 q396 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q3171 := Oom.fuse_both _ _ _ _ _ _ q3170 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q3172 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.s_eq c))
                                                          have q3173 := Oom.fuse_right _ _ _ _ _ _ q21 q22 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q3174 := Oom.fuse_left _ _ _ _ _ _ q3173 (Oom.L (2 ^ c.S) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q3175 := Oom.fuse_cancel _ _ _ _ _ _ q3174 (Oom.L c.s) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q3176 := Oom.fuse_both _ _ _ _ _ _ q3175 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q3177 := Oom.fuse_cancel _ _ _ _ _ _ q69 q22 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q3178 := Oom.fuse_cancel _ _ _ _ _ _ q3177 (Oom.L (2 ^ c.S) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q3179 := Oom.fuse_both _ _ _ _ _ _ q3178 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q3180 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.S :))
                                                          have q3181 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.S)) (Oom.dot (Int.ofNat 1) q22 Oom.dotZ)) :) q3180
                                                          have q3182 := Oom.fuse_pos _ _ _ _ _ _ q3179 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q3181
                                                          have q3183 := Oom.fuse_neg _ _ _ _ _ _ q3176 rfl rfl rfl false false q3182
                                                          have q3184 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.s) (Oom.dot (Int.ofNat 1) (Oom.L
                                                            (2 ^ c.S)) Oom.dotZ))) :) _ q3172 q3183
                                                          have q3185 := Oom.fuse_cancel _ _ _ _ _ _ q3177 (Oom.L c.s) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q3186 := Oom.fuse_both _ _ _ _ _ _ q3185 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q3187 := Oom.fuse_pos _ _ _ _ _ _ q3186 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q3184)
                                                          have q3188 := Oom.fuse_neg _ _ _ _ _ _ q3171 rfl rfl rfl false false q3187
                                                          have q3189 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4000000000000000000000000000000000000) (Int.ofNat 1)
                                                          have q3190 := Oom.fuse_right _ _ _ _ _ _ q3189 q58 (Int.negSucc 999999999999999999999999999999999999)
                                                            (Int.negSucc 3999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                                                          have q3191 := Oom.fuse_cancel _ _ _ _ _ _ q3190 (Oom.V c.R) (Int.negSucc 3999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q3192 := Oom.fuse_both _ _ _ _ _ _ q3191 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q3193 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000000)
                                                            (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                          have q3194 := Oom.fuse_cancel _ _ _ _ _ _ q3193 q58 (Int.negSucc 3999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q3195 := @Eq.refl ℤ (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                          have q3196 := Oom.fuse_both _ _ _ _ _ _ q3194 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q3195
                                                          have q3197 := Oom.fuse_pos _ _ _ _ _ _ q3196 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q77
                                                          have q3198 := Oom.fuse_pos _ _ _ _ _ _ q3192 rfl rfl rfl true _ q3197 q120
                                                          have q3199 := Oom.fuse_right _ _ _ _ _ _ q1845 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 3999999999999999999999999999999999999) rfl
                                                          have q3200 := Oom.fuse_cancel _ _ _ _ _ _ q3199 q50 (Int.negSucc 3999999999999999999) (Int.ofNat 1) rfl
                                                          have q3201 := Oom.fuse_both _ _ _ _ _ _ q3200 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q3202 := Oom.fuse_pos _ _ _ _ _ _ q3201 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3198 q135
                                                          have q3203 := Oom.fuse_right _ _ _ _ _ _ q1841 q50 (Int.negSucc 999999999999999999) (Int.negSucc 3999999999999999999) rfl
                                                          have q3204 := Oom.fuse_cancel _ _ _ _ _ _ q3203 q22 (Int.negSucc 3) (Int.ofNat 1) rfl
                                                          have q3205 := Oom.fuse_both _ _ _ _ _ _ q3204 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q3206 := Oom.fuse_pos _ _ _ _ _ _ q3205 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3202 q150
                                                          have q3207 := Oom.fuse_cancel _ _ _ _ _ _ q2936 q396 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q3208 := Oom.fuse_both _ _ _ _ _ _ q3207 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                          have q3209 := Oom.fuse_neg _ _ _ _ _ _ q3208 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q3206
                                                          have q3210 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q396 (Oom.dot (Int.ofNat 4) (Oom.L c.s) Oom.dotZ))))
                                                            (Oom.Miss false q3033) _ q3167 q3188 q3209
                                                          have q3211 := Oom.fuse_pos _ _ _ _ _ _ q3044 rfl rfl rfl true _ q3166 (Oom.FM.Forward.toHolds _ _ q3210)
                                                          have q3212 := Oom.fuse_neg _ _ _ _ _ _ q3039 rfl rfl rfl false false q3211
                                                          have q3213 := Oom.fuse_pos _ _ _ _ _ _ q3196 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q77
                                                          have q3214 := Oom.fuse_pos _ _ _ _ _ _ q3192 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3213 q120
                                                          have q3215 := Oom.fuse_pos _ _ _ _ _ _ q3201 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3214 q135
                                                          have q3216 := Oom.fuse_pos _ _ _ _ _ _ q3205 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3215 q150
                                                          have q3217 := Oom.fuse_right _ _ _ _ _ _ q69 q22 (Int.negSucc 3) (Int.negSucc 3) rfl
                                                          have q3218 := Oom.fuse_cancel _ _ _ _ _ _ q3217 q396 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q3219 := Oom.fuse_both _ _ _ _ _ _ q3218 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                          have q3220 := Oom.fuse_pos _ _ _ _ _ _ q3219 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3216 (Oom.FM.Forward.toHolds _ _ q578)
                                                          let q3221 := Oom.dot (Int.negSucc 9999) q24 (Oom.dot (Int.ofNat 4) q22 Oom.dotZ)
                                                          have q3222 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q390 (Oom.dot (Int.negSucc 0) q30 q3221)))) _ q3220
                                                          have q3223 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q3035 q3212 q3222)
                                                          have q3224 := Oom.fuse_cancel _ _ _ _ _ _ q2944 q30 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q3225 := Oom.fuse_cancel _ _ _ _ _ _ q3224 q390 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q3226 := Oom.fuse_both _ _ _ _ _ _ q3225 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q3227 := Oom.fuse_pos _ _ _ _ _ _ q3226 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q3223
                                                          have q3228 := Oom.fuse_neg _ _ _ _ _ _ q3030 rfl rfl rfl false false q3227
                                                          have q3229 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q3026 q3228)
                                                          have q3230 := Oom.fuse_pos _ _ _ _ _ _ q3006 rfl rfl rfl true _ q3023 q3229
                                                          have q3231 := Oom.fuse_neg _ _ _ _ _ _ q3001 rfl rfl rfl false false q3230
                                                          have q3232 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                            (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                          have q3233 := Oom.fuse_cancel _ _ _ _ _ _ q3232 q58
                                                            (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ
                                                            (Int.ofNat 0))
                                                          have q3234 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                          have q3235 := Oom.fuse_both _ _ _ _ _ _ q3233 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q3234
                                                          have q3236 := Oom.fuse_pos _ _ _ _ _ _ q3235 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q77
                                                          have q3237 := Oom.fuse_right _ _ _ _ _ _ q3118 q58 (Int.negSucc 999999999999999999999999999999999999)
                                                            (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                                                          have q3238 := Oom.fuse_cancel _ _ _ _ _ _ q3237 (Oom.V c.R) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1)
                                                            (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q3239 := Oom.fuse_both _ _ _ _ _ _ q3238 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q3240 := Oom.fuse_pos _ _ _ _ _ _ q3239 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3236 q120
                                                          have q3241 := Oom.fuse_right _ _ _ _ _ _ q3113 (Oom.V c.R) (Int.negSucc 999999999999999999)
                                                            (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                                                          have q3242 := Oom.fuse_cancel _ _ _ _ _ _ q3241 q50 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q3243 := Oom.fuse_both _ _ _ _ _ _ q3242 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q3244 := Oom.fuse_pos _ _ _ _ _ _ q3243 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3240 q135
                                                          have q3245 := Oom.fuse_right _ _ _ _ _ _ q3108 q50 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                                                          have q3246 := Oom.fuse_cancel _ _ _ _ _ _ q3245 q22 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q3247 := Oom.fuse_both _ _ _ _ _ _ q3246 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q3248 := Oom.fuse_pos _ _ _ _ _ _ q3247 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3244 q150
                                                          have q3249 := Oom.fuse_right _ _ _ _ _ _ q512 q22 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                                                          have q3250 := Oom.fuse_cancel _ _ _ _ _ _ q3249 q24 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q3251 := Oom.fuse_both _ _ _ _ _ _ q3250 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q3252 := Oom.fuse_pos _ _ _ _ _ _ q3251 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3248 q165
                                                          have q3253 := Oom.fuse_right _ _ _ _ _ _ q507 q24 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
                                                          have q3254 := Oom.fuse_cancel _ _ _ _ _ _ q3253 q26 (Int.negSucc 999999999999999999) (Int.ofNat 1) rfl
                                                          have q3255 := Oom.fuse_both _ _ _ _ _ _ q3254 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q3256 := Oom.fuse_pos _ _ _ _ _ _ q3255 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3252 q256
                                                          have q3257 := Oom.fuse_right _ _ _ _ _ _ q69 q26 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                                                          have q3258 := Oom.fuse_cancel _ _ _ _ _ _ q3257 q28 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q3259 := Oom.fuse_both _ _ _ _ _ _ q3258 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q3260 := Oom.fuse_pos _ _ _ _ _ _ q3259 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3256 q271
                                                          have q3261 := Oom.fuse_right _ _ _ _ _ _ q69 q28 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q3262 := Oom.fuse_cancel _ _ _ _ _ _ q3261 q355 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q3263 := Oom.fuse_both _ _ _ _ _ _ q3262 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                          have q3264 := Oom.fuse_pos _ _ _ _ _ _ q3263 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3260 q3020
                                                          let q3265 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q347 (Oom.dot (Int.negSucc 0) q30 (Oom.dot (Int.negSucc 0) q28 q3221)))
                                                          have q3266 := Oom.FM.Forward.constImp (Oom.Miss false q3265) _ q3264
                                                          have q3267 := Oom.fuse_right _ _ _ _ _ _ q69 q22 (Int.ofNat 4) (Int.ofNat 4) rfl
                                                          have q3268 := Oom.fuse_right _ _ _ _ _ _ q3267 q24 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                                          have q3269 := Oom.fuse_right _ _ _ _ _ _ q3268 q30 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q3270 := Oom.fuse_cancel _ _ _ _ _ _ q3269 q354 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q3271 := Oom.fuse_both _ _ _ _ _ _ q3270 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                          have q3272 := Oom.fuse_pos _ _ _ _ _ _ q608 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q77
                                                          have q3273 := Oom.fuse_pos _ _ _ _ _ _ q604 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3272 q120
                                                          have q3274 := Oom.fuse_pos _ _ _ _ _ _ q599 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3273 q135
                                                          have q3275 := Oom.fuse_pos _ _ _ _ _ _ q594 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3274 q150
                                                          have q3276 := Oom.fuse_pos _ _ _ _ _ _ q615 rfl rfl rfl false _ q3275 q165
                                                          have q3277 := Oom.fuse_pos _ _ _ _ _ _ q589 rfl rfl rfl false _ q3276 q256
                                                          have q3278 := Oom.fuse_pos _ _ _ _ _ _ q585 rfl rfl rfl false _ q3277 q271
                                                          have q3279 := Oom.fuse_pos _ _ _ _ _ _ q621 rfl rfl rfl false _ q3278 q286
                                                          have q3280 := Oom.fuse_pos _ _ _ _ _ _ q3271 rfl rfl rfl false _ q3279 q3229
                                                          have q3281 := Oom.FM.Forward.constImp (Oom.Miss false q3265) _ q3280
                                                          have q3282 := Oom.FM.Forward.lift3 _ _ _ _ q2996 q3231 q3266 q3281
                                                          have q3283 := Oom.fuse_cancel _ _ _ _ _ _ q2981 q347 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q3284 := Oom.fuse_both _ _ _ _ _ _ q3283 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q3285 := Oom.fuse_pos _ _ _ _ _ _ q3284 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q3282)
                                                          have q3286 := Oom.fuse_neg _ _ _ _ _ _ q2991 rfl rfl rfl false false q3285
                                                          have q3287 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q2986 q3286)
                                                          have q3288 := Oom.fuse_pos _ _ _ _ _ _ q2983 rfl rfl rfl true _ Oom.miss_zero q3287
                                                          have q3289 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.J ^ 9 :)) _ (@Eq.refl ℕ 9) (@Eq.refl Bool true)
                                                          have q3290 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 9)
                                                          have q3291 := Oom.fuse_right _ _ _ _ _ _ q3290 q26 (Int.ofNat 9) (Int.negSucc 0) rfl
                                                          have q3292 := Oom.fuse_left _ _ _ _ _ _ q3291 (Oom.L c.J) (Int.ofNat 9) (Int.ofNat 1) rfl
                                                          have q3293 := Oom.fuse_cancel _ _ _ _ _ _ q3292 q2955 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q3294 := Oom.fuse_both _ _ _ _ _ _ q3293 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q3295 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.J_eq c))
                                                          have q3296 := Oom.fuse_right _ _ _ _ _ _ q21 q26 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q3297 := Oom.fuse_left _ _ _ _ _ _ q3296 (Oom.L (2 ^ c.dJ) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q3298 := Oom.fuse_cancel _ _ _ _ _ _ q3297 (Oom.L c.J) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q3299 := Oom.fuse_both _ _ _ _ _ _ q3298 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q3300 := Oom.fuse_cancel _ _ _ _ _ _ q69 q26 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q3301 := Oom.fuse_cancel _ _ _ _ _ _ q3300 (Oom.L (2 ^ c.dJ) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q3302 := Oom.fuse_both _ _ _ _ _ _ q3301 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q3303 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dJ :))
                                                          have q3304 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dJ)) (Oom.dot (Int.ofNat 1) q26 Oom.dotZ)) :) q3303
                                                          have q3305 := Oom.fuse_pos _ _ _ _ _ _ q3302 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q3304
                                                          have q3306 := Oom.fuse_neg _ _ _ _ _ _ q3299 rfl rfl rfl false false q3305
                                                          have q3307 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.J) (Oom.dot (Int.ofNat 1) (Oom.L
                                                            (2 ^ c.dJ)) Oom.dotZ))) :) _ q3295 q3306
                                                          have q3308 := Oom.fuse_cancel _ _ _ _ _ _ q3300 (Oom.L c.J) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q3309 := Oom.fuse_both _ _ _ _ _ _ q3308 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q3310 := Oom.fuse_pos _ _ _ _ _ _ q3309 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q3307)
                                                          have q3311 := Oom.fuse_neg _ _ _ _ _ _ q3294 rfl rfl rfl false false q3310
                                                          have q3312 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9) (Int.ofNat 1)
                                                          have q3313 := Oom.fuse_right _ _ _ _ _ _ q3312 q24 (Int.negSucc 999999999999999999) (Int.negSucc 8999999999999999999) rfl
                                                          have q3314 := Oom.fuse_cancel _ _ _ _ _ _ q3313 q26 (Int.negSucc 8) (Int.ofNat 1) rfl
                                                          have q3315 := Oom.fuse_both _ _ _ _ _ _ q3314 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q3316 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9000000000000000000) (Int.ofNat 1)
                                                          have q3317 := Oom.fuse_right _ _ _ _ _ _ q3316 q22 (Int.negSucc 999999999999999999) (Int.negSucc 8999999999999999999999999999999999999) rfl
                                                          have q3318 := Oom.fuse_cancel _ _ _ _ _ _ q3317 q24 (Int.negSucc 8999999999999999999) (Int.ofNat 1) rfl
                                                          have q3319 := Oom.fuse_both _ _ _ _ _ _ q3318 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q3320 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9000000000000000000000000000000000000) (Int.ofNat 1)
                                                          have q3321 := Oom.fuse_right _ _ _ _ _ _ q3320 q50 (Int.negSucc 999999999999999999) (Int.negSucc 8999999999999999999999999999999999999999999999999999999) rfl
                                                          have q3322 := Oom.fuse_cancel _ _ _ _ _ _ q3321 q22 (Int.negSucc 8999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q3323 := Oom.fuse_both _ _ _ _ _ _ q3322 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q3324 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                                                          have q3325 := @Eq.refl ℤ (Int.negSucc 8999999999999999999999999999999999999999999999999999999999999999999999999)
                                                          have q3326 := Oom.fuse_right _ _ _ _ _ _ q3324 (Oom.V c.R) (Int.negSucc 999999999999999999)
                                                            (Int.negSucc 8999999999999999999999999999999999999999999999999999999999999999999999999) q3325
                                                          have q3327 := Oom.fuse_cancel _ _ _ _ _ _ q3326 q50 (Int.negSucc 8999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q3328 := Oom.fuse_both _ _ _ _ _ _ q3327 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q3329 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                                                          have q3330 := @Eq.refl ℤ (Int.negSucc 8999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                          have q3331 := Oom.fuse_right _ _ _ _ _ _ q3329 q58 (Int.negSucc 999999999999999999999999999999999999)
                                                            (Int.negSucc 8999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q3330
                                                          have q3332 := Oom.fuse_cancel _ _ _ _ _ _ q3331 (Oom.V c.R) (Int.negSucc 8999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ
                                                            (Int.ofNat 0))
                                                          have q3333 := Oom.fuse_both _ _ _ _ _ _ q3332 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q3334 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                            (Int.ofNat 9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                          have q3335 := Oom.fuse_cancel _ _ _ _ _ _ q3334 q58 (Int.negSucc 8999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                            (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q3336 := @Eq.refl ℤ (Int.negSucc 9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                          have q3337 := Oom.fuse_both _ _ _ _ _ _ q3335 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q3336
                                                          have q3338 := Oom.fuse_pos _ _ _ _ _ _ q3337 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q77
                                                          have q3339 := Oom.fuse_pos _ _ _ _ _ _ q3333 rfl rfl rfl true _ q3338 q120
                                                          have q3340 := Oom.fuse_pos _ _ _ _ _ _ q3328 rfl rfl rfl true _ q3339 q135
                                                          have q3341 := Oom.fuse_pos _ _ _ _ _ _ q3323 rfl rfl rfl true _ q3340 q150
                                                          have q3342 := Oom.fuse_pos _ _ _ _ _ _ q3319 rfl rfl rfl true _ q3341 q165
                                                          have q3343 := Oom.fuse_pos _ _ _ _ _ _ q3315 rfl rfl rfl true _ q3342 q256
                                                          have q3344 := Oom.fuse_right _ _ _ _ _ _ q21 q26 (Int.ofNat 9) (Int.negSucc 8) rfl
                                                          have q3345 := Oom.fuse_cancel _ _ _ _ _ _ q3344 q2955 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q3346 := Oom.fuse_both _ _ _ _ _ _ q3345 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                          have q3347 := Oom.fuse_neg _ _ _ _ _ _ q3346 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q3343
                                                          have q3348 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2955 (Oom.dot (Int.ofNat 9) (Oom.L c.J) Oom.dotZ))))
                                                            (Oom.Miss false q2957) _ q3289 q3311 q3347
                                                          have q3349 := Oom.fuse_pos _ _ _ _ _ _ q2979 rfl rfl rfl true _ q3288 (Oom.FM.Forward.toHolds _ _ q3348)
                                                          have q3350 := Oom.fuse_neg _ _ _ _ _ _ q2971 rfl rfl rfl false false q3349
                                                          have q3351 := Oom.fuse_pos _ _ _ _ _ _ q3337 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q77
                                                          have q3352 := Oom.fuse_pos _ _ _ _ _ _ q3333 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3351 q120
                                                          have q3353 := Oom.fuse_pos _ _ _ _ _ _ q3328 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3352 q135
                                                          have q3354 := Oom.fuse_pos _ _ _ _ _ _ q3323 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3353 q150
                                                          have q3355 := Oom.fuse_pos _ _ _ _ _ _ q3319 rfl rfl rfl false _ q3354 q165
                                                          have q3356 := Oom.fuse_pos _ _ _ _ _ _ q3315 rfl rfl rfl false _ q3355 q256
                                                          have q3357 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.J ^ 9 :)) _ (@Eq.refl ℕ 9) (@Eq.refl Bool true)
                                                          have q3358 := Oom.fuse_right _ _ _ _ _ _ q3290 q26 (Int.negSucc 8) (Int.ofNat 1) rfl
                                                          have q3359 := Oom.fuse_left _ _ _ _ _ _ q3358 (Oom.L c.J) (Int.negSucc 8) (Int.negSucc 0) rfl
                                                          have q3360 := Oom.fuse_cancel _ _ _ _ _ _ q3359 q2955 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q3361 := Oom.fuse_both _ _ _ _ _ _ q3360 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q3364 := fun (q3362 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.J) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dJ)) Oom.dotZ))) :)) =>
                                                            Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.J_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q3362)
                                                          have q3365 := Oom.fuse_right _ _ _ _ _ _ q21 q26 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q3366 := Oom.fuse_left _ _ _ _ _ _ q3365 (Oom.L (2 ^ c.dJ) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q3367 := Oom.fuse_cancel _ _ _ _ _ _ q3366 (Oom.L c.J) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q3368 := Oom.fuse_both _ _ _ _ _ _ q3367 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q3369 := Oom.fuse_cancel _ _ _ _ _ _ q69 q26 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q3370 := Oom.fuse_cancel _ _ _ _ _ _ q3369 (Oom.L (2 ^ c.dJ) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q3371 := Oom.fuse_both _ _ _ _ _ _ q3370 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q3372 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dJ :))
                                                          have q3373 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dJ)) (Oom.dot (Int.negSucc 0) q26 Oom.dotZ)) :) q3372
                                                          have q3374 := Oom.fuse_pos _ _ _ _ _ _ q3371 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q3373
                                                          have q3375 := Oom.fuse_neg _ _ _ _ _ _ q3368 rfl rfl rfl false false q3374
                                                          have q3376 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q3364 q3375)
                                                          have q3377 := Oom.fuse_cancel _ _ _ _ _ _ q3369 (Oom.L c.J) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q3378 := Oom.fuse_both _ _ _ _ _ _ q3377 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q3379 := Oom.fuse_pos _ _ _ _ _ _ q3378 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q3376
                                                          have q3380 := Oom.fuse_neg _ _ _ _ _ _ q3361 rfl rfl rfl false false q3379
                                                          have q3381 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q2955 (Oom.dot (Int.negSucc 8) (Oom.L c.J) Oom.dotZ)))) _ q3357 q3380
                                                          have q3382 := Oom.fuse_right _ _ _ _ _ _ q69 q26 (Int.negSucc 8) (Int.negSucc 8) rfl
                                                          have q3383 := Oom.fuse_cancel _ _ _ _ _ _ q3382 q2955 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q3384 := Oom.fuse_both _ _ _ _ _ _ q3383 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                          have q3385 := Oom.fuse_pos _ _ _ _ _ _ q3384 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3356 (Oom.FM.Forward.toHolds _ _ q3381)
                                                          have q3386 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q2951 (Oom.dot (Int.negSucc 0) q30 (Oom.dot (Int.negSucc 0) q28 (Oom.dot
                                                            (Int.ofNat 9) q26 q3221)))))) _ q3385
                                                          have q3387 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q2967 q3350 q3386)
                                                          have q3388 := Oom.fuse_cancel _ _ _ _ _ _ q2947 q2951 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q3389 := Oom.fuse_both _ _ _ _ _ _ q3388 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q3390 := Oom.fuse_pos _ _ _ _ _ _ q3389 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q3387
                                                          have q3391 := Oom.fuse_left _ _ _ _ _ _ q2940 q2951 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q3392 := Oom.fuse_cancel _ _ _ _ _ _ q3391 (Oom.L q2) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q3393 := Oom.fuse_both _ _ _ _ _ _ q3392 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q3394 := Oom.fuse_neg _ _ _ _ _ _ q3393 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q3390
                                                          have q3395 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q2953 q3394)
                                                          have q3396 := Oom.fuse_pos _ _ _ _ _ _ q2949 rfl rfl rfl true _ Oom.miss_zero q3395
                                                          have q3397 := Oom.fuse_neg _ _ _ _ _ _ q2943 rfl rfl rfl true true q3396
                                                          have q3401 := fun (q1 : Nat.lt q2 q19) => have q2935 := (fun (q2933 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q34 (Oom.dot (Int.negSucc 0)
                                                            (Oom.L q2) Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q34 _ _ rfl) q2933) :); have q3398 := (Oom.FM.Forward.toHolds _ _
                                                            (Oom.FM.Forward.lift1 _ _ q2935 q3397) :); have q3399 := (Oom.fuse_pos _ _ _ _ _ _ q2901 rfl rfl rfl false _ q2932 q3398 :);
                                                            (Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q34 (Oom.dot (Int.ofNat 1) q32 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                               (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q34 (Oom.dot (Int.ofNat 1) q922 Oom.dotZ)))) _ q20 q917 q2894 q3399 :)
                                                          exact Nat.le_of_not_gt q3401)
    uses := ?_
  }, ?_⟩
  · intro bits r x p eqn nz
    change emit (dec short bits) = _ at eqn
    cases h : dec short bits with
    | none => simp [h, emit] at eqn
    | some b =>
      have out : (order b).output = some r := by simpa [h, emit] using eqn
      have ne : (∑ u, assess d x (order b) u) ≠ 0 := by
        rw [← value, out]; exact nz
      obtain ⟨u, _, hu⟩ := exists_ne_zero_of_sum_ne_zero ne
      have e : (order b).list = r := by
        unfold output at out
        split at out
        · exact Option.some.inj out
        · contradiction
      rw [← e]
      exact (Fintype.sum_equiv (Finite.equivFin I).symm _ _ (fun _ => rfl)).trans_le
        (load b x u p hu)
  · intro x
    exact (sum_dec short (fun z => (emit z).elim 0 (fun r => r.eval d x)) rfl).trans
      (sum_congr rfl (fun b _ => value d x (order b)))

end Order

namespace Tape

variable {A B : Type} [Fintype A] [Fintype B] (t : Tape c A) (s : Tape c B) {m : ℕ}

/-- Sum one evaluation fiber, with exponent normalization. -/
lemma account (ht : t.Before m) (hs : s.After m) (a : A) (f : c.Scratch → ℚ) (g : B → ℚ)
    (matchup : ∀ u, t.get u = a →
      f u = 2 ^ ((t.fee : ℤ) + s.fee - volume c) * g (s.get u)) :
    (∑ u ∈ univ.filter (fun u => t.get u = a), f u) = ∑ b, g b := by
  rw [← sum_fiberwise _ s.get]
  refine sum_congr rfl fun b _ => ?_
  rw [filter_filter]
  let z := 2 ^ ((t.fee : ℤ) + s.fee - volume c) * g b
  rw [sum_congr (g := fun _ => z) rfl]
  · have h := (t.join s ht hs).uniform (a, b) z
    simp only [get_join, Prod.mk.injEq, fee_join, ← sum_filter] at h
    rw [h]; dsimp only [z]
    rw [← mul_assoc, ← zpow_add₀ (by decide)]
    push_cast
    rw [show _ - (_ + _) + (_ + _ - _) = (0 : ℤ) from
      sub_add_sub_cancel _ _ _ |>.trans (sub_self _)]
    simp
  · intro u hu
    obtain ⟨_, e, h⟩ := mem_filter.mp hu
    rw [matchup _ e, h]

end OAI.NumberTheory.HeckeWeil.Flats.Press.Tape
