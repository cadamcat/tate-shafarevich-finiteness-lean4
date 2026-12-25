-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.HeckeWeil.Flats.TaskSpec

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats

open scoped Classical
open Finset

namespace Scale

variable (c : Scale)

-- A worker acts on `bankCount` banks in parallel, each a flat shelf
-- of `bankLen` chunks plus a script (sparse list of jobs).
def bankLen := 2 * c.maxInputs
def bankCount := c.pageCount * c.T / c.maxInputs + 1
abbrev Bank := Fin c.bankCount
abbrev Position := Fin c.bankLen
abbrev ReadAt := c.Position × Fin c.q
abbrev Shelf := c.ReadAt → Bool
abbrev Saved := c.TaskState × SignType
abbrev Script := c.Position → Option (c.Size × c.TaskKey)

variable {c}

namespace Script

-- Each job specifies chunk count via `Size`, starting at its position.
-- We give a semantics for *any* script, not requiring non-overlap etc.
def itemSize (i : Option (c.Size × c.TaskKey)) : ℕ :=
  i.elim 0 (fun p => p.1.val + 1)

def fits (s : c.Script) : Prop :=
  (∑ j, itemSize (s j)) ≤ c.bankLen

def move (j : c.Position) (i : c.Size) : c.Position :=
  if h : j.val + i.val < c.bankLen then ⟨_, h⟩ else j

def input (j : c.Position) (a : c.Size) (x : c.Shelf) : c.Size → Bits c.q :=
  fun i k => if i ≤ a then x (move j i, k) else false

def itemSign (d : c.Dictionary) (x : c.Shelf) (j : c.Position)
    (i : Option (c.Size × c.TaskKey)) : SignType :=
  i.elim 1 (fun p => (d p.1 p.2).eval (p.1.val + 1) (input j p.1 x))

/-- Result of executing the script. -/
def value (s : c.Script) (d : c.Dictionary) (x : c.Shelf) :=
  ∏ j, itemSign d x j (s j)

end Script

namespace Micro

def someRead : c.ReadAt := (⟨0, by (set_option backward.isDefEq.respectTransparency false in
                                    let q3 := Oom.L (bankLen c)
                                    have q6 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                    have q7 := Oom.fuse_left _ _ _ _ _ _ q6 q3 (Int.negSucc 0) (Int.negSucc 0) rfl
                                    have q8 := Oom.fuse_cancel _ _ _ _ _ _ q7 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                    have q9 := Oom.fuse_both _ _ _ _ _ _ q8 Oom.dotU (Int.ofNat 0) (Int.negSucc 128000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                      (Int.ofNat 128000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001) rfl
                                    let q11 := maxInputs c
                                    let q12 := Oom.L (2 * q11)
                                    have q14 := fun (q10 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q3 (Oom.dot (Int.negSucc 0) q12 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ (bankLen c) (@Eq.refl ℕ
                                      (2 * q11))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q12 q3 _ _ rfl) q10)
                                    let q16 := Oom.L q11
                                    have q20 := fun (q15 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q12 (Oom.dot (Int.negSucc 0) q16 (Oom.dot (Int.negSucc 0) (Oom.L 2) Oom.dotZ))))) (q17 : Oom.Miss false
                                      (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 2) Oom.dotZ))) (q18 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q16 Oom.dotZ))) =>
                                      Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q12 _ _ _ (@Oom.Order.step _ _ _ q16 _ _ rfl) rfl) q15) q17 q18
                                    have q21 := Oom.fuse_left _ _ _ _ _ _ q6 (Oom.L 2) (Int.negSucc 0) (Int.negSucc 0) rfl
                                    have q22 := Oom.fuse_left _ _ _ _ _ _ q21 q16 (Int.negSucc 0) (Int.negSucc 0) rfl
                                    have q23 := Oom.fuse_cancel _ _ _ _ _ _ q22 q12 (Int.ofNat 1) (Int.ofNat 1) rfl
                                    have q24 := @Eq.refl ℤ (Int.ofNat 128000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                    have q25 := Oom.fuse_both _ _ _ _ _ _ q23 Oom.dotU (Int.ofNat 0) (Int.negSucc 128000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                      (Int.ofNat 128000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001) q24
                                    have q26 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                    have q27 := Oom.fuse_left _ _ _ _ _ _ q26 (Oom.L 2) (Int.negSucc 0) (Int.negSucc 0) rfl
                                    have q28 := Oom.fuse_cancel _ _ _ _ _ _ q27 q16 (Int.negSucc 0) (Int.ofNat 1) rfl
                                    have q29 := Oom.fuse_both _ _ _ _ _ _ q28 Oom.dotU (Int.ofNat 128000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                      (Int.negSucc 127999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) rfl
                                    let q31 := Oom.L (c.p ^ shield 128)
                                    have q33 := fun (q30 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q16 (Oom.dot (Int.negSucc 0) q31 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ q11 (@Eq.refl ℕ
                                      (c.p ^ shield 128))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q31 q16 _ _ rfl) q30)
                                    have q34 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.p ^ shield 128)) _ (shield_eq 128) (@Eq.refl Bool true)
                                    have q35 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 128)
                                    have q36 := Oom.fuse_left _ _ _ _ _ _ q35 (Oom.L c.p) (Int.negSucc 127) (Int.negSucc 0) rfl
                                    have q37 := Oom.fuse_cancel _ _ _ _ _ _ q36 q31 (Int.ofNat 1) (Int.ofNat 1) rfl
                                    have q38 := Oom.fuse_both _ _ _ _ _ _ q37 Oom.dotU (Int.ofNat 0) (Int.negSucc 127999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                      (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) rfl
                                    let q40 := Oom.L (2 ^ c.dp)
                                    have q42 := fun (q39 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.p) (Oom.dot (Int.negSucc 0) q40 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _
                                      (p_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q40 _ _ _ rfl) q39)
                                    let q44 := Oom.V (shield 1000000000000000000 * c.S)
                                    have q46 := fun (q43 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dp) (Oom.dot (Int.negSucc 0) q44 Oom.dotZ)))) => Oom.Laws.V_le _ _ (dp_lower c)
                                      (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q44 _ _ _ rfl) q43)
                                    have q47 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                                    have q48 := Oom.fuse_left _ _ _ _ _ _ q47 (Oom.V c.S) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                    have q49 := Oom.fuse_cancel _ _ _ _ _ _ q48 q44 (Int.ofNat 1) (Int.ofNat 1) rfl
                                    have q50 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                    have q51 := Oom.fuse_both _ _ _ _ _ _ q49 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                      (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q50
                                    let q53 := Oom.V (shield 1000000000000000000 * c.dS)
                                    have q55 := fun (q52 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.S) (Oom.dot (Int.negSucc 0) q53 Oom.dotZ)))) => Oom.Laws.V_le _ _ (S_lower c)
                                      (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q53 _ _ _ rfl) q52)
                                    let q57 := Oom.V (shield 1000000000000000000 * c.R)
                                    have q59 := fun (q56 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) q57 Oom.dotZ)))) => Oom.Laws.V_le _ _ (dS_lower c)
                                      (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q57 _ _ _ rfl) q56)
                                    let q61 := Oom.V (shield 1000000000000000000 * c.R0)
                                    have q63 := fun (q60 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) q61 Oom.dotZ)))) => Oom.Laws.V_le _ _ (R_lower c)
                                      (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q61 _ _ _ rfl) q60)
                                    have q64 := Oom.fuse_cancel _ _ _ _ _ _ q26 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                    have q65 := Oom.fuse_both _ _ _ _ _ _ q64 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                    let q67 := Oom.V (shield 1000000000000000000 * c.M)
                                    have q69 := fun (q66 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) q67 Oom.dotZ)))) => Oom.Laws.V_le _ _ (R0_lower c)
                                      (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q67 _ _ _ rfl) q66)
                                    have q70 := Oom.fuse_cancel _ _ _ _ _ _ q26 (Oom.V c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
                                    have q71 := Oom.fuse_both _ _ _ _ _ _ q70 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                    have q74 := fun (q72 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.M) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _
                                      (M_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q72)
                                    have q75 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                                    have q76 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q75)
                                    have q77 := Oom.fuse_cancel _ _ _ _ _ _ q26 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                    have q78 := Oom.fuse_both _ _ _ _ _ _ q77 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                    have q79 := Oom.fuse_pos _ _ _ _ _ _ q78 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q76
                                    have q80 := Oom.fuse_left _ _ _ _ _ _ q6 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                    have q81 := Oom.fuse_cancel _ _ _ _ _ _ q80 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                                    have q82 := Oom.fuse_both _ _ _ _ _ _ q81 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
                                    have q83 := Oom.fuse_neg _ _ _ _ _ _ q82 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q79
                                    have q84 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q74 q83)
                                    have q85 := Oom.fuse_pos _ _ _ _ _ _ q71 rfl rfl rfl true _ Oom.miss_zero q84
                                    have q86 := Oom.fuse_left _ _ _ _ _ _ q47 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                    have q87 := Oom.fuse_cancel _ _ _ _ _ _ q86 q67 (Int.ofNat 1) (Int.ofNat 1) rfl
                                    have q88 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000)
                                    have q89 := Oom.fuse_both _ _ _ _ _ _ q87 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) q88
                                    have q90 := Oom.fuse_neg _ _ _ _ _ _ q89 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q85
                                    have q91 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q67 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.M) Oom.dotZ)))) _
                                      (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q90
                                    have q92 := Oom.fuse_cancel _ _ _ _ _ _ q26 q67 (Int.negSucc 0) (Int.ofNat 1) rfl
                                    have q93 := Oom.fuse_both _ _ _ _ _ _ q92 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                    have q94 := Oom.fuse_pos _ _ _ _ _ _ q93 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q91)
                                    have q95 := Oom.fuse_left _ _ _ _ _ _ q6 q67 (Int.negSucc 0) (Int.negSucc 0) rfl
                                    have q96 := Oom.fuse_cancel _ _ _ _ _ _ q95 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                    have q97 := Oom.fuse_both _ _ _ _ _ _ q96 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q88
                                    have q98 := Oom.fuse_neg _ _ _ _ _ _ q97 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q94
                                    have q99 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q69 q98)
                                    have q100 := Oom.fuse_pos _ _ _ _ _ _ q65 rfl rfl rfl true _ Oom.miss_zero q99
                                    have q101 := Oom.fuse_left _ _ _ _ _ _ q47 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                    have q102 := Oom.fuse_cancel _ _ _ _ _ _ q101 q61 (Int.ofNat 1) (Int.ofNat 1) rfl
                                    have q103 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                    have q104 := Oom.fuse_both _ _ _ _ _ _ q102 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q103
                                    have q105 := Oom.fuse_neg _ _ _ _ _ _ q104 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q100
                                    have q106 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q61 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R0) Oom.dotZ)))) _
                                      (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q105
                                    have q107 := Oom.fuse_cancel _ _ _ _ _ _ q26 q61 (Int.negSucc 0) (Int.ofNat 1) rfl
                                    have q108 := Oom.fuse_both _ _ _ _ _ _ q107 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                      (Int.ofNat 0) rfl
                                    have q109 := Oom.fuse_pos _ _ _ _ _ _ q108 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q106)
                                    have q110 := Oom.fuse_left _ _ _ _ _ _ q6 q61 (Int.negSucc 0) (Int.negSucc 0) rfl
                                    have q111 := Oom.fuse_cancel _ _ _ _ _ _ q110 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) rfl
                                    have q112 := Oom.fuse_both _ _ _ _ _ _ q111 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                      (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q103
                                    have q113 := Oom.fuse_neg _ _ _ _ _ _ q112 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q109
                                    have q114 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q63 q113)
                                    have q115 := Oom.fuse_cancel _ _ _ _ _ _ q26 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
                                    have q116 := Oom.fuse_both _ _ _ _ _ _ q115 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                      (Int.ofNat 0) rfl
                                    have q117 := Oom.fuse_pos _ _ _ _ _ _ q116 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q114
                                    have q118 := Oom.fuse_left _ _ _ _ _ _ q47 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                    have q119 := Oom.fuse_cancel _ _ _ _ _ _ q118 q57 (Int.ofNat 1) (Int.ofNat 1) rfl
                                    have q120 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                    have q121 := Oom.fuse_both _ _ _ _ _ _ q119 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                      (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q120
                                    have q122 := Oom.fuse_neg _ _ _ _ _ _ q121 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q117
                                    have q123 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q57 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R) Oom.dotZ)))) _
                                      (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q122
                                    have q124 := Oom.fuse_cancel _ _ _ _ _ _ q26 q57 (Int.negSucc 0) (Int.ofNat 1) rfl
                                    have q125 := Oom.fuse_both _ _ _ _ _ _ q124 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                      (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                    have q126 := Oom.fuse_pos _ _ _ _ _ _ q125 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q123)
                                    have q127 := Oom.fuse_left _ _ _ _ _ _ q6 q57 (Int.negSucc 0) (Int.negSucc 0) rfl
                                    have q128 := Oom.fuse_cancel _ _ _ _ _ _ q127 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) rfl
                                    have q129 := Oom.fuse_both _ _ _ _ _ _ q128 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                      (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q120
                                    have q130 := Oom.fuse_neg _ _ _ _ _ _ q129 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q126
                                    have q131 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q59 q130)
                                    have q132 := Oom.fuse_cancel _ _ _ _ _ _ q26 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                                    have q133 := Oom.fuse_both _ _ _ _ _ _ q132 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                      (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                    have q134 := Oom.fuse_pos _ _ _ _ _ _ q133 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q131
                                    have q135 := Oom.fuse_left _ _ _ _ _ _ q47 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                    have q136 := Oom.fuse_cancel _ _ _ _ _ _ q135 q53 (Int.ofNat 1) (Int.ofNat 1) rfl
                                    have q137 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                    have q138 := Oom.fuse_both _ _ _ _ _ _ q136 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                      (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q137
                                    have q139 := Oom.fuse_neg _ _ _ _ _ _ q138 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q134
                                    have q140 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q53 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dS) Oom.dotZ)))) _
                                      (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q139
                                    have q141 := Oom.fuse_cancel _ _ _ _ _ _ q26 q53 (Int.negSucc 0) (Int.ofNat 1) rfl
                                    have q142 := Oom.fuse_both _ _ _ _ _ _ q141 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                      (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                    have q143 := Oom.fuse_pos _ _ _ _ _ _ q142 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q140)
                                    have q144 := Oom.fuse_left _ _ _ _ _ _ q6 q53 (Int.negSucc 0) (Int.negSucc 0) rfl
                                    have q145 := Oom.fuse_cancel _ _ _ _ _ _ q144 (Oom.V c.S) (Int.ofNat 1) (Int.ofNat 1) rfl
                                    have q146 := Oom.fuse_both _ _ _ _ _ _ q145 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                      (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q137
                                    have q147 := Oom.fuse_neg _ _ _ _ _ _ q146 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q143
                                    have q148 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q55 q147)
                                    have q149 := Oom.fuse_cancel _ _ _ _ _ _ q26 (Oom.V c.S) (Int.negSucc 0) (Int.ofNat 1) rfl
                                    have q150 := Oom.fuse_both _ _ _ _ _ _ q149 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                      (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                    have q151 := Oom.fuse_pos _ _ _ _ _ _ q150 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q148
                                    have q152 := Oom.fuse_neg _ _ _ _ _ _ q51 rfl rfl rfl false false q151
                                    have q153 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q44 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.S) Oom.dotZ)))) _
                                      (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q152
                                    have q154 := Oom.fuse_cancel _ _ _ _ _ _ q26 q44 (Int.negSucc 0) (Int.ofNat 1) rfl
                                    have q155 := Oom.fuse_both _ _ _ _ _ _ q154 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                      (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                    have q156 := Oom.fuse_pos _ _ _ _ _ _ q155 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q153)
                                    have q157 := Oom.fuse_left _ _ _ _ _ _ q6 q44 (Int.negSucc 0) (Int.negSucc 0) rfl
                                    have q158 := Oom.fuse_cancel _ _ _ _ _ _ q157 (Oom.V c.dp) (Int.ofNat 1) (Int.ofNat 1) rfl
                                    have q159 := Oom.fuse_both _ _ _ _ _ _ q158 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                      (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q50
                                    have q160 := Oom.fuse_neg _ _ _ _ _ _ q159 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q156
                                    have q161 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q46 q160)
                                    have q162 := Oom.fuse_cancel _ _ _ _ _ _ q26 (Oom.V c.dp) (Int.negSucc 0) (Int.ofNat 1) rfl
                                    have q163 := Oom.fuse_both _ _ _ _ _ _ q162 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                      (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                    have q164 := Oom.fuse_pos _ _ _ _ _ _ q163 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q161
                                    have q165 := Oom.fuse_left _ _ _ _ _ _ q6 (Oom.V c.dp) (Int.negSucc 0) (Int.negSucc 0) rfl
                                    have q166 := Oom.fuse_cancel _ _ _ _ _ _ q165 q40 (Int.ofNat 1) (Int.ofNat 1) rfl
                                    have q167 := Oom.fuse_both _ _ _ _ _ _ q166 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                      (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) rfl
                                    have q168 := Oom.fuse_neg _ _ _ _ _ _ q167 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q164
                                    have q169 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q40 (Oom.dot (Int.negSucc 0) (Oom.V c.dp) Oom.dotZ)))) _ (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ
                                      (2 ^ c.dp))) q168
                                    have q170 := Oom.fuse_cancel _ _ _ _ _ _ q26 q40 (Int.negSucc 0) (Int.ofNat 1) rfl
                                    have q171 := Oom.fuse_both _ _ _ _ _ _ q170 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                      (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                    have q172 := Oom.fuse_pos _ _ _ _ _ _ q171 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q169)
                                    have q173 := Oom.fuse_left _ _ _ _ _ _ q6 q40 (Int.negSucc 0) (Int.negSucc 0) rfl
                                    have q174 := Oom.fuse_cancel _ _ _ _ _ _ q173 (Oom.L c.p) (Int.ofNat 1) (Int.ofNat 1) rfl
                                    have q175 := Oom.fuse_both _ _ _ _ _ _ q174 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                      (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q50
                                    have q176 := Oom.fuse_neg _ _ _ _ _ _ q175 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q172
                                    have q177 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q42 q176)
                                    have q178 := Oom.fuse_cancel _ _ _ _ _ _ q26 (Oom.L c.p) (Int.negSucc 0) (Int.ofNat 1) rfl
                                    have q179 := Oom.fuse_both _ _ _ _ _ _ q178 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                      (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                    have q180 := Oom.fuse_pos _ _ _ _ _ _ q179 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q177
                                    have q181 := Oom.fuse_neg _ _ _ _ _ _ q38 rfl rfl rfl false false q180
                                    have q182 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q31 (Oom.dot (Int.negSucc 127) (Oom.L c.p) Oom.dotZ)))) _ q34 q181
                                    have q183 := Oom.fuse_cancel _ _ _ _ _ _ q26 q31 (Int.negSucc 0) (Int.ofNat 1) rfl
                                    have q184 := Oom.fuse_both _ _ _ _ _ _ q183 Oom.dotU (Int.ofNat 128000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                      (Int.negSucc 127999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                    have q185 := Oom.fuse_pos _ _ _ _ _ _ q184 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q182)
                                    have q186 := Oom.fuse_left _ _ _ _ _ _ q6 q31 (Int.negSucc 0) (Int.negSucc 0) rfl
                                    have q187 := Oom.fuse_cancel _ _ _ _ _ _ q186 q16 (Int.ofNat 1) (Int.ofNat 1) rfl
                                    have q188 := @Eq.refl ℤ (Int.ofNat 128000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                    have q189 := Oom.fuse_both _ _ _ _ _ _ q187 Oom.dotU (Int.ofNat 0) (Int.negSucc 127999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                      (Int.ofNat 128000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q188
                                    have q190 := Oom.fuse_neg _ _ _ _ _ _ q189 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q185
                                    have q191 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q33 q190)
                                    have q192 := Oom.fuse_pos _ _ _ _ _ _ q29 rfl rfl rfl true _ (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q26 _ _ _ rfl) _ _ _ _ rfl) rfl rfl rfl _ _ Oom.miss_zero
                                      (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 2 rfl 1 rfl))) q191
                                    have q193 := Oom.fuse_neg _ _ _ _ _ _ q25 rfl rfl rfl false false q192
                                    have q194 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2)
                                    have q195 := Oom.fuse_cancel _ _ _ _ _ _ q194 (Oom.L 2) (Int.negSucc 0) (Int.ofNat 1) rfl
                                    have q196 := Oom.fuse_both _ _ _ _ _ _ q195 Oom.dotU (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                    have q197 := Oom.fuse_pos _ _ _ _ _ _ q196 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 2 rfl 1 (@Eq.refl Bool true)))
                                    let q198 := Oom.dot (Int.negSucc 128000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) Oom.dotU (Oom.dot (Int.ofNat 1) q12 Oom.dotZ)
                                    have q199 := Oom.FM.Forward.constImp (Oom.Miss false q198) _ q197
                                    have q200 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 128000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                    have q201 := Oom.fuse_cancel _ _ _ _ _ _ q200 q16 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                    have q202 := @Eq.refl ℤ (Int.negSucc 128000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                    have q203 := Oom.fuse_both _ _ _ _ _ _ q201 Oom.dotU (Int.negSucc 0) (Int.negSucc 127999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                      (Int.negSucc 0) q202
                                    have q204 := Oom.fuse_pos _ _ _ _ _ _ q203 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q191
                                    have q205 := Oom.FM.Forward.constImp (Oom.Miss false q198) _ q204
                                    have q206 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q20 q193 q199 q205)
                                    have q207 := Oom.fuse_cancel _ _ _ _ _ _ q26 q12 (Int.negSucc 0) (Int.ofNat 1) rfl
                                    have q208 := Oom.fuse_both _ _ _ _ _ _ q207 Oom.dotU (Int.ofNat 128000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                      (Int.negSucc 128000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 0) rfl
                                    have q209 := Oom.fuse_pos _ _ _ _ _ _ q208 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q206
                                    have q210 := Oom.fuse_left _ _ _ _ _ _ q6 q12 (Int.negSucc 0) (Int.negSucc 0) rfl
                                    have q211 := Oom.fuse_cancel _ _ _ _ _ _ q210 q3 (Int.ofNat 1) (Int.ofNat 1) rfl
                                    have q212 := Oom.fuse_both _ _ _ _ _ _ q211 Oom.dotU (Int.ofNat 0) (Int.negSucc 128000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                      (Int.ofNat 128000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001) q24
                                    have q213 := Oom.fuse_neg _ _ _ _ _ _ q212 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q209
                                    have q214 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q14 q213)
                                    have q215 := Oom.fuse_cancel _ _ _ _ _ _ q26 q3 (Int.negSucc 0) (Int.ofNat 1) rfl
                                    have q216 := Oom.fuse_both _ _ _ _ _ _ q215 Oom.dotU (Int.ofNat 128000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                      (Int.negSucc 128000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 0) rfl
                                    have q217 := Oom.fuse_pos _ _ _ _ _ _ q216 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q214
                                    have q218 := Oom.fuse_neg _ _ _ _ _ _ q9 rfl rfl rfl false false q217
                                    have q220 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 128000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002)
                                    have q221 := Oom.fuse_cancel _ _ _ _ _ _ q220 (Oom.L 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                    have q222 := @Eq.refl ℤ (Int.negSucc 128000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                    have q223 := Oom.fuse_both _ _ _ _ _ _ q221 Oom.dotU (Int.negSucc 0) (Int.negSucc 128000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                      (Int.negSucc 0) q222
                                    have q225 := fun (q1 : Nat.le (bankLen c) 0) => have q5 := (fun (q2 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 0) (Oom.dot (Int.negSucc 0) q3 Oom.dotZ)))) =>
                                      Oom.Laws.L_leRow _ _ q1 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q3 _ _ _ rfl) q2) :); have q219 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q5 q218) :);
                                      have q224 := (Oom.fuse_pos _ _ _ _ _ _ q223 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q219 :); (Oom.Laws.L_zeroRow _ rfl q224 :)
                                    exact Nat.lt_of_not_ge q225)⟩, ⟨0, by (set_option backward.isDefEq.respectTransparency false in
                                                                           have q2 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                                           let q3 := Oom.V c.dp
                                                                           have q4 := Oom.fuse_right _ _ _ _ _ _ q2 q3 (Int.negSucc 9999999999999999979) (Int.negSucc 9999999999999999979) rfl
                                                                           have q5 := Oom.fuse_cancel _ _ _ _ _ _ q4 (Oom.L 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q6 := Oom.fuse_both _ _ _ _ _ _ q5 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                           let q8 := Oom.V (shield 1000000000000000000 * c.S)
                                                                           have q10 := fun (q7 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q3 (Oom.dot (Int.negSucc 0) q8 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                                             (dp_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q8 q3 _ _ rfl) q7)
                                                                           have q11 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                                           have q12 := Oom.fuse_left _ _ _ _ _ _ q11 q8 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q13 := Oom.fuse_cancel _ _ _ _ _ _ q12 q3 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           have q14 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                           have q15 := Oom.fuse_both _ _ _ _ _ _ q13 Oom.dotU (Int.ofNat 0)
                                                                             (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                             (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q14
                                                                           have q16 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                                                                           have q17 := Oom.fuse_left _ _ _ _ _ _ q16 (Oom.V c.S) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                                           have q18 := Oom.fuse_cancel _ _ _ _ _ _ q17 q8 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           have q19 := Oom.fuse_both _ _ _ _ _ _ q18 Oom.dotU (Int.ofNat 0)
                                                                             (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                             (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q14
                                                                           let q21 := Oom.V (shield 1000000000000000000 * c.dS)
                                                                           have q23 := fun (q20 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.S) (Oom.dot (Int.negSucc 0) q21 Oom.dotZ)))) =>
                                                                             Oom.Laws.V_le _ _ (S_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q21 _ _ _ rfl) q20)
                                                                           let q25 := Oom.V (shield 1000000000000000000 * c.R)
                                                                           have q27 := fun (q24 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) q25 Oom.dotZ)))) =>
                                                                             Oom.Laws.V_le _ _ (dS_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q25 _ _ _ rfl) q24)
                                                                           let q29 := Oom.V (shield 1000000000000000000 * c.R0)
                                                                           have q31 := fun (q28 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) q29 Oom.dotZ)))) =>
                                                                             Oom.Laws.V_le _ _ (R_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q29 _ _ _ rfl) q28)
                                                                           have q32 := Oom.fuse_cancel _ _ _ _ _ _ q2 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q33 := Oom.fuse_both _ _ _ _ _ _ q32 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999)
                                                                             (Int.ofNat 0) rfl
                                                                           let q35 := Oom.V (shield 1000000000000000000 * c.M)
                                                                           have q37 := fun (q34 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) q35 Oom.dotZ)))) =>
                                                                             Oom.Laws.V_le _ _ (R0_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q35 _ _ _ rfl) q34)
                                                                           have q38 := Oom.fuse_cancel _ _ _ _ _ _ q2 (Oom.V c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q39 := Oom.fuse_both _ _ _ _ _ _ q38 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                                                           have q42 := fun (q40 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.M) (Oom.dot (Int.negSucc 0) (Oom.V
                                                                             (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (M_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q40)
                                                                           have q43 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                                                                           have q44 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ))
                                                                             (And.right q43)
                                                                           have q45 := Oom.fuse_cancel _ _ _ _ _ _ q2 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q46 := Oom.fuse_both _ _ _ _ _ _ q45 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                                                           have q47 := Oom.fuse_pos _ _ _ _ _ _ q46 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q44
                                                                           have q48 := Oom.fuse_left _ _ _ _ _ _ q11 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q49 := Oom.fuse_cancel _ _ _ _ _ _ q48 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           have q50 := Oom.fuse_both _ _ _ _ _ _ q49 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ
                                                                             (Int.ofNat 1000000000000000000))
                                                                           have q51 := Oom.fuse_neg _ _ _ _ _ _ q50 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q47
                                                                           have q52 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q42 q51)
                                                                           have q53 := Oom.fuse_pos _ _ _ _ _ _ q39 rfl rfl rfl true _ Oom.miss_zero q52
                                                                           have q54 := Oom.fuse_left _ _ _ _ _ _ q16 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                                           have q55 := Oom.fuse_cancel _ _ _ _ _ _ q54 q35 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           have q56 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000)
                                                                           have q57 := Oom.fuse_both _ _ _ _ _ _ q55 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) q56
                                                                           have q58 := Oom.fuse_neg _ _ _ _ _ _ q57 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q53
                                                                           have q59 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q35 (Oom.dot (Int.negSucc 999999999999999999)
                                                                             (Oom.V c.M) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q58
                                                                           have q60 := Oom.fuse_cancel _ _ _ _ _ _ q2 q35 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q61 := Oom.fuse_both _ _ _ _ _ _ q60 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999)
                                                                             (Int.ofNat 0) rfl
                                                                           have q62 := Oom.fuse_pos _ _ _ _ _ _ q61 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q59)
                                                                           have q63 := Oom.fuse_left _ _ _ _ _ _ q11 q35 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q64 := Oom.fuse_cancel _ _ _ _ _ _ q63 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           have q65 := Oom.fuse_both _ _ _ _ _ _ q64 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999)
                                                                             (Int.ofNat 1000000000000000000000000000000000000) q56
                                                                           have q66 := Oom.fuse_neg _ _ _ _ _ _ q65 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q62
                                                                           have q67 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q37 q66)
                                                                           have q68 := Oom.fuse_pos _ _ _ _ _ _ q33 rfl rfl rfl true _ Oom.miss_zero q67
                                                                           have q69 := Oom.fuse_left _ _ _ _ _ _ q16 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                                           have q70 := Oom.fuse_cancel _ _ _ _ _ _ q69 q29 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           have q71 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                                           have q72 := Oom.fuse_both _ _ _ _ _ _ q70 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                                             (Int.ofNat 1000000000000000000000000000000000000) q71
                                                                           have q73 := Oom.fuse_neg _ _ _ _ _ _ q72 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q68
                                                                           have q74 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q29 (Oom.dot (Int.negSucc 999999999999999999)
                                                                             (Oom.V c.R0) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q73
                                                                           have q75 := Oom.fuse_cancel _ _ _ _ _ _ q2 q29 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q76 := Oom.fuse_both _ _ _ _ _ _ q75 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                                             (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                                           have q77 := Oom.fuse_pos _ _ _ _ _ _ q76 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q74)
                                                                           have q78 := Oom.fuse_left _ _ _ _ _ _ q11 q29 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q79 := Oom.fuse_cancel _ _ _ _ _ _ q78 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           have q80 := Oom.fuse_both _ _ _ _ _ _ q79 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                                             (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q71
                                                                           have q81 := Oom.fuse_neg _ _ _ _ _ _ q80 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q77
                                                                           have q82 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q31 q81)
                                                                           have q83 := Oom.fuse_cancel _ _ _ _ _ _ q2 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q84 := Oom.fuse_both _ _ _ _ _ _ q83 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                                             (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                                           have q85 := Oom.fuse_pos _ _ _ _ _ _ q84 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q82
                                                                           have q86 := Oom.fuse_left _ _ _ _ _ _ q16 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                                           have q87 := Oom.fuse_cancel _ _ _ _ _ _ q86 q25 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           have q88 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                           have q89 := Oom.fuse_both _ _ _ _ _ _ q87 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                             (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q88
                                                                           have q90 := Oom.fuse_neg _ _ _ _ _ _ q89 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q85
                                                                           have q91 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q25 (Oom.dot (Int.negSucc 999999999999999999)
                                                                             (Oom.V c.R) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q90
                                                                           have q92 := Oom.fuse_cancel _ _ _ _ _ _ q2 q25 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q93 := Oom.fuse_both _ _ _ _ _ _ q92 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                             (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                                           have q94 := Oom.fuse_pos _ _ _ _ _ _ q93 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q91)
                                                                           have q95 := Oom.fuse_left _ _ _ _ _ _ q11 q25 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q96 := Oom.fuse_cancel _ _ _ _ _ _ q95 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           have q97 := Oom.fuse_both _ _ _ _ _ _ q96 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                             (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q88
                                                                           have q98 := Oom.fuse_neg _ _ _ _ _ _ q97 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q94
                                                                           have q99 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q27 q98)
                                                                           have q100 := Oom.fuse_cancel _ _ _ _ _ _ q2 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q101 := Oom.fuse_both _ _ _ _ _ _ q100 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                             (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                                           have q102 := Oom.fuse_pos _ _ _ _ _ _ q101 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q99
                                                                           have q103 := Oom.fuse_left _ _ _ _ _ _ q16 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                                           have q104 := Oom.fuse_cancel _ _ _ _ _ _ q103 q21 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           have q105 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                           have q106 := Oom.fuse_both _ _ _ _ _ _ q104 Oom.dotU (Int.ofNat 0)
                                                                             (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                             (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q105
                                                                           have q107 := Oom.fuse_neg _ _ _ _ _ _ q106 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q102
                                                                           have q108 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q21 (Oom.dot (Int.negSucc 999999999999999999)
                                                                             (Oom.V c.dS) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q107
                                                                           have q109 := Oom.fuse_cancel _ _ _ _ _ _ q2 q21 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q110 := Oom.fuse_both _ _ _ _ _ _ q109 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                             (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                                           have q111 := Oom.fuse_pos _ _ _ _ _ _ q110 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q108)
                                                                           have q112 := Oom.fuse_left _ _ _ _ _ _ q11 q21 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q113 := Oom.fuse_cancel _ _ _ _ _ _ q112 (Oom.V c.S) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           have q114 := Oom.fuse_both _ _ _ _ _ _ q113 Oom.dotU (Int.ofNat 0)
                                                                             (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                             (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q105
                                                                           have q115 := Oom.fuse_neg _ _ _ _ _ _ q114 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q111
                                                                           have q116 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q23 q115)
                                                                           have q117 := Oom.fuse_cancel _ _ _ _ _ _ q2 (Oom.V c.S) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q118 := Oom.fuse_both _ _ _ _ _ _ q117 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                             (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                                           have q119 := Oom.fuse_pos _ _ _ _ _ _ q118 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q116
                                                                           have q120 := Oom.fuse_neg _ _ _ _ _ _ q19 rfl rfl rfl false false q119
                                                                           have q121 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q8 (Oom.dot (Int.negSucc 999999999999999999)
                                                                             (Oom.V c.S) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q120
                                                                           have q122 := Oom.fuse_cancel _ _ _ _ _ _ q2 q8 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q123 := Oom.fuse_both _ _ _ _ _ _ q122 Oom.dotU
                                                                             (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                             (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                                           have q124 := Oom.fuse_pos _ _ _ _ _ _ q123 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q121)
                                                                           have q125 := Oom.fuse_neg _ _ _ _ _ _ q15 rfl rfl rfl false false q124
                                                                           have q126 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q10 q125)
                                                                           have q127 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9999999999999999980)
                                                                             (Int.ofNat 9999999999999999980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                                           have q128 := Oom.fuse_cancel _ _ _ _ _ _ q127 q3 (Int.negSucc 9999999999999999979) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q129 := @Eq.refl ℤ (Int.negSucc 9999999999999999980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                           have q130 := Oom.fuse_both _ _ _ _ _ _ q128 Oom.dotU (Int.negSucc 0)
                                                                             (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q129
                                                                           have q131 := Oom.fuse_pos _ _ _ _ _ _ q130 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q126
                                                                           have q135 := Oom.fuse_right _ _ _ _ _ _ q11 q3 (Int.negSucc 9999999999999999979) (Int.ofNat 9999999999999999980) rfl
                                                                           have q136 := Oom.fuse_left _ _ _ _ _ _ q135 (Oom.L c.q) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q137 := Oom.fuse_cancel _ _ _ _ _ _ q136 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q138 := Oom.fuse_both _ _ _ _ _ _ q137 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           let q140 := Oom.L (c.H / c.p ^ 20)
                                                                           have q142 := fun (q139 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.q) (Oom.dot (Int.negSucc 0) q140 Oom.dotZ)))) =>
                                                                             Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (q_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q140 _ _ _ rfl) q139)
                                                                           have q143 := Oom.binary_num _ _ (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true)
                                                                           have q144 := Oom.binary_eq _ _ (H_eq c) (Binary.pow c.dH q143)
                                                                           have q145 := Oom.binary_eq _ _ (p_eq c) (Binary.pow c.dp q143)
                                                                           have q146 := Oom.Laws.L_div_exact _ _ _ rfl q144 (Binary.pow 20 q145)
                                                                           let q147 := Oom.L (c.p ^ 20)
                                                                           have q148 := Oom.fuse_left _ _ _ _ _ _ q135 q147 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           have q149 := Oom.fuse_left _ _ _ _ _ _ q148 (Oom.L c.H) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                           have q150 := Oom.fuse_cancel _ _ _ _ _ _ q149 q140 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q151 := Oom.fuse_both _ _ _ _ _ _ q150 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q152 := Oom.fuse_both _ _ _ _ _ _ q2 q3 (Int.ofNat 9999999999999999980) (Int.negSucc 9999999999999999999) (Int.negSucc 19) rfl
                                                                           have q153 := Oom.fuse_left _ _ _ _ _ _ q152 q147 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           have q154 := Oom.fuse_cancel _ _ _ _ _ _ q153 (Oom.L c.H) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q155 := Oom.fuse_both _ _ _ _ _ _ q154 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q156 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.p ^ 20)) _ (@Eq.refl ℕ 20) (@Eq.refl Bool true)
                                                                           have q157 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 20)
                                                                           have q158 := Oom.fuse_right _ _ _ _ _ _ q157 q3 (Int.ofNat 20) (Int.negSucc 0) rfl
                                                                           let q159 := Oom.L c.p
                                                                           have q160 := Oom.fuse_left _ _ _ _ _ _ q158 q159 (Int.ofNat 20) (Int.ofNat 1) rfl
                                                                           have q161 := Oom.fuse_cancel _ _ _ _ _ _ q160 q147 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q162 := Oom.fuse_both _ _ _ _ _ _ q161 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                           have q163 := Oom.fuse_right _ _ _ _ _ _ q11 q3 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                           let q164 := Oom.L (2 ^ c.dp)
                                                                           have q165 := Oom.fuse_left _ _ _ _ _ _ q163 q164 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           have q166 := Oom.fuse_cancel _ _ _ _ _ _ q165 q159 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q167 := Oom.fuse_both _ _ _ _ _ _ q166 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q168 := Oom.fuse_cancel _ _ _ _ _ _ q2 q3 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q169 := Oom.fuse_cancel _ _ _ _ _ _ q168 q164 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                           have q170 := Oom.fuse_both _ _ _ _ _ _ q169 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                           have q171 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q164 (Oom.dot (Int.ofNat 1) q3 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _
                                                                             (@Eq.refl ℕ (2 ^ c.dp)))
                                                                           have q172 := Oom.fuse_pos _ _ _ _ _ _ q170 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q171
                                                                           have q173 := Oom.fuse_neg _ _ _ _ _ _ q167 rfl rfl rfl false false q172
                                                                           have q174 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q159 (Oom.dot (Int.ofNat 1) q164 Oom.dotZ)))) _
                                                                             (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (p_eq c))) q173
                                                                           have q175 := Oom.fuse_cancel _ _ _ _ _ _ q168 q159 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                           have q176 := Oom.fuse_both _ _ _ _ _ _ q175 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                           have q177 := Oom.fuse_pos _ _ _ _ _ _ q176 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q174)
                                                                           have q178 := Oom.fuse_neg _ _ _ _ _ _ q162 rfl rfl rfl false false q177
                                                                           have q179 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 20)
                                                                             (Int.ofNat 20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                                           have q180 := Oom.fuse_cancel _ _ _ _ _ _ q179 q3 (Int.negSucc 19) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q181 := @Eq.refl ℤ (Int.negSucc 20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                           have q182 := Oom.fuse_both _ _ _ _ _ _ q180 Oom.dotU (Int.negSucc 0)
                                                                             (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q181
                                                                           have q183 := Oom.fuse_pos _ _ _ _ _ _ q182 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q126
                                                                           have q184 := Oom.fuse_right _ _ _ _ _ _ q11 q3 (Int.ofNat 20) (Int.negSucc 19) rfl
                                                                           have q185 := Oom.fuse_cancel _ _ _ _ _ _ q184 q147 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q186 := Oom.fuse_both _ _ _ _ _ _ q185 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                           have q187 := Oom.fuse_neg _ _ _ _ _ _ q186 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q183
                                                                           let q188 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q147 Oom.dotZ)
                                                                           have q189 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q147 (Oom.dot (Int.ofNat 20) q159 Oom.dotZ))))
                                                                             (Oom.Miss false q188) _ q156 q178 q187
                                                                           have q190 := Oom.fuse_cancel _ _ _ _ _ _ q2 q3 (Int.negSucc 19) (Int.ofNat 20) rfl
                                                                           have q191 := Oom.fuse_cancel _ _ _ _ _ _ q190 q147 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                           have q192 := Oom.fuse_both _ _ _ _ _ _ q191 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                           have q193 := Oom.fuse_pos _ _ _ _ _ _ q192 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q189)
                                                                           let q195 := Oom.L (2 ^ c.dH)
                                                                           have q197 := fun (q194 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.H) (Oom.dot (Int.negSucc 0) q195 Oom.dotZ)))) =>
                                                                             Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (H_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q195 _ _ _ rfl) q194)
                                                                           have q198 := Oom.fuse_right _ _ _ _ _ _ q11 q3 (Int.negSucc 9999999999999999999) (Int.ofNat 10000000000000000000) rfl
                                                                           have q199 := Oom.fuse_left _ _ _ _ _ _ q198 q195 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q200 := Oom.fuse_cancel _ _ _ _ _ _ q199 (Oom.L c.H) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q201 := Oom.fuse_both _ _ _ _ _ _ q200 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           let q203 := Oom.V (10 * c.dJ)
                                                                           have q205 := fun (q202 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dH) (Oom.dot (Int.negSucc 0) q203 Oom.dotZ)))) =>
                                                                             Oom.Laws.V_le _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (dH_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q203 _ _ _ rfl) q202)
                                                                           have q206 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ (10 * c.dJ)) _ (@Eq.refl ℕ 10)
                                                                           have q207 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 10)
                                                                           have q208 := Oom.fuse_right _ _ _ _ _ _ q207 q3 (Int.negSucc 9999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                                           have q209 := Oom.fuse_left _ _ _ _ _ _ q208 (Oom.V c.dJ) (Int.negSucc 9) (Int.negSucc 0) rfl
                                                                           have q210 := Oom.fuse_cancel _ _ _ _ _ _ q209 q203 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q211 := Oom.fuse_both _ _ _ _ _ _ q210 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                           let q213 := Oom.V (shield 1000000000000000000 * c.dp)
                                                                           have q215 := fun (q212 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dJ) (Oom.dot (Int.negSucc 0) q213 Oom.dotZ)))) =>
                                                                             Oom.Laws.V_le _ _ (dJ_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q213 _ _ _ rfl) q212)
                                                                           have q216 := Oom.fuse_right _ _ _ _ _ _ q11 q3 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                                           have q217 := Oom.fuse_left _ _ _ _ _ _ q216 q213 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q218 := Oom.fuse_cancel _ _ _ _ _ _ q217 (Oom.V c.dJ) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q219 := Oom.fuse_both _ _ _ _ _ _ q218 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q220 := Oom.fuse_cancel _ _ _ _ _ _ q2 q3 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                                                           have q221 := Oom.fuse_cancel _ _ _ _ _ _ q220 q213 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q222 := Oom.fuse_both _ _ _ _ _ _ q221 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q223 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q213 (Oom.dot (Int.negSucc 999999999999999999) q3 Oom.dotZ)))
                                                                             (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                                                           have q224 := Oom.fuse_pos _ _ _ _ _ _ q222 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q223
                                                                           have q225 := Oom.fuse_neg _ _ _ _ _ _ q219 rfl rfl rfl false false q224
                                                                           have q226 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q215 q225)
                                                                           have q227 := Oom.fuse_cancel _ _ _ _ _ _ q220 (Oom.V c.dJ) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q228 := Oom.fuse_both _ _ _ _ _ _ q227 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q229 := Oom.fuse_pos _ _ _ _ _ _ q228 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q226
                                                                           have q230 := Oom.fuse_neg _ _ _ _ _ _ q211 rfl rfl rfl false false q229
                                                                           have q231 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q203 (Oom.dot (Int.negSucc 9)
                                                                             (Oom.V c.dJ) Oom.dotZ)))) _ q206 q230
                                                                           have q232 := Oom.fuse_cancel _ _ _ _ _ _ q2 q3 (Int.ofNat 10000000000000000000) (Int.negSucc 9999999999999999999) rfl
                                                                           have q233 := Oom.fuse_cancel _ _ _ _ _ _ q232 q203 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q234 := Oom.fuse_both _ _ _ _ _ _ q233 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q235 := Oom.fuse_pos _ _ _ _ _ _ q234 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q231)
                                                                           have q236 := Oom.fuse_left _ _ _ _ _ _ q198 q203 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q237 := Oom.fuse_cancel _ _ _ _ _ _ q236 (Oom.V c.dH) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q238 := Oom.fuse_both _ _ _ _ _ _ q237 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q239 := Oom.fuse_neg _ _ _ _ _ _ q238 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q235
                                                                           have q240 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q205 q239)
                                                                           have q241 := Oom.fuse_cancel _ _ _ _ _ _ q232 (Oom.V c.dH) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q242 := Oom.fuse_both _ _ _ _ _ _ q241 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q243 := Oom.fuse_pos _ _ _ _ _ _ q242 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q240
                                                                           have q244 := Oom.fuse_left _ _ _ _ _ _ q198 (Oom.V c.dH) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q245 := Oom.fuse_cancel _ _ _ _ _ _ q244 q195 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q246 := Oom.fuse_both _ _ _ _ _ _ q245 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q247 := Oom.fuse_neg _ _ _ _ _ _ q246 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q243
                                                                           have q248 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q195 (Oom.dot (Int.negSucc 0) (Oom.V c.dH) Oom.dotZ)))) _
                                                                             (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dH))) q247
                                                                           have q249 := Oom.fuse_cancel _ _ _ _ _ _ q232 q195 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q250 := Oom.fuse_both _ _ _ _ _ _ q249 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q251 := Oom.fuse_pos _ _ _ _ _ _ q250 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q248)
                                                                           have q252 := Oom.fuse_neg _ _ _ _ _ _ q201 rfl rfl rfl false false q251
                                                                           have q253 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q197 q252)
                                                                           have q254 := Oom.fuse_pos _ _ _ _ _ _ q155 rfl rfl rfl true _ q193 q253
                                                                           have q255 := Oom.fuse_neg _ _ _ _ _ _ q151 rfl rfl rfl false false q254
                                                                           have q256 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.p ^ 20)) _ (@Eq.refl ℕ 20) (@Eq.refl Bool true)
                                                                           have q257 := Oom.fuse_right _ _ _ _ _ _ q157 q3 (Int.negSucc 19) (Int.ofNat 1) rfl
                                                                           have q258 := Oom.fuse_left _ _ _ _ _ _ q257 q159 (Int.negSucc 19) (Int.negSucc 0) rfl
                                                                           have q259 := Oom.fuse_cancel _ _ _ _ _ _ q258 q147 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           have q260 := Oom.fuse_both _ _ _ _ _ _ q259 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q263 := fun (q261 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q159 (Oom.dot (Int.negSucc 0) q164 Oom.dotZ)))) =>
                                                                             Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (p_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q164 q159 _ _ rfl) q261)
                                                                           have q264 := Oom.fuse_right _ _ _ _ _ _ q11 q3 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q265 := Oom.fuse_left _ _ _ _ _ _ q264 q164 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q266 := Oom.fuse_cancel _ _ _ _ _ _ q265 q159 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           have q267 := Oom.fuse_both _ _ _ _ _ _ q266 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q268 := Oom.fuse_cancel _ _ _ _ _ _ q2 q3 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                           have q269 := Oom.fuse_cancel _ _ _ _ _ _ q268 q164 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q270 := Oom.fuse_both _ _ _ _ _ _ q269 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                           have q271 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q164 (Oom.dot (Int.negSucc 0) q3 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _
                                                                             (@Eq.refl ℕ (2 ^ c.dp)))
                                                                           have q272 := Oom.fuse_pos _ _ _ _ _ _ q270 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q271
                                                                           have q273 := Oom.fuse_neg _ _ _ _ _ _ q267 rfl rfl rfl false false q272
                                                                           have q274 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q263 q273)
                                                                           have q275 := Oom.fuse_cancel _ _ _ _ _ _ q268 q159 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q276 := Oom.fuse_both _ _ _ _ _ _ q275 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                           have q277 := Oom.fuse_pos _ _ _ _ _ _ q276 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q274
                                                                           have q278 := Oom.fuse_neg _ _ _ _ _ _ q260 rfl rfl rfl false false q277
                                                                           have q279 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q147 (Oom.dot (Int.negSucc 19) q159 Oom.dotZ)))) _ q256 q278
                                                                           have q280 := Oom.fuse_right _ _ _ _ _ _ q2 q3 (Int.negSucc 19) (Int.negSucc 19) rfl
                                                                           have q281 := Oom.fuse_cancel _ _ _ _ _ _ q280 q147 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q282 := Oom.fuse_both _ _ _ _ _ _ q281 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                           have q283 := Oom.fuse_pos _ _ _ _ _ _ q182 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q126
                                                                           have q284 := Oom.fuse_pos _ _ _ _ _ _ q282 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q283 (Oom.FM.Forward.toHolds _ _ q279)
                                                                           have q285 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q140 (Oom.dot
                                                                             (Int.negSucc 9999999999999999979) q3 Oom.dotZ)))) _ q284
                                                                           have q286 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q140 (Oom.dot (Int.negSucc 0) (Oom.L c.H) (Oom.dot
                                                                             (Int.ofNat 1) q147 Oom.dotZ))))) (Oom.Miss false q188) _ q146 q255 q285
                                                                           have q287 := Oom.fuse_cancel _ _ _ _ _ _ q2 q3 (Int.ofNat 9999999999999999980) (Int.negSucc 9999999999999999979) rfl
                                                                           have q288 := Oom.fuse_cancel _ _ _ _ _ _ q287 q140 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q289 := Oom.fuse_both _ _ _ _ _ _ q288 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q290 := Oom.fuse_pos _ _ _ _ _ _ q289 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q286)
                                                                           have q291 := Oom.fuse_left _ _ _ _ _ _ q135 q140 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q292 := Oom.fuse_cancel _ _ _ _ _ _ q291 (Oom.L c.q) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q293 := Oom.fuse_both _ _ _ _ _ _ q292 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q294 := Oom.fuse_neg _ _ _ _ _ _ q293 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q290
                                                                           have q295 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q142 q294)
                                                                           have q296 := Oom.fuse_cancel _ _ _ _ _ _ q287 (Oom.L c.q) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q297 := Oom.fuse_both _ _ _ _ _ _ q296 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q298 := Oom.fuse_pos _ _ _ _ _ _ q297 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q295
                                                                           have q299 := Oom.fuse_neg _ _ _ _ _ _ q138 rfl rfl rfl false false q298
                                                                           have q302 := fun (q1 : Nat.le c.q 0) => have q134 := (fun (q132 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 0) (Oom.dot
                                                                             (Int.negSucc 0) (Oom.L c.q) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ q1 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q132) :);
                                                                             have q300 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q134 q299) :); have q301 := (Oom.fuse_pos _ _ _ _ _ _ q6 rfl rfl rfl false _ q131 q300 :);
                                                                             (Oom.Laws.L_zeroRow _ rfl q301 :)
                                                                           exact Nat.lt_of_not_ge q302)⟩)

/-- Each step may inspect one input bit. -/
structure BitOp (c : Scale) where
  ask : c.Saved → c.ReadAt
  act : c.Shelf → c.Saved → c.Saved
  congr (x y u) : x (ask u) = y (ask u) → act x u = act y u

def pureOp (f : c.Saved → c.Saved) : BitOp c :=
  ⟨fun _ => someRead, fun _ => f, by intros; rfl⟩

abbrev Program (c : Scale) := ℕ → BitOp c

def state (p : Program c) (x : c.Shelf) (u : c.Saved) : ℕ → c.Saved
  | 0 => u
  | t + 1 => (p t).act x (state p x u t)

variable {m n : ℕ}

/-- Execute a state update in exactly `n` steps; full non-uniformity in the steps. -/
def Can (n : ℕ) (f : c.Shelf → c.Saved → c.Saved) : Prop :=
  ∃ p : Program c, ∀ x u, state p x u n = f x u

lemma Can.rep (n : ℕ) (f : BitOp c) : Can n (fun x => (f.act x)^[n]) := by
  refine ⟨fun _ => f, fun x u => ?_⟩
  dsimp only
  induction n with
  | zero => rfl
  | succ n ih => rw [state, ih, Function.iterate_succ_apply']

lemma Can.pure (f : c.Saved → c.Saved) : Can 1 (fun _ => f) :=
  rep 1 (pureOp f)

lemma Can.idle (n : ℕ) : Can (c := c) n (fun _ => id) := by
  have h := rep n (pureOp (c := c) id)
  simpa [pureOp] using h

lemma Can.chain {f g : c.Shelf → c.Saved → c.Saved}
    (hf : Can m f) (hg : Can n g) : Can (m + n) (fun x u => g x (f x u)) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  let r := fun t => if t < m then p t else q (t - m)
  refine ⟨r, fun x u => ?_⟩
  dsimp only
  rw [← hq]
  suffices ∀ k, state r x u (m + k) = state q x (f x u) k from this _
  intro k; induction k with
  | zero =>
    rw [state, ← hp, Nat.add_zero]
    suffices ∀ k ≤ m, state r x u k = state p x u k from this _ le_rfl
    intro k; induction k with
    | zero => intro; rfl
    | succ k ih =>
      intro h; rw [state, state, ih (by omega)]
      have : r k = p k := if_pos h
      rw [this]
  | succ k ih =>
    rw [← Nat.add_assoc, state, state, ih]
    have : r (m + k) = q k := by simp [r]
    rw [this]

/-- Can tally a sign, using the `TaskState` part as scratch. -/
def Earn (n : ℕ) (v : c.Shelf → SignType) : Prop :=
  ∃ f, Can n f ∧ ∀ x u, (f x u).2 = u.2 * v x

lemma Earn.one (n : ℕ) : Earn (c := c) n (fun _ => 1) :=
  ⟨_, Can.idle n, by simp⟩

lemma Earn.mul {v w : c.Shelf → SignType} (h : Earn m v) (j : Earn n w) :
    Earn (m + n) (fun x => v x * w x) := by
  obtain ⟨_, f, h⟩ := h; obtain ⟨_, g, j⟩ := j
  exact ⟨_, f.chain g, fun x u => by simp [j, h, mul_assoc]⟩

lemma Earn.prod {ι : Type} (s : Finset ι) {v : ι → c.Shelf → SignType} {b : ι → ℕ}
    (h : ∀ i, Earn (b i) (v i)) :
    Earn (∑ i ∈ s, b i) (fun x => ∏ i ∈ s, v i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using Earn.one (c := c) 0
  | @insert i s hi ih => simpa [hi] using (h i).mul ih

lemma Earn.weaken {v : c.Shelf → SignType} (h : Earn m v) (e : m ≤ n) : Earn n v := by
  simpa [Nat.add_sub_of_le e] using h.mul (Earn.one (n - m))

open Script

def jobStep (p : c.Processor) (j : c.Position) (a : c.Size) : BitOp c where
  ask u := (p.query u.1).elim someRead (fun b => (move j b.1, b.2))
  act x u := (p.run (input j a x) u.1, u.2)
  congr x y u := by
    unfold Processor.run
    cases p.query u.1 <;> simp only [Option.elim_none, Option.elim_some, input]
    · intro; trivial
    · intro e; rw [e]

lemma item (d : c.Dictionary) (j : c.Position) (i : Option (c.Size × c.TaskKey)) :
    Earn (10 * itemSize i * c.q) (fun x => itemSign d x j i) := by
  rcases i with _ | ⟨a, k⟩
  · exact Earn.one _
  let p := d a k
  let n := 8 * (a.val + 1) * c.q
  let op := jobStep p j a
  refine Earn.weaken ⟨_, ((Can.pure (fun u => (p.start, u.2))).chain (Can.rep n op)).chain
    (Can.pure (fun u => (u.1, u.2 * p.finish u.1))), fun x u => ?_⟩ ?_
  · dsimp only
    have h (m) : (op.act x)^[m] (p.start, u.2) =
        ((p.run (input j a x))^[m] p.start, u.2) := by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
        rfl
    rw [h]
    rfl
  · change 1 + (8 * (a.val + 1) * c.q) + 1 ≤ 10 * (a.val + 1) * c.q
    have : 1 ≤ (a.val + 1) * c.q := by (set_option backward.isDefEq.respectTransparency false in
                                        let q2 := a.val + 1
                                        have q3 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                        have q4 := Oom.fuse_left _ _ _ _ _ _ q3 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                        let q5 := Oom.L (q2 * c.q)
                                        have q6 := Oom.fuse_cancel _ _ _ _ _ _ q4 q5 (Int.negSucc 0) (Int.negSucc 0) rfl
                                        have q7 := Oom.fuse_both _ _ _ _ _ _ q6 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                        have q8 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                        have q9 := Oom.fuse_cancel _ _ _ _ _ _ q8 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                                        have q10 := Oom.fuse_both _ _ _ _ _ _ q9 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                        have q11 := Oom.fuse_pos _ _ _ _ _ _ q10 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 1 rfl 0 rfl))
                                        have q12 := Oom.fuse_neg _ _ _ _ _ _ q7 rfl rfl rfl true true q11
                                        have q13 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 9999999999999999980)
                                        let q14 := Oom.V c.dp
                                        have q15 := Oom.fuse_right _ _ _ _ _ _ q13 q14 (Int.negSucc 9999999999999999979) (Int.negSucc 0) rfl
                                        have q16 := Oom.fuse_cancel _ _ _ _ _ _ q15 q5 (Int.negSucc 0) (Int.ofNat 1) rfl
                                        have q17 := Oom.fuse_both _ _ _ _ _ _ q16 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                        let q19 := Oom.V (shield 1000000000000000000 * c.S)
                                        have q21 := fun (q18 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q14 (Oom.dot (Int.negSucc 0) q19 Oom.dotZ)))) => Oom.Laws.V_le _ _ (dp_lower c) (@Oom.Order.restore _ _ _ _
                                          (@Oom.Order.step _ _ q19 q14 _ _ rfl) q18)
                                        have q22 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                                        have q23 := Oom.fuse_left _ _ _ _ _ _ q22 (Oom.V c.S) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                        have q24 := Oom.fuse_cancel _ _ _ _ _ _ q23 q19 (Int.ofNat 1) (Int.ofNat 1) rfl
                                        have q25 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                        have q26 := Oom.fuse_both _ _ _ _ _ _ q24 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                          (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q25
                                        let q28 := Oom.V (shield 1000000000000000000 * c.dS)
                                        have q30 := fun (q27 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.S) (Oom.dot (Int.negSucc 0) q28 Oom.dotZ)))) => Oom.Laws.V_le _ _ (S_lower c)
                                          (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q28 _ _ _ rfl) q27)
                                        let q32 := Oom.V (shield 1000000000000000000 * c.R)
                                        have q34 := fun (q31 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) q32 Oom.dotZ)))) => Oom.Laws.V_le _ _ (dS_lower c)
                                          (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q32 _ _ _ rfl) q31)
                                        let q36 := Oom.V (shield 1000000000000000000 * c.R0)
                                        have q38 := fun (q35 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) q36 Oom.dotZ)))) => Oom.Laws.V_le _ _ (R_lower c)
                                          (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q36 _ _ _ rfl) q35)
                                        have q39 := Oom.fuse_cancel _ _ _ _ _ _ q8 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                        have q40 := Oom.fuse_both _ _ _ _ _ _ q39 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                        let q42 := Oom.V (shield 1000000000000000000 * c.M)
                                        have q44 := fun (q41 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) q42 Oom.dotZ)))) => Oom.Laws.V_le _ _ (R0_lower c)
                                          (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q42 _ _ _ rfl) q41)
                                        have q45 := Oom.fuse_cancel _ _ _ _ _ _ q8 (Oom.V c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
                                        have q46 := Oom.fuse_both _ _ _ _ _ _ q45 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                        have q49 := fun (q47 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.M) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _
                                          (M_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q47)
                                        have q50 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                                        have q51 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q50)
                                        have q52 := Oom.fuse_cancel _ _ _ _ _ _ q8 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                        have q53 := Oom.fuse_both _ _ _ _ _ _ q52 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                        have q54 := Oom.fuse_pos _ _ _ _ _ _ q53 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q51
                                        have q55 := Oom.fuse_left _ _ _ _ _ _ q3 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                        have q56 := Oom.fuse_cancel _ _ _ _ _ _ q55 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                                        have q57 := Oom.fuse_both _ _ _ _ _ _ q56 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
                                        have q58 := Oom.fuse_neg _ _ _ _ _ _ q57 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q54
                                        have q59 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q49 q58)
                                        have q60 := Oom.fuse_pos _ _ _ _ _ _ q46 rfl rfl rfl true _ Oom.miss_zero q59
                                        have q61 := Oom.fuse_left _ _ _ _ _ _ q22 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                        have q62 := Oom.fuse_cancel _ _ _ _ _ _ q61 q42 (Int.ofNat 1) (Int.ofNat 1) rfl
                                        have q63 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000)
                                        have q64 := Oom.fuse_both _ _ _ _ _ _ q62 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) q63
                                        have q65 := Oom.fuse_neg _ _ _ _ _ _ q64 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q60
                                        have q66 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q42 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.M) Oom.dotZ)))) _
                                          (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q65
                                        have q67 := Oom.fuse_cancel _ _ _ _ _ _ q8 q42 (Int.negSucc 0) (Int.ofNat 1) rfl
                                        have q68 := Oom.fuse_both _ _ _ _ _ _ q67 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                        have q69 := Oom.fuse_pos _ _ _ _ _ _ q68 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q66)
                                        have q70 := Oom.fuse_left _ _ _ _ _ _ q3 q42 (Int.negSucc 0) (Int.negSucc 0) rfl
                                        have q71 := Oom.fuse_cancel _ _ _ _ _ _ q70 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                        have q72 := Oom.fuse_both _ _ _ _ _ _ q71 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q63
                                        have q73 := Oom.fuse_neg _ _ _ _ _ _ q72 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q69
                                        have q74 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q44 q73)
                                        have q75 := Oom.fuse_pos _ _ _ _ _ _ q40 rfl rfl rfl true _ Oom.miss_zero q74
                                        have q76 := Oom.fuse_left _ _ _ _ _ _ q22 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                        have q77 := Oom.fuse_cancel _ _ _ _ _ _ q76 q36 (Int.ofNat 1) (Int.ofNat 1) rfl
                                        have q78 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                        have q79 := Oom.fuse_both _ _ _ _ _ _ q77 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q78
                                        have q80 := Oom.fuse_neg _ _ _ _ _ _ q79 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q75
                                        have q81 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q36 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R0) Oom.dotZ)))) _
                                          (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q80
                                        have q82 := Oom.fuse_cancel _ _ _ _ _ _ q8 q36 (Int.negSucc 0) (Int.ofNat 1) rfl
                                        have q83 := Oom.fuse_both _ _ _ _ _ _ q82 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                          (Int.ofNat 0) rfl
                                        have q84 := Oom.fuse_pos _ _ _ _ _ _ q83 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q81)
                                        have q85 := Oom.fuse_left _ _ _ _ _ _ q3 q36 (Int.negSucc 0) (Int.negSucc 0) rfl
                                        have q86 := Oom.fuse_cancel _ _ _ _ _ _ q85 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) rfl
                                        have q87 := Oom.fuse_both _ _ _ _ _ _ q86 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                          (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q78
                                        have q88 := Oom.fuse_neg _ _ _ _ _ _ q87 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q84
                                        have q89 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q38 q88)
                                        have q90 := Oom.fuse_cancel _ _ _ _ _ _ q8 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
                                        have q91 := Oom.fuse_both _ _ _ _ _ _ q90 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                          (Int.ofNat 0) rfl
                                        have q92 := Oom.fuse_pos _ _ _ _ _ _ q91 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q89
                                        have q93 := Oom.fuse_left _ _ _ _ _ _ q22 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                        have q94 := Oom.fuse_cancel _ _ _ _ _ _ q93 q32 (Int.ofNat 1) (Int.ofNat 1) rfl
                                        have q95 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                        have q96 := Oom.fuse_both _ _ _ _ _ _ q94 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                          (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q95
                                        have q97 := Oom.fuse_neg _ _ _ _ _ _ q96 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q92
                                        have q98 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q32 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R) Oom.dotZ)))) _
                                          (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q97
                                        have q99 := Oom.fuse_cancel _ _ _ _ _ _ q8 q32 (Int.negSucc 0) (Int.ofNat 1) rfl
                                        have q100 := Oom.fuse_both _ _ _ _ _ _ q99 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                          (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                        have q101 := Oom.fuse_pos _ _ _ _ _ _ q100 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q98)
                                        have q102 := Oom.fuse_left _ _ _ _ _ _ q3 q32 (Int.negSucc 0) (Int.negSucc 0) rfl
                                        have q103 := Oom.fuse_cancel _ _ _ _ _ _ q102 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) rfl
                                        have q104 := Oom.fuse_both _ _ _ _ _ _ q103 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                          (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q95
                                        have q105 := Oom.fuse_neg _ _ _ _ _ _ q104 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q101
                                        have q106 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q34 q105)
                                        have q107 := Oom.fuse_cancel _ _ _ _ _ _ q8 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                                        have q108 := Oom.fuse_both _ _ _ _ _ _ q107 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                          (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                        have q109 := Oom.fuse_pos _ _ _ _ _ _ q108 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q106
                                        have q110 := Oom.fuse_left _ _ _ _ _ _ q22 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                        have q111 := Oom.fuse_cancel _ _ _ _ _ _ q110 q28 (Int.ofNat 1) (Int.ofNat 1) rfl
                                        have q112 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                        have q113 := Oom.fuse_both _ _ _ _ _ _ q111 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                          (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q112
                                        have q114 := Oom.fuse_neg _ _ _ _ _ _ q113 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q109
                                        have q115 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q28 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dS) Oom.dotZ)))) _
                                          (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q114
                                        have q116 := Oom.fuse_cancel _ _ _ _ _ _ q8 q28 (Int.negSucc 0) (Int.ofNat 1) rfl
                                        have q117 := Oom.fuse_both _ _ _ _ _ _ q116 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                          (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                        have q118 := Oom.fuse_pos _ _ _ _ _ _ q117 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q115)
                                        have q119 := Oom.fuse_left _ _ _ _ _ _ q3 q28 (Int.negSucc 0) (Int.negSucc 0) rfl
                                        have q120 := Oom.fuse_cancel _ _ _ _ _ _ q119 (Oom.V c.S) (Int.ofNat 1) (Int.ofNat 1) rfl
                                        have q121 := Oom.fuse_both _ _ _ _ _ _ q120 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                          (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q112
                                        have q122 := Oom.fuse_neg _ _ _ _ _ _ q121 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q118
                                        have q123 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q30 q122)
                                        have q124 := Oom.fuse_cancel _ _ _ _ _ _ q8 (Oom.V c.S) (Int.negSucc 0) (Int.ofNat 1) rfl
                                        have q125 := Oom.fuse_both _ _ _ _ _ _ q124 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                          (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                        have q126 := Oom.fuse_pos _ _ _ _ _ _ q125 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q123
                                        have q127 := Oom.fuse_neg _ _ _ _ _ _ q26 rfl rfl rfl false false q126
                                        have q128 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q19 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.S) Oom.dotZ)))) _
                                          (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q127
                                        have q129 := Oom.fuse_cancel _ _ _ _ _ _ q8 q19 (Int.negSucc 0) (Int.ofNat 1) rfl
                                        have q130 := Oom.fuse_both _ _ _ _ _ _ q129 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                          (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                        have q131 := Oom.fuse_pos _ _ _ _ _ _ q130 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q128)
                                        have q132 := Oom.fuse_left _ _ _ _ _ _ q3 q19 (Int.negSucc 0) (Int.negSucc 0) rfl
                                        have q133 := Oom.fuse_cancel _ _ _ _ _ _ q132 q14 (Int.ofNat 1) (Int.ofNat 1) rfl
                                        have q134 := Oom.fuse_both _ _ _ _ _ _ q133 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                          (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q25
                                        have q135 := Oom.fuse_neg _ _ _ _ _ _ q134 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q131
                                        have q136 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q21 q135)
                                        have q137 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                        have q138 := Oom.fuse_cancel _ _ _ _ _ _ q137 q14 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                        have q139 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                        have q140 := Oom.fuse_both _ _ _ _ _ _ q138 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                          (Int.negSucc 0) q139
                                        have q141 := Oom.fuse_pos _ _ _ _ _ _ q140 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q136
                                        let q143 := Oom.L c.q
                                        let q144 := Oom.L q2
                                        let q145 := Oom.dot (Int.negSucc 0) q144 Oom.dotZ
                                        have q149 := fun (q142 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q5 (Oom.dot (Int.negSucc 0) q143 q145)))) (q146 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q145))
                                          (q147 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q143 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q5 _ _ _
                                          (@Oom.Order.step _ _ q144 q143 _ q145 rfl) rfl) q142) q146 q147
                                        have q150 := Oom.fuse_right _ _ _ _ _ _ q3 q14 (Int.negSucc 9999999999999999979) (Int.ofNat 9999999999999999980) rfl
                                        have q151 := Oom.fuse_left _ _ _ _ _ _ q150 q144 (Int.negSucc 0) (Int.negSucc 0) rfl
                                        have q152 := Oom.fuse_left _ _ _ _ _ _ q151 q143 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                        have q153 := Oom.fuse_cancel _ _ _ _ _ _ q152 q5 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                        have q154 := Oom.fuse_both _ _ _ _ _ _ q153 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                        have q155 := Oom.fuse_cancel _ _ _ _ _ _ q8 q14 (Int.ofNat 9999999999999999980) (Int.negSucc 9999999999999999979) rfl
                                        have q156 := Oom.fuse_left _ _ _ _ _ _ q155 q144 (Int.negSucc 0) (Int.negSucc 0) rfl
                                        have q157 := Oom.fuse_cancel _ _ _ _ _ _ q156 q143 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                        have q158 := Oom.fuse_both _ _ _ _ _ _ q157 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                        have q159 := And.right (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q2))
                                        have q160 := Oom.fuse_left _ _ _ _ _ _ q3 (Oom.L 1) (Int.negSucc 0) (Int.negSucc 0) rfl
                                        have q161 := Oom.fuse_cancel _ _ _ _ _ _ q160 q144 (Int.ofNat 1) (Int.ofNat 1) rfl
                                        have q162 := Oom.fuse_both _ _ _ _ _ _ q161 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                        have q163 := Oom.fuse_cancel _ _ _ _ _ _ q8 (Oom.L 1) (Int.negSucc 0) (Int.ofNat 1) rfl
                                        have q164 := Oom.fuse_both _ _ _ _ _ _ q163 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                        have q165 := Oom.fuse_pos _ _ _ _ _ _ q164 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 1 rfl 0 (@Eq.refl Bool true)))
                                        have q166 := Oom.fuse_neg _ _ _ _ _ _ q162 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q165
                                        have q167 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q144 (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)))) _ q159 q166
                                        have q168 := Oom.fuse_cancel _ _ _ _ _ _ q8 q144 (Int.negSucc 0) (Int.ofNat 1) rfl
                                        have q169 := Oom.fuse_both _ _ _ _ _ _ q168 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                        have q170 := Oom.fuse_pos _ _ _ _ _ _ q169 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q167)
                                        let q172 := Oom.L (c.H / c.p ^ 20)
                                        have q174 := fun (q171 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q143 (Oom.dot (Int.negSucc 0) q172 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _
                                          (q_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q172 q143 _ _ rfl) q171)
                                        have q175 := Oom.binary_num _ _ (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true)
                                        have q176 := Oom.binary_eq _ _ (H_eq c) (Binary.pow c.dH q175)
                                        have q177 := Oom.binary_eq _ _ (p_eq c) (Binary.pow c.dp q175)
                                        have q178 := Oom.Laws.L_div_exact _ _ _ rfl q176 (Binary.pow 20 q177)
                                        let q179 := Oom.L (c.p ^ 20)
                                        have q180 := Oom.fuse_left _ _ _ _ _ _ q150 q179 (Int.ofNat 1) (Int.ofNat 1) rfl
                                        have q181 := Oom.fuse_left _ _ _ _ _ _ q180 (Oom.L c.H) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                        have q182 := Oom.fuse_cancel _ _ _ _ _ _ q181 q172 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                        have q183 := Oom.fuse_both _ _ _ _ _ _ q182 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                        have q184 := Oom.fuse_both _ _ _ _ _ _ q8 q14 (Int.ofNat 9999999999999999980) (Int.negSucc 9999999999999999999) (Int.negSucc 19) rfl
                                        have q185 := Oom.fuse_left _ _ _ _ _ _ q184 q179 (Int.ofNat 1) (Int.ofNat 1) rfl
                                        have q186 := Oom.fuse_cancel _ _ _ _ _ _ q185 (Oom.L c.H) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                        have q187 := Oom.fuse_both _ _ _ _ _ _ q186 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                        have q188 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.p ^ 20)) _ (@Eq.refl ℕ 20) (@Eq.refl Bool true)
                                        have q189 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 20)
                                        have q190 := Oom.fuse_right _ _ _ _ _ _ q189 q14 (Int.ofNat 20) (Int.negSucc 0) rfl
                                        let q191 := Oom.L c.p
                                        have q192 := Oom.fuse_left _ _ _ _ _ _ q190 q191 (Int.ofNat 20) (Int.ofNat 1) rfl
                                        have q193 := Oom.fuse_cancel _ _ _ _ _ _ q192 q179 (Int.negSucc 0) (Int.negSucc 0) rfl
                                        have q194 := Oom.fuse_both _ _ _ _ _ _ q193 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                        have q195 := Oom.fuse_right _ _ _ _ _ _ q3 q14 (Int.ofNat 1) (Int.negSucc 0) rfl
                                        let q196 := Oom.L (2 ^ c.dp)
                                        have q197 := Oom.fuse_left _ _ _ _ _ _ q195 q196 (Int.ofNat 1) (Int.ofNat 1) rfl
                                        have q198 := Oom.fuse_cancel _ _ _ _ _ _ q197 q191 (Int.negSucc 0) (Int.negSucc 0) rfl
                                        have q199 := Oom.fuse_both _ _ _ _ _ _ q198 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                        have q200 := Oom.fuse_cancel _ _ _ _ _ _ q8 q14 (Int.negSucc 0) (Int.ofNat 1) rfl
                                        have q201 := Oom.fuse_cancel _ _ _ _ _ _ q200 q196 (Int.ofNat 1) (Int.negSucc 0) rfl
                                        have q202 := Oom.fuse_both _ _ _ _ _ _ q201 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                        have q203 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q196 (Oom.dot (Int.ofNat 1) q14 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dp)))
                                        have q204 := Oom.fuse_pos _ _ _ _ _ _ q202 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q203
                                        have q205 := Oom.fuse_neg _ _ _ _ _ _ q199 rfl rfl rfl false false q204
                                        have q206 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q191 (Oom.dot (Int.ofNat 1) q196 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                                          (p_eq c))) q205
                                        have q207 := Oom.fuse_cancel _ _ _ _ _ _ q200 q191 (Int.ofNat 1) (Int.negSucc 0) rfl
                                        have q208 := Oom.fuse_both _ _ _ _ _ _ q207 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                        have q209 := Oom.fuse_pos _ _ _ _ _ _ q208 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q206)
                                        have q210 := Oom.fuse_neg _ _ _ _ _ _ q194 rfl rfl rfl false false q209
                                        have q211 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 20) (Int.ofNat 20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                        have q212 := Oom.fuse_cancel _ _ _ _ _ _ q211 q14 (Int.negSucc 19) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                        have q213 := @Eq.refl ℤ (Int.negSucc 20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                        have q214 := Oom.fuse_both _ _ _ _ _ _ q212 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                          (Int.negSucc 0) q213
                                        have q215 := Oom.fuse_pos _ _ _ _ _ _ q214 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q136
                                        have q216 := Oom.fuse_right _ _ _ _ _ _ q3 q14 (Int.ofNat 20) (Int.negSucc 19) rfl
                                        have q217 := Oom.fuse_cancel _ _ _ _ _ _ q216 q179 (Int.negSucc 0) (Int.negSucc 0) rfl
                                        have q218 := Oom.fuse_both _ _ _ _ _ _ q217 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                        have q219 := Oom.fuse_neg _ _ _ _ _ _ q218 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q215
                                        let q220 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q179 Oom.dotZ)
                                        have q221 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q179 (Oom.dot (Int.ofNat 20) q191 Oom.dotZ)))) (Oom.Miss false q220) _ q188 q210 q219
                                        have q222 := Oom.fuse_cancel _ _ _ _ _ _ q8 q14 (Int.negSucc 19) (Int.ofNat 20) rfl
                                        have q223 := Oom.fuse_cancel _ _ _ _ _ _ q222 q179 (Int.ofNat 1) (Int.negSucc 0) rfl
                                        have q224 := Oom.fuse_both _ _ _ _ _ _ q223 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                        have q225 := Oom.fuse_pos _ _ _ _ _ _ q224 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q221)
                                        let q227 := Oom.L (2 ^ c.dH)
                                        have q229 := fun (q226 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.H) (Oom.dot (Int.negSucc 0) q227 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                                          (Oom.eq_bwd _ _ (H_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q227 _ _ _ rfl) q226)
                                        have q230 := Oom.fuse_right _ _ _ _ _ _ q3 q14 (Int.negSucc 9999999999999999999) (Int.ofNat 10000000000000000000) rfl
                                        have q231 := Oom.fuse_left _ _ _ _ _ _ q230 q227 (Int.negSucc 0) (Int.negSucc 0) rfl
                                        have q232 := Oom.fuse_cancel _ _ _ _ _ _ q231 (Oom.L c.H) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                        have q233 := Oom.fuse_both _ _ _ _ _ _ q232 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                        let q235 := Oom.V (10 * c.dJ)
                                        have q237 := fun (q234 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dH) (Oom.dot (Int.negSucc 0) q235 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Oom.eq_le _ _
                                          (Oom.eq_bwd _ _ (dH_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q235 _ _ _ rfl) q234)
                                        have q238 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ (10 * c.dJ)) _ (@Eq.refl ℕ 10)
                                        have q239 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 10)
                                        have q240 := Oom.fuse_right _ _ _ _ _ _ q239 q14 (Int.negSucc 9999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                        have q241 := Oom.fuse_left _ _ _ _ _ _ q240 (Oom.V c.dJ) (Int.negSucc 9) (Int.negSucc 0) rfl
                                        have q242 := Oom.fuse_cancel _ _ _ _ _ _ q241 q235 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                        have q243 := Oom.fuse_both _ _ _ _ _ _ q242 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                        let q245 := Oom.V (shield 1000000000000000000 * c.dp)
                                        have q247 := fun (q244 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dJ) (Oom.dot (Int.negSucc 0) q245 Oom.dotZ)))) => Oom.Laws.V_le _ _ (dJ_lower c)
                                          (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q245 _ _ _ rfl) q244)
                                        have q248 := Oom.fuse_right _ _ _ _ _ _ q3 q14 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                        have q249 := Oom.fuse_left _ _ _ _ _ _ q248 q245 (Int.negSucc 0) (Int.negSucc 0) rfl
                                        have q250 := Oom.fuse_cancel _ _ _ _ _ _ q249 (Oom.V c.dJ) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                        have q251 := Oom.fuse_both _ _ _ _ _ _ q250 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                        have q252 := Oom.fuse_cancel _ _ _ _ _ _ q8 q14 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                        have q253 := Oom.fuse_cancel _ _ _ _ _ _ q252 q245 (Int.negSucc 0) (Int.ofNat 1) rfl
                                        have q254 := Oom.fuse_both _ _ _ _ _ _ q253 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                        have q255 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q245 (Oom.dot (Int.negSucc 999999999999999999) q14 Oom.dotZ)))
                                          (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                        have q256 := Oom.fuse_pos _ _ _ _ _ _ q254 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q255
                                        have q257 := Oom.fuse_neg _ _ _ _ _ _ q251 rfl rfl rfl false false q256
                                        have q258 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q247 q257)
                                        have q259 := Oom.fuse_cancel _ _ _ _ _ _ q252 (Oom.V c.dJ) (Int.negSucc 0) (Int.ofNat 1) rfl
                                        have q260 := Oom.fuse_both _ _ _ _ _ _ q259 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                        have q261 := Oom.fuse_pos _ _ _ _ _ _ q260 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q258
                                        have q262 := Oom.fuse_neg _ _ _ _ _ _ q243 rfl rfl rfl false false q261
                                        have q263 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q235 (Oom.dot (Int.negSucc 9) (Oom.V c.dJ) Oom.dotZ)))) _ q238 q262
                                        have q264 := Oom.fuse_cancel _ _ _ _ _ _ q8 q14 (Int.ofNat 10000000000000000000) (Int.negSucc 9999999999999999999) rfl
                                        have q265 := Oom.fuse_cancel _ _ _ _ _ _ q264 q235 (Int.negSucc 0) (Int.ofNat 1) rfl
                                        have q266 := Oom.fuse_both _ _ _ _ _ _ q265 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                        have q267 := Oom.fuse_pos _ _ _ _ _ _ q266 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q263)
                                        have q268 := Oom.fuse_left _ _ _ _ _ _ q230 q235 (Int.negSucc 0) (Int.negSucc 0) rfl
                                        have q269 := Oom.fuse_cancel _ _ _ _ _ _ q268 (Oom.V c.dH) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                        have q270 := Oom.fuse_both _ _ _ _ _ _ q269 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                        have q271 := Oom.fuse_neg _ _ _ _ _ _ q270 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q267
                                        have q272 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q237 q271)
                                        have q273 := Oom.fuse_cancel _ _ _ _ _ _ q264 (Oom.V c.dH) (Int.negSucc 0) (Int.ofNat 1) rfl
                                        have q274 := Oom.fuse_both _ _ _ _ _ _ q273 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                        have q275 := Oom.fuse_pos _ _ _ _ _ _ q274 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q272
                                        have q276 := Oom.fuse_left _ _ _ _ _ _ q230 (Oom.V c.dH) (Int.negSucc 0) (Int.negSucc 0) rfl
                                        have q277 := Oom.fuse_cancel _ _ _ _ _ _ q276 q227 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                        have q278 := Oom.fuse_both _ _ _ _ _ _ q277 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                        have q279 := Oom.fuse_neg _ _ _ _ _ _ q278 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q275
                                        have q280 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q227 (Oom.dot (Int.negSucc 0) (Oom.V c.dH) Oom.dotZ)))) _ (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ
                                          (2 ^ c.dH))) q279
                                        have q281 := Oom.fuse_cancel _ _ _ _ _ _ q264 q227 (Int.negSucc 0) (Int.ofNat 1) rfl
                                        have q282 := Oom.fuse_both _ _ _ _ _ _ q281 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                        have q283 := Oom.fuse_pos _ _ _ _ _ _ q282 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q280)
                                        have q284 := Oom.fuse_neg _ _ _ _ _ _ q233 rfl rfl rfl false false q283
                                        have q285 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q229 q284)
                                        have q286 := Oom.fuse_pos _ _ _ _ _ _ q187 rfl rfl rfl true _ q225 q285
                                        have q287 := Oom.fuse_neg _ _ _ _ _ _ q183 rfl rfl rfl false false q286
                                        have q288 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.p ^ 20)) _ (@Eq.refl ℕ 20) (@Eq.refl Bool true)
                                        have q289 := Oom.fuse_right _ _ _ _ _ _ q189 q14 (Int.negSucc 19) (Int.ofNat 1) rfl
                                        have q290 := Oom.fuse_left _ _ _ _ _ _ q289 q191 (Int.negSucc 19) (Int.negSucc 0) rfl
                                        have q291 := Oom.fuse_cancel _ _ _ _ _ _ q290 q179 (Int.ofNat 1) (Int.ofNat 1) rfl
                                        have q292 := Oom.fuse_both _ _ _ _ _ _ q291 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                        have q295 := fun (q293 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q191 (Oom.dot (Int.negSucc 0) q196 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _
                                          (p_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q196 q191 _ _ rfl) q293)
                                        have q296 := Oom.fuse_right _ _ _ _ _ _ q3 q14 (Int.negSucc 0) (Int.ofNat 1) rfl
                                        have q297 := Oom.fuse_left _ _ _ _ _ _ q296 q196 (Int.negSucc 0) (Int.negSucc 0) rfl
                                        have q298 := Oom.fuse_cancel _ _ _ _ _ _ q297 q191 (Int.ofNat 1) (Int.ofNat 1) rfl
                                        have q299 := Oom.fuse_both _ _ _ _ _ _ q298 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                        have q300 := Oom.fuse_cancel _ _ _ _ _ _ q8 q14 (Int.ofNat 1) (Int.negSucc 0) rfl
                                        have q301 := Oom.fuse_cancel _ _ _ _ _ _ q300 q196 (Int.negSucc 0) (Int.ofNat 1) rfl
                                        have q302 := Oom.fuse_both _ _ _ _ _ _ q301 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                        have q303 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q196 (Oom.dot (Int.negSucc 0) q14 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dp)))
                                        have q304 := Oom.fuse_pos _ _ _ _ _ _ q302 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q303
                                        have q305 := Oom.fuse_neg _ _ _ _ _ _ q299 rfl rfl rfl false false q304
                                        have q306 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q295 q305)
                                        have q307 := Oom.fuse_cancel _ _ _ _ _ _ q300 q191 (Int.negSucc 0) (Int.ofNat 1) rfl
                                        have q308 := Oom.fuse_both _ _ _ _ _ _ q307 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                        have q309 := Oom.fuse_pos _ _ _ _ _ _ q308 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q306
                                        have q310 := Oom.fuse_neg _ _ _ _ _ _ q292 rfl rfl rfl false false q309
                                        have q311 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q179 (Oom.dot (Int.negSucc 19) q191 Oom.dotZ)))) _ q288 q310
                                        have q312 := Oom.fuse_right _ _ _ _ _ _ q8 q14 (Int.negSucc 19) (Int.negSucc 19) rfl
                                        have q313 := Oom.fuse_cancel _ _ _ _ _ _ q312 q179 (Int.negSucc 0) (Int.ofNat 1) rfl
                                        have q314 := Oom.fuse_both _ _ _ _ _ _ q313 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                        have q315 := Oom.fuse_pos _ _ _ _ _ _ q214 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q136
                                        have q316 := Oom.fuse_pos _ _ _ _ _ _ q314 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q315 (Oom.FM.Forward.toHolds _ _ q311)
                                        have q317 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q172 (Oom.dot (Int.negSucc 9999999999999999979) q14 Oom.dotZ)))) _ q316
                                        have q318 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q172 (Oom.dot (Int.negSucc 0) (Oom.L c.H) (Oom.dot (Int.ofNat 1) q179 Oom.dotZ)))))
                                          (Oom.Miss false q220) _ q178 q287 q317
                                        have q319 := Oom.fuse_cancel _ _ _ _ _ _ q155 q172 (Int.negSucc 0) (Int.ofNat 1) rfl
                                        have q320 := Oom.fuse_both _ _ _ _ _ _ q319 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                        have q321 := Oom.fuse_pos _ _ _ _ _ _ q320 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q318)
                                        have q322 := Oom.fuse_left _ _ _ _ _ _ q150 q172 (Int.negSucc 0) (Int.negSucc 0) rfl
                                        have q323 := Oom.fuse_cancel _ _ _ _ _ _ q322 q143 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                        have q324 := Oom.fuse_both _ _ _ _ _ _ q323 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                        have q325 := Oom.fuse_neg _ _ _ _ _ _ q324 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q321
                                        have q326 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q174 q325)
                                        have q327 := Oom.fuse_pos _ _ _ _ _ _ q158 rfl rfl rfl true _ q170 q326
                                        have q328 := Oom.fuse_neg _ _ _ _ _ _ q154 rfl rfl rfl false false q327
                                        have q329 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9999999999999999980)
                                          (Int.ofNat 9999999999999999980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                        have q330 := Oom.fuse_cancel _ _ _ _ _ _ q329 q14 (Int.negSucc 9999999999999999979) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                        have q331 := @Eq.refl ℤ (Int.negSucc 9999999999999999980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                        have q332 := Oom.fuse_both _ _ _ _ _ _ q330 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                          (Int.negSucc 0) q331
                                        have q333 := Oom.fuse_pos _ _ _ _ _ _ q332 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q136
                                        have q334 := Oom.fuse_right _ _ _ _ _ _ q8 q14 (Int.negSucc 9999999999999999979) (Int.negSucc 9999999999999999979) rfl
                                        have q335 := Oom.fuse_cancel _ _ _ _ _ _ q334 q143 (Int.negSucc 0) (Int.ofNat 1) rfl
                                        have q336 := Oom.fuse_both _ _ _ _ _ _ q335 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                        have q337 := Oom.fuse_pos _ _ _ _ _ _ q336 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q333 q326
                                        let q338 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q5 (Oom.dot (Int.negSucc 9999999999999999979) q14 Oom.dotZ))
                                        have q339 := Oom.FM.Forward.constImp (Oom.Miss false q338) _ q337
                                        have q340 := Oom.FM.Forward.lift3 _ _ _ _ q149 q328 (@Oom.FM.Forward.constImp _ _ (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ q145 _ _ q168 _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0)))
                                          (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q167))) q339
                                        have q341 := Oom.fuse_pos _ _ _ _ _ _ q17 rfl rfl rfl true _ q141 (Oom.FM.Forward.toHolds _ _ q340)
                                        have q343 := fun (q1 : Nat.lt (q2 * c.q) 1) => Oom.FM.Forward.lift1 (Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q5 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ (And.left
                                          (Oom.Laws.L_ltRow _ _ q1)) q12 q341
                                        exact Nat.le_of_not_gt q343)
    rw [mul_assoc, mul_assoc]
    omega

lemma script {s : c.Script} (h : s.fits) (d : c.Dictionary) :
    Earn (10 * c.bankLen * c.q) (s.value d) :=
  Earn.weaken (Earn.prod univ (fun j => item d j (s j))) <| by
    rw [← sum_mul, ← mul_sum]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)

def clean : c.Saved := (fun _ => false, 1)

/-- Every fitting script can be executed in the allotted time. -/
lemma findProgram (d : c.Dictionary) (hn : 10 * c.bankLen * c.q ≤ n) :
    ∃ b : c.Script → Program c, ∀ s, fits s → ∀ x, (state (b s) x clean n).2 = s.value d x := by
  suffices ∀ s : c.Script, ∃ p : Program c,
      fits s → ∀ x, (state p x clean n).2 = s.value d x from Classical.skolem.mp this
  intro s
  by_cases h : s.fits
  · obtain ⟨f, ⟨p, e⟩, h⟩ := (script h d).weaken hn
    refine ⟨p, fun _ x => ?_⟩
    rw [e, h]; exact one_mul _
  · exact ⟨fun _ => pureOp id, fun e => (h e).elim⟩

end OAI.NumberTheory.HeckeWeil.Flats.Scale.Micro
