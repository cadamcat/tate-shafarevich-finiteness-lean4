-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.HeckeWeil.Flats.Diag.Net
public import OAI.NumberTheory.HeckeWeil.Flats.Diag.Slide

/-!
# Compile SIMD to prepared graph
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Diag

open Scale
open scoped Classical

/-- Input scene (external, exponent index and per-lane guesses). -/
abbrev Scene (c : Scale) (G : Type) :=
  c.Exterior × c.GraphIndex × (c.Lane → G → Bool)

/-- Signal domain. -/
abbrev View (c : Scale) (G : Type) := Scene c G × c.Lane

/-- Input bits: exterior rows, ID, exponent index, guesses. -/
abbrev Feed (c : Scale) (R G : Type) :=
  R ⊕ Fin c.dH ⊕ Pin c.GraphIndex ⊕ G

variable {c : Scale} {R G : Type}
  (u : c.Unlane) (e : c.Outer ↪ R × c.Slice)

/-- Exterior bits. -/
def outside (s : View c G) (r : R) : Bool := pick e u s.1.1 r s.2

/-- Exponent index. -/
def phase (s : View c G) : c.GraphIndex := s.1.2.1

/-- Guesses. -/
def advice (s : View c G) : G → Bool := s.1.2.2 s.2

/-- Input bits. -/
def feed : Feed c R G → View c G → Bool
  | .inl r, s => outside u e s r
  | .inr (.inl i), s => zbit (s.2 i)
  | .inr (.inr (.inl p)), s => send (phase s) p
  | .inr (.inr (.inr g)), s => advice s g

/-- Starting deck for SIMD computation. -/
def start (G : Type) : Deck (View c G) :=
  ⟨Set.range (feed u e), slideMoves _ _⟩

lemma outside_free : Cost (start u e G) (outside u e) 0 :=
  Makes.sub (by rintro _ ⟨⟨r, _⟩, rfl⟩; exact ⟨.inl r, rfl⟩)

lemma phase_free : Cost (start u e G) phase 0 :=
  Makes.sub (by rintro _ ⟨p, rfl⟩; exact ⟨.inr (.inr (.inl p)), rfl⟩)

lemma advice_free : Cost (start u e G) advice 0 :=
  Makes.sub (by rintro _ ⟨⟨g, _⟩, rfl⟩; exact ⟨.inr (.inr (.inr g)), rfl⟩)

instance : Slides (start u e G) where
  moves := Set.Subset.refl _
  pid_cost := Makes.sub (by
    rintro _ ⟨i, rfl⟩
    change Fin (Nat.clog 2 c.H) at i
    let j : Fin c.dH := ⟨i, by (set_option backward.isDefEq.respectTransparency false in
                                have q2 := Oom.Laws.L_ltRow _ _ (@Oom.fin_lt (Nat.clog 2 c.H) i)
                                have q3 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                have q4 := Oom.fuse_right _ _ _ _ _ _ q3 (Oom.L 10) (Int.ofNat 1) (Int.negSucc 0) rfl
                                let q5 := Oom.V c.dS
                                have q6 := Oom.fuse_right _ _ _ _ _ _ q4 q5 (Int.ofNat 2) (Int.negSucc 1) rfl
                                let q7 := Oom.L (Nat.clog 2 c.H)
                                have q8 := Oom.fuse_left _ _ _ _ _ _ q6 q7 (Int.ofNat 1) (Int.ofNat 1) rfl
                                have q9 := Oom.fuse_cancel _ _ _ _ _ _ q8 (Oom.L i.val) (Int.negSucc 0) (Int.negSucc 0) rfl
                                have q10 := Oom.fuse_both _ _ _ _ _ _ q9 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                have q11 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                have q12 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L 10) (Int.negSucc 0) (Int.ofNat 1) rfl
                                have q13 := Oom.fuse_cancel _ _ _ _ _ _ q12 q5 (Int.negSucc 1) (Int.ofNat 2) rfl
                                have q14 := Oom.fuse_cancel _ _ _ _ _ _ q13 q7 (Int.ofNat 1) (Int.negSucc 0) rfl
                                have q15 := Oom.fuse_both _ _ _ _ _ _ q14 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                have q16 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (Oom.eq_le _ _ (H_eq c)))
                                have q17 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.C.two c.dH))
                                let q19 := Oom.L (10 * c.dJ)
                                let q20 := Oom.L c.dJ
                                let q22 := Oom.dot (Int.negSucc 0) q19 Oom.dotZ
                                have q23 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (10 * c.dJ))
                                have q25 := fun (q18 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q19 (Oom.dot (Int.ofNat 1) q20 (Oom.dot (Int.ofNat 1) (Oom.L 10) Oom.dotZ))))) (q21 : Oom.Miss false (Oom.dot
                                  (Int.negSucc 0) Oom.dotU q22)) => And.left q23 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q19 _ _ _ (@Oom.Order.step _ _ _ q20 _ _ rfl) rfl) q18) q21
                                have q26 := Oom.fuse_cancel _ _ _ _ _ _ q3 (Oom.L 10) (Int.ofNat 1) (Int.ofNat 1) rfl
                                have q27 := Oom.fuse_right _ _ _ _ _ _ q26 q5 (Int.ofNat 2) (Int.negSucc 1) rfl
                                have q28 := Oom.fuse_left _ _ _ _ _ _ q27 q20 (Int.ofNat 1) (Int.ofNat 1) rfl
                                have q29 := Oom.fuse_cancel _ _ _ _ _ _ q28 q19 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                have q30 := Oom.fuse_both _ _ _ _ _ _ q29 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                have q31 := Oom.fuse_right _ _ _ _ _ _ q3 q5 (Int.ofNat 2) (Int.negSucc 1) rfl
                                let q32 := Oom.L (c.S ^ 2)
                                have q33 := Oom.fuse_left _ _ _ _ _ _ q31 q32 (Int.ofNat 1) (Int.ofNat 1) rfl
                                have q34 := Oom.fuse_cancel _ _ _ _ _ _ q33 q20 (Int.negSucc 0) (Int.negSucc 0) rfl
                                have q35 := Oom.fuse_both _ _ _ _ _ _ q34 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                have q36 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.S ^ 2)) _ (@Eq.refl ℕ 2) (@Eq.refl Bool true)
                                have q37 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2)
                                have q38 := Oom.fuse_right _ _ _ _ _ _ q37 q5 (Int.ofNat 2) (Int.negSucc 0) rfl
                                let q39 := Oom.L c.S
                                have q40 := Oom.fuse_left _ _ _ _ _ _ q38 q39 (Int.ofNat 2) (Int.ofNat 1) rfl
                                have q41 := Oom.fuse_cancel _ _ _ _ _ _ q40 q32 (Int.negSucc 0) (Int.negSucc 0) rfl
                                have q42 := Oom.fuse_both _ _ _ _ _ _ q41 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                have q43 := Oom.fuse_right _ _ _ _ _ _ q3 q5 (Int.ofNat 1) (Int.negSucc 0) rfl
                                let q44 := Oom.L (2 ^ c.dS)
                                have q45 := Oom.fuse_left _ _ _ _ _ _ q43 q44 (Int.ofNat 1) (Int.ofNat 1) rfl
                                have q46 := Oom.fuse_cancel _ _ _ _ _ _ q45 q39 (Int.negSucc 0) (Int.negSucc 0) rfl
                                have q47 := Oom.fuse_both _ _ _ _ _ _ q46 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                have q48 := Oom.fuse_cancel _ _ _ _ _ _ q11 q5 (Int.negSucc 0) (Int.ofNat 1) rfl
                                have q49 := Oom.fuse_cancel _ _ _ _ _ _ q48 q44 (Int.ofNat 1) (Int.negSucc 0) rfl
                                have q50 := Oom.fuse_both _ _ _ _ _ _ q49 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                have q51 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q44 (Oom.dot (Int.ofNat 1) q5 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dS)))
                                have q52 := Oom.fuse_pos _ _ _ _ _ _ q50 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q51
                                have q53 := Oom.fuse_neg _ _ _ _ _ _ q47 rfl rfl rfl false false q52
                                have q54 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q39 (Oom.dot (Int.ofNat 1) q44 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (S_eq c))) q53
                                have q55 := Oom.fuse_cancel _ _ _ _ _ _ q48 q39 (Int.ofNat 1) (Int.negSucc 0) rfl
                                have q56 := Oom.fuse_both _ _ _ _ _ _ q55 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                have q57 := Oom.fuse_pos _ _ _ _ _ _ q56 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q54)
                                have q58 := Oom.fuse_neg _ _ _ _ _ _ q42 rfl rfl rfl false false q57
                                let q60 := Oom.V (shield 1000000000000000000 * c.R)
                                have q62 := fun (q59 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q5 (Oom.dot (Int.negSucc 0) q60 Oom.dotZ)))) => Oom.Laws.V_le _ _ (dS_lower c) (@Oom.Order.restore _ _ _ _
                                  (@Oom.Order.step _ _ q60 q5 _ _ rfl) q59)
                                have q63 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                                have q64 := Oom.fuse_left _ _ _ _ _ _ q63 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                have q65 := Oom.fuse_cancel _ _ _ _ _ _ q64 q60 (Int.ofNat 1) (Int.ofNat 1) rfl
                                have q66 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                have q67 := Oom.fuse_both _ _ _ _ _ _ q65 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                  (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q66
                                let q69 := Oom.V (shield 1000000000000000000 * c.R0)
                                have q71 := fun (q68 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) q69 Oom.dotZ)))) => Oom.Laws.V_le _ _ (R_lower c) (@Oom.Order.restore _ _ _ _
                                  (@Oom.Order.step _ _ q69 _ _ _ rfl) q68)
                                have q72 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                have q73 := Oom.fuse_both _ _ _ _ _ _ q72 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                let q75 := Oom.V (shield 1000000000000000000 * c.M)
                                have q77 := fun (q74 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) q75 Oom.dotZ)))) => Oom.Laws.V_le _ _ (R0_lower c)
                                  (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q75 _ _ _ rfl) q74)
                                have q78 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.V c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
                                have q79 := Oom.fuse_both _ _ _ _ _ _ q78 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                have q82 := fun (q80 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.M) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _
                                  (M_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q80)
                                have q83 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                                have q84 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q83)
                                have q85 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                have q86 := Oom.fuse_both _ _ _ _ _ _ q85 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                have q87 := Oom.fuse_pos _ _ _ _ _ _ q86 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q84
                                have q88 := Oom.fuse_left _ _ _ _ _ _ q3 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                have q89 := Oom.fuse_cancel _ _ _ _ _ _ q88 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                                have q90 := Oom.fuse_both _ _ _ _ _ _ q89 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
                                have q91 := Oom.fuse_neg _ _ _ _ _ _ q90 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q87
                                have q92 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q82 q91)
                                have q93 := Oom.fuse_pos _ _ _ _ _ _ q79 rfl rfl rfl true _ Oom.miss_zero q92
                                have q94 := Oom.fuse_left _ _ _ _ _ _ q63 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                have q95 := Oom.fuse_cancel _ _ _ _ _ _ q94 q75 (Int.ofNat 1) (Int.ofNat 1) rfl
                                have q96 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000)
                                have q97 := Oom.fuse_both _ _ _ _ _ _ q95 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) q96
                                have q98 := Oom.fuse_neg _ _ _ _ _ _ q97 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q93
                                have q99 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q75 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.M) Oom.dotZ)))) _
                                  (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q98
                                have q100 := Oom.fuse_cancel _ _ _ _ _ _ q11 q75 (Int.negSucc 0) (Int.ofNat 1) rfl
                                have q101 := Oom.fuse_both _ _ _ _ _ _ q100 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                have q102 := Oom.fuse_pos _ _ _ _ _ _ q101 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q99)
                                have q103 := Oom.fuse_left _ _ _ _ _ _ q3 q75 (Int.negSucc 0) (Int.negSucc 0) rfl
                                have q104 := Oom.fuse_cancel _ _ _ _ _ _ q103 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                have q105 := Oom.fuse_both _ _ _ _ _ _ q104 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q96
                                have q106 := Oom.fuse_neg _ _ _ _ _ _ q105 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q102
                                have q107 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q77 q106)
                                have q108 := Oom.fuse_pos _ _ _ _ _ _ q73 rfl rfl rfl true _ Oom.miss_zero q107
                                have q109 := Oom.fuse_left _ _ _ _ _ _ q63 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                have q110 := Oom.fuse_cancel _ _ _ _ _ _ q109 q69 (Int.ofNat 1) (Int.ofNat 1) rfl
                                have q111 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                have q112 := Oom.fuse_both _ _ _ _ _ _ q110 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q111
                                have q113 := Oom.fuse_neg _ _ _ _ _ _ q112 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q108
                                have q114 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q69 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R0) Oom.dotZ)))) _
                                  (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q113
                                have q115 := Oom.fuse_cancel _ _ _ _ _ _ q11 q69 (Int.negSucc 0) (Int.ofNat 1) rfl
                                have q116 := Oom.fuse_both _ _ _ _ _ _ q115 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                have q117 := Oom.fuse_pos _ _ _ _ _ _ q116 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q114)
                                have q118 := Oom.fuse_left _ _ _ _ _ _ q3 q69 (Int.negSucc 0) (Int.negSucc 0) rfl
                                have q119 := Oom.fuse_cancel _ _ _ _ _ _ q118 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) rfl
                                have q120 := Oom.fuse_both _ _ _ _ _ _ q119 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q111
                                have q121 := Oom.fuse_neg _ _ _ _ _ _ q120 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q117
                                have q122 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q71 q121)
                                have q123 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
                                have q124 := Oom.fuse_both _ _ _ _ _ _ q123 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                have q125 := Oom.fuse_pos _ _ _ _ _ _ q124 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q122
                                have q126 := Oom.fuse_neg _ _ _ _ _ _ q67 rfl rfl rfl false false q125
                                have q127 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q60 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R) Oom.dotZ)))) _
                                  (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q126
                                have q128 := Oom.fuse_cancel _ _ _ _ _ _ q11 q60 (Int.negSucc 0) (Int.ofNat 1) rfl
                                have q129 := Oom.fuse_both _ _ _ _ _ _ q128 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                  (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                have q130 := Oom.fuse_pos _ _ _ _ _ _ q129 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q127)
                                have q131 := Oom.fuse_left _ _ _ _ _ _ q3 q60 (Int.negSucc 0) (Int.negSucc 0) rfl
                                have q132 := Oom.fuse_cancel _ _ _ _ _ _ q131 q5 (Int.ofNat 1) (Int.ofNat 1) rfl
                                have q133 := Oom.fuse_both _ _ _ _ _ _ q132 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                  (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q66
                                have q134 := Oom.fuse_neg _ _ _ _ _ _ q133 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q130
                                have q135 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q62 q134)
                                have q136 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 2000000000000000000000000000000000000000000000000000000000000000000000001)
                                have q137 := Oom.fuse_cancel _ _ _ _ _ _ q136 q5 (Int.negSucc 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                have q138 := @Eq.refl ℤ (Int.negSucc 2000000000000000000000000000000000000000000000000000000000000000000000000)
                                have q139 := Oom.fuse_both _ _ _ _ _ _ q137 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q138
                                have q140 := Oom.fuse_pos _ _ _ _ _ _ q139 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q135
                                have q141 := Oom.fuse_cancel _ _ _ _ _ _ q31 q32 (Int.negSucc 0) (Int.negSucc 0) rfl
                                have q142 := Oom.fuse_both _ _ _ _ _ _ q141 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                have q143 := Oom.fuse_neg _ _ _ _ _ _ q142 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q140
                                let q144 := Oom.dot (Int.negSucc 0) q32 Oom.dotZ
                                have q145 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q32 (Oom.dot (Int.ofNat 2) q39 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                  (Int.negSucc 0) Oom.dotU q144)) _ q36 q58 q143
                                have q146 := Oom.fuse_cancel _ _ _ _ _ _ q11 q5 (Int.negSucc 1) (Int.ofNat 2) rfl
                                have q147 := Oom.fuse_cancel _ _ _ _ _ _ q146 q32 (Int.ofNat 1) (Int.negSucc 0) rfl
                                have q148 := Oom.fuse_both _ _ _ _ _ _ q147 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                have q149 := Oom.fuse_pos _ _ _ _ _ _ q148 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q145)
                                have q150 := Oom.fuse_neg _ _ _ _ _ _ q35 rfl rfl rfl false false q149
                                have q151 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q20 (Oom.dot (Int.ofNat 1) q32 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (dJ_eq c))) q150
                                have q152 := Oom.fuse_cancel _ _ _ _ _ _ q146 q20 (Int.ofNat 1) (Int.negSucc 0) rfl
                                have q153 := Oom.fuse_both _ _ _ _ _ _ q152 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                have q154 := Oom.fuse_pos _ _ _ _ _ _ q153 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q151)
                                have q155 := Oom.fuse_neg _ _ _ _ _ _ q30 rfl rfl rfl false false q154
                                have q156 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 1)
                                have q157 := Oom.fuse_left _ _ _ _ _ _ q156 (Oom.L 10) (Int.negSucc 0) (Int.negSucc 0) rfl
                                have q158 := Oom.fuse_cancel _ _ _ _ _ _ q157 q5 (Int.negSucc 1) (Int.ofNat 1) rfl
                                have q159 := Oom.fuse_both _ _ _ _ _ _ q158 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                  (Int.negSucc 2000000000000000000000000000000000000000000000000000000000000000000000000) rfl
                                have q160 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2000000000000000000000000000000000000000000000000000000000000000000000004)
                                have q161 := Oom.fuse_cancel _ _ _ _ _ _ q160 (Oom.L 10) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                have q162 := @Eq.refl ℤ (Int.negSucc 2000000000000000000000000000000000000000000000000000000000000000000000003)
                                have q163 := Oom.fuse_both _ _ _ _ _ _ q161 Oom.dotU (Int.negSucc 2000000000000000000000000000000000000000000000000000000000000000000000000) (Int.negSucc 2) (Int.negSucc 0) q162
                                have q164 := Oom.Laws.L_num_lo _ _ (@Eq.refl ℕ 10) 3 (@Eq.refl Bool true)
                                have q165 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 10) Oom.dotZ)) q164
                                have q166 := Oom.fuse_pos _ _ _ _ _ _ q163 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q165
                                have q167 := Oom.fuse_pos _ _ _ _ _ _ q159 rfl rfl rfl true _ q166 q135
                                have q168 := Oom.fuse_cancel _ _ _ _ _ _ q6 q19 (Int.negSucc 0) (Int.negSucc 0) rfl
                                have q169 := Oom.fuse_both _ _ _ _ _ _ q168 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                have q170 := Oom.fuse_neg _ _ _ _ _ _ q169 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q167
                                have q171 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q25 q155 q170)
                                have q172 := Oom.fuse_cancel _ _ _ _ _ _ q13 q19 (Int.ofNat 1) (Int.negSucc 0) rfl
                                have q173 := Oom.fuse_both _ _ _ _ _ _ q172 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                have q174 := Oom.fuse_pos _ _ _ _ _ _ q173 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q171
                                have q175 := Oom.fuse_left _ _ _ _ _ _ q6 q19 (Int.ofNat 1) (Int.ofNat 1) rfl
                                let q176 := Oom.L c.dH
                                have q177 := Oom.fuse_cancel _ _ _ _ _ _ q175 q176 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                have q178 := Oom.fuse_both _ _ _ _ _ _ q177 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                have q179 := Oom.fuse_neg _ _ _ _ _ _ q178 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q174
                                have q180 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q176 (Oom.dot (Int.ofNat 1) q19 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (dH_eq c))) q179
                                have q181 := Oom.fuse_cancel _ _ _ _ _ _ q13 q176 (Int.ofNat 1) (Int.negSucc 0) rfl
                                have q182 := Oom.fuse_both _ _ _ _ _ _ q181 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                have q183 := Oom.fuse_pos _ _ _ _ _ _ q182 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q180)
                                have q184 := Oom.fuse_left _ _ _ _ _ _ q6 q176 (Int.ofNat 1) (Int.ofNat 1) rfl
                                let q185 := Oom.L (Nat.clog 2 (2 ^ c.dH))
                                have q186 := Oom.fuse_cancel _ _ _ _ _ _ q184 q185 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                have q187 := Oom.fuse_both _ _ _ _ _ _ q186 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                have q188 := Oom.fuse_neg _ _ _ _ _ _ q187 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q183
                                have q189 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q185 (Oom.dot (Int.ofNat 1) q176 Oom.dotZ)))) _ q17 q188
                                have q190 := Oom.fuse_cancel _ _ _ _ _ _ q13 q185 (Int.ofNat 1) (Int.negSucc 0) rfl
                                have q191 := Oom.fuse_both _ _ _ _ _ _ q190 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                have q192 := Oom.fuse_pos _ _ _ _ _ _ q191 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q189)
                                have q193 := Oom.fuse_left _ _ _ _ _ _ q6 q185 (Int.ofNat 1) (Int.ofNat 1) rfl
                                have q194 := Oom.fuse_cancel _ _ _ _ _ _ q193 q7 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                have q195 := Oom.fuse_both _ _ _ _ _ _ q194 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                have q196 := Oom.fuse_neg _ _ _ _ _ _ q195 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q192
                                have q197 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q7 (Oom.dot (Int.ofNat 1) q185 Oom.dotZ)))) _ q16 q196
                                have q198 := Oom.fuse_pos _ _ _ _ _ _ q15 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q197)
                                have q199 := Oom.fuse_neg _ _ _ _ _ _ q10 rfl rfl rfl true true q198
                                have q200 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L 10) (Int.ofNat 1) (Int.negSucc 0) rfl
                                have q201 := Oom.fuse_cancel _ _ _ _ _ _ q200 q5 (Int.ofNat 2) (Int.negSucc 1) rfl
                                have q202 := Oom.fuse_cancel _ _ _ _ _ _ q201 (Oom.L i.val) (Int.negSucc 0) (Int.ofNat 1) rfl
                                have q203 := Oom.fuse_both _ _ _ _ _ _ q202 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                have q207 := Oom.fuse_right _ _ _ _ _ _ q3 (Oom.L 10) (Int.negSucc 0) (Int.ofNat 1) rfl
                                have q208 := Oom.fuse_right _ _ _ _ _ _ q207 q5 (Int.negSucc 1) (Int.ofNat 2) rfl
                                have q209 := Oom.fuse_left _ _ _ _ _ _ q208 q176 (Int.negSucc 0) (Int.negSucc 0) rfl
                                have q210 := Oom.fuse_cancel _ _ _ _ _ _ q209 (Oom.L i.val) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                have q211 := Oom.fuse_both _ _ _ _ _ _ q210 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                have q214 := fun (q212 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q176 q22))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (dH_eq c))) (@Oom.Order.restore _ _ _ _
                                  (@Oom.Order.step _ _ q19 q176 _ q22 rfl) q212)
                                have q219 := fun (q215 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q19 (Oom.dot (Int.negSucc 0) q20 (Oom.dot (Int.negSucc 0) (Oom.L 10) Oom.dotZ))))) (q216 : Oom.Miss false
                                  (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 10) Oom.dotZ))) (q217 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q20 Oom.dotZ))) =>
                                  Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q19 _ _ _ (@Oom.Order.step _ _ _ q20 _ _ rfl) rfl) q215) q216 q217
                                have q220 := Oom.fuse_cancel _ _ _ _ _ _ q3 (Oom.L 10) (Int.negSucc 0) (Int.negSucc 0) rfl
                                have q221 := Oom.fuse_right _ _ _ _ _ _ q220 q5 (Int.negSucc 1) (Int.ofNat 2) rfl
                                have q222 := Oom.fuse_left _ _ _ _ _ _ q221 q20 (Int.negSucc 0) (Int.negSucc 0) rfl
                                have q223 := Oom.fuse_cancel _ _ _ _ _ _ q222 q19 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                have q224 := Oom.fuse_both _ _ _ _ _ _ q223 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                have q227 := fun (q225 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q20 q144))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (dJ_eq c))) (@Oom.Order.restore _ _ _ _
                                  (@Oom.Order.step _ _ q32 q20 _ q144 rfl) q225)
                                have q228 := Oom.fuse_right _ _ _ _ _ _ q3 q5 (Int.negSucc 1) (Int.ofNat 2) rfl
                                have q229 := Oom.fuse_left _ _ _ _ _ _ q228 q32 (Int.negSucc 0) (Int.negSucc 0) rfl
                                have q230 := Oom.fuse_cancel _ _ _ _ _ _ q229 q20 (Int.ofNat 1) (Int.ofNat 1) rfl
                                have q231 := Oom.fuse_both _ _ _ _ _ _ q230 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                have q232 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.S ^ 2)) _ (@Eq.refl ℕ 2) (@Eq.refl Bool true)
                                have q233 := Oom.fuse_right _ _ _ _ _ _ q37 q5 (Int.negSucc 1) (Int.ofNat 1) rfl
                                have q234 := Oom.fuse_left _ _ _ _ _ _ q233 q39 (Int.negSucc 1) (Int.negSucc 0) rfl
                                have q235 := Oom.fuse_cancel _ _ _ _ _ _ q234 q32 (Int.ofNat 1) (Int.ofNat 1) rfl
                                have q236 := Oom.fuse_both _ _ _ _ _ _ q235 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                have q239 := fun (q237 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q39 (Oom.dot (Int.negSucc 0) q44 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (S_eq c)))
                                  (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q44 q39 _ _ rfl) q237)
                                have q240 := Oom.fuse_right _ _ _ _ _ _ q3 q5 (Int.negSucc 0) (Int.ofNat 1) rfl
                                have q241 := Oom.fuse_left _ _ _ _ _ _ q240 q44 (Int.negSucc 0) (Int.negSucc 0) rfl
                                have q242 := Oom.fuse_cancel _ _ _ _ _ _ q241 q39 (Int.ofNat 1) (Int.ofNat 1) rfl
                                have q243 := Oom.fuse_both _ _ _ _ _ _ q242 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                have q244 := Oom.fuse_cancel _ _ _ _ _ _ q11 q5 (Int.ofNat 1) (Int.negSucc 0) rfl
                                have q245 := Oom.fuse_cancel _ _ _ _ _ _ q244 q44 (Int.negSucc 0) (Int.ofNat 1) rfl
                                have q246 := Oom.fuse_both _ _ _ _ _ _ q245 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                have q247 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q44 (Oom.dot (Int.negSucc 0) q5 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dS)))
                                have q248 := Oom.fuse_pos _ _ _ _ _ _ q246 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q247
                                have q249 := Oom.fuse_neg _ _ _ _ _ _ q243 rfl rfl rfl false false q248
                                have q250 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q239 q249)
                                have q251 := Oom.fuse_cancel _ _ _ _ _ _ q244 q39 (Int.negSucc 0) (Int.ofNat 1) rfl
                                have q252 := Oom.fuse_both _ _ _ _ _ _ q251 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                have q253 := Oom.fuse_pos _ _ _ _ _ _ q252 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q250
                                have q254 := Oom.fuse_neg _ _ _ _ _ _ q236 rfl rfl rfl false false q253
                                have q255 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q32 (Oom.dot (Int.negSucc 1) q39 Oom.dotZ)))) _ q232 q254
                                have q256 := Oom.fuse_cancel _ _ _ _ _ _ q11 q5 (Int.ofNat 2) (Int.negSucc 1) rfl
                                have q257 := Oom.fuse_cancel _ _ _ _ _ _ q256 q32 (Int.negSucc 0) (Int.ofNat 1) rfl
                                have q258 := Oom.fuse_both _ _ _ _ _ _ q257 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                have q259 := Oom.fuse_pos _ _ _ _ _ _ q258 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q255)
                                have q260 := Oom.fuse_neg _ _ _ _ _ _ q231 rfl rfl rfl false false q259
                                have q261 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q227 q260)
                                have q262 := Oom.fuse_cancel _ _ _ _ _ _ q256 q20 (Int.negSucc 0) (Int.ofNat 1) rfl
                                have q263 := Oom.fuse_both _ _ _ _ _ _ q262 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                have q264 := Oom.fuse_pos _ _ _ _ _ _ q263 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q261
                                have q265 := Oom.fuse_neg _ _ _ _ _ _ q224 rfl rfl rfl false false q264
                                have q266 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 4)
                                have q267 := Oom.fuse_cancel _ _ _ _ _ _ q266 (Oom.L 10) (Int.negSucc 0) (Int.ofNat 1) rfl
                                have q268 := Oom.fuse_both _ _ _ _ _ _ q267 Oom.dotU (Int.negSucc 0) (Int.negSucc 2) (Int.negSucc 0) rfl
                                have q269 := Oom.fuse_pos _ _ _ _ _ _ q268 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q165
                                let q270 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q19 (Oom.dot (Int.negSucc 1) q5 (Oom.dot (Int.negSucc 0) (Oom.L 10) Oom.dotZ)))
                                have q271 := Oom.FM.Forward.constImp (Oom.Miss false q270) _ q269
                                have q272 := Oom.fuse_right _ _ _ _ _ _ q11 q5 (Int.negSucc 1) (Int.negSucc 1) rfl
                                have q273 := Oom.fuse_cancel _ _ _ _ _ _ q272 q20 (Int.negSucc 0) (Int.ofNat 1) rfl
                                have q274 := Oom.fuse_both _ _ _ _ _ _ q273 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                have q275 := Oom.fuse_pos _ _ _ _ _ _ q139 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q135
                                have q276 := Oom.fuse_pos _ _ _ _ _ _ q274 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q275 q261
                                have q277 := Oom.FM.Forward.constImp (Oom.Miss false q270) _ q276
                                have q278 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q219 q265 q271 q277)
                                have q279 := Oom.fuse_cancel _ _ _ _ _ _ q201 q19 (Int.negSucc 0) (Int.ofNat 1) rfl
                                have q280 := Oom.fuse_both _ _ _ _ _ _ q279 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                have q281 := Oom.fuse_pos _ _ _ _ _ _ q280 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q278
                                have q282 := Oom.fuse_left _ _ _ _ _ _ q208 q19 (Int.negSucc 0) (Int.negSucc 0) rfl
                                have q283 := Oom.fuse_cancel _ _ _ _ _ _ q282 q176 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                have q284 := Oom.fuse_both _ _ _ _ _ _ q283 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                have q285 := Oom.fuse_neg _ _ _ _ _ _ q284 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q281
                                have q286 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q214 q285)
                                have q287 := Oom.fuse_cancel _ _ _ _ _ _ q201 q176 (Int.negSucc 0) (Int.ofNat 1) rfl
                                have q288 := Oom.fuse_both _ _ _ _ _ _ q287 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                have q289 := Oom.fuse_pos _ _ _ _ _ _ q288 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q286
                                have q290 := Oom.fuse_neg _ _ _ _ _ _ q211 rfl rfl rfl false false q289
                                have q294 := fun (q1 : Nat.le c.dH i.val) => have q206 := (fun (q204 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L i.val) (Oom.dot (Int.negSucc 0) q176 Oom.dotZ)))) =>
                                  Oom.Laws.L_leRow _ _ q1 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q176 _ _ _ rfl) q204) :); have q291 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q206 q290) :);
                                  have q292 := (Oom.fuse_pos _ _ _ _ _ _ q203 rfl rfl rfl true _ Oom.miss_zero q291 :);
                                  (Oom.FM.Forward.lift1 (Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L i.val) (Oom.dot (Int.ofNat 1) q7 Oom.dotZ)))) _ (And.left q2) q199 q292 :)
                                exact Nat.lt_of_not_ge q294)⟩
    exact ⟨.inr (.inl j), funext fun s => (laneBit s.2 j).symm⟩)

/-- Sign-factor contribution from one encoded output bit. -/
private def unary (p : Pin SignType) (b : Bool) : SignType :=
  Option.elim p (if b then 1 else 0) (fun _ => if b then -1 else 1)

local instance : Fintype (Pin SignType) := inferInstanceAs (Fintype (Option Unit))

private lemma unary_prod (s : SignType) :
    ∏ p, (unary p (send s p) : ℚ) = (s : ℚ) := by
  change ∏ p : Option Unit, (unary p (send s p) : ℚ) = _
  rw [Fintype.prod_option]
  rw [Fintype.prod_unique]
  rw [← SignType.coe_mul]
  apply congrArg
  cases s <;> rfl

/-- Row, guess, circuit budget. -/
def budget (c : Scale) := c.E / c.H * c.s ^ ⌜360⌝

set_option maxHeartbeats 4000000 in
/-- From a signed enumeration using a cost-bounded SIMD circuit to a prepared graph. -/
lemma compile [Finite R] [Fintype G] (r : Nat.card R ≤ budget c)
    (g : Nat.card G ≤ budget c) (f : View c G → SignType)
    (cost : Cost (start u e G) f (budget c)) :
    ∃ p : c.Prepared, ∀ x j,
      p.coeff u x j = ∑ a, ∏ l, (f ((x, j, a), l) : ℚ) := by
  let := Fintype.ofFinite (Feed c R G)
  let V := Pin SignType ⊕ Feed c R G ⊕ Fin (budget c)
  have small : 3 * Nat.card V ≤ c.graphSize := by
    have h₁ : Nat.card (Pin SignType) = 2 := width_sign
    have h₂ : Nat.card (Pin c.GraphIndex) ≤ budget c := by
      change width _ ≤ _; (set_option backward.isDefEq.respectTransparency false in
                           have q2 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                           let q3 := Oom.V c.dp
                           have q4 := Oom.fuse_right _ _ _ _ _ _ q2 q3 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                           let q5 := 2 * graphExp c
                           let q6 := Oom.L (Nat.clog 2 (q5 + 1))
                           have q7 := Oom.fuse_left _ _ _ _ _ _ q4 q6 (Int.ofNat 1) (Int.ofNat 1) rfl
                           let q8 := Oom.L (width (Signed (graphExp c)))
                           have q9 := Oom.fuse_cancel _ _ _ _ _ _ q7 q8 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q10 := Oom.fuse_both _ _ _ _ _ _ q9 Oom.dotU (Int.ofNat 0) (Int.ofNat 5) (Int.negSucc 4) rfl
                           have q11 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                           have q12 := Oom.fuse_cancel _ _ _ _ _ _ q11 q3 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                           have q13 := Oom.fuse_cancel _ _ _ _ _ _ q12 q6 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q14 := Oom.fuse_both _ _ _ _ _ _ q13 Oom.dotU (Int.negSucc 4) (Int.ofNat 5) (Int.ofNat 0) rfl
                           let q15 := max (Nat.clog 2 q5) (Nat.clog 2 1)
                           let q16 := q15 + 1
                           have q17 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q16))
                           let q18 := Nat.clog 2 (graphExp c)
                           let q19 := Nat.clog 2 2 + q18
                           have q20 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q19))
                           have q21 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000) (Int.ofNat 1)
                           let q22 := Oom.V c.S
                           have q23 := Oom.fuse_right _ _ _ _ _ _ q21 q22 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999) rfl
                           have q24 := Oom.fuse_cancel _ _ _ _ _ _ q23 q3 (Int.negSucc 9999) (Int.ofNat 1) rfl
                           have q25 := Oom.fuse_both _ _ _ _ _ _ q24 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                           have q26 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000) (Int.ofNat 1)
                           let q27 := Oom.V c.dS
                           have q28 := Oom.fuse_right _ _ _ _ _ _ q26 q27 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999999999999999999999) rfl
                           have q29 := Oom.fuse_cancel _ _ _ _ _ _ q28 q22 (Int.negSucc 9999999999999999999999) (Int.ofNat 1) rfl
                           have q30 := Oom.fuse_both _ _ _ _ _ _ q29 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                           have q31 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000000000000000000000) (Int.ofNat 1)
                           let q32 := Oom.V c.M
                           have q33 := Oom.fuse_right _ _ _ _ _ _ q31 q32 (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                             (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                           have q34 := Oom.fuse_cancel _ _ _ _ _ _ q33 q27 (Int.negSucc 9999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q35 := Oom.fuse_both _ _ _ _ _ _ q34 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                           have q38 := fun (q36 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q32 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (M_lower c)
                             (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q32 _ _ rfl) q36)
                           have q39 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                           have q40 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q39)
                           have q41 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q42 := Oom.fuse_both _ _ _ _ _ _ q41 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                           have q43 := Oom.fuse_pos _ _ _ _ _ _ q42 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q40
                           have q44 := Oom.fuse_left _ _ _ _ _ _ q2 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q45 := Oom.fuse_cancel _ _ _ _ _ _ q44 q32 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q46 := Oom.fuse_both _ _ _ _ _ _ q45 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
                           have q47 := Oom.fuse_neg _ _ _ _ _ _ q46 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q43
                           have q48 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q38 q47)
                           have q49 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                             (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003)
                           have q50 := Oom.fuse_cancel _ _ _ _ _ _ q49 q32 (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q51 := @Eq.refl ℤ (Int.negSucc 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002)
                           have q52 := Oom.fuse_both _ _ _ _ _ _ q50 Oom.dotU (Int.negSucc 2) (Int.negSucc 999999999999999999) (Int.negSucc 0) q51
                           have q53 := Oom.fuse_pos _ _ _ _ _ _ q52 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q48
                           let q55 := Oom.V (shield 1000000000000000000 * c.R)
                           have q57 := fun (q54 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q27 (Oom.dot (Int.negSucc 0) q55 Oom.dotZ)))) => Oom.Laws.V_le _ _ (dS_lower c) (@Oom.Order.restore _ _ _ _
                             (@Oom.Order.step _ _ q55 q27 _ _ rfl) q54)
                           have q58 := Oom.fuse_right _ _ _ _ _ _ q2 q32 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) rfl
                           have q59 := Oom.fuse_left _ _ _ _ _ _ q58 q55 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q60 := Oom.fuse_cancel _ _ _ _ _ _ q59 q27 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q61 := Oom.fuse_both _ _ _ _ _ _ q60 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q62 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                           have q63 := Oom.fuse_right _ _ _ _ _ _ q62 q32 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                           have q64 := Oom.fuse_left _ _ _ _ _ _ q63 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
                           have q65 := Oom.fuse_cancel _ _ _ _ _ _ q64 q55 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q66 := Oom.fuse_both _ _ _ _ _ _ q65 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           let q68 := Oom.V (shield 1000000000000000000 * c.R0)
                           have q70 := fun (q67 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) q68 Oom.dotZ)))) => Oom.Laws.V_le _ _ (R_lower c) (@Oom.Order.restore _ _ _ _
                             (@Oom.Order.step _ _ q68 _ _ _ rfl) q67)
                           have q71 := Oom.fuse_right _ _ _ _ _ _ q2 q32 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                           have q72 := Oom.fuse_left _ _ _ _ _ _ q71 q68 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q73 := Oom.fuse_cancel _ _ _ _ _ _ q72 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q74 := Oom.fuse_both _ _ _ _ _ _ q73 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q75 := Oom.fuse_right _ _ _ _ _ _ q62 q32 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
                           have q76 := Oom.fuse_left _ _ _ _ _ _ q75 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                           have q77 := Oom.fuse_cancel _ _ _ _ _ _ q76 q68 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q78 := Oom.fuse_both _ _ _ _ _ _ q77 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           let q80 := Oom.V (shield 1000000000000000000 * c.M)
                           have q82 := fun (q79 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) q80 Oom.dotZ)))) => Oom.Laws.V_le _ _ (R0_lower c) (@Oom.Order.restore _ _ _ _
                             (@Oom.Order.step _ _ q80 _ _ _ rfl) q79)
                           have q83 := Oom.fuse_right _ _ _ _ _ _ q2 q32 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                           have q84 := Oom.fuse_left _ _ _ _ _ _ q83 q80 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q85 := Oom.fuse_cancel _ _ _ _ _ _ q84 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q86 := Oom.fuse_both _ _ _ _ _ _ q85 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q87 := Oom.fuse_cancel _ _ _ _ _ _ q11 q32 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                           have q88 := Oom.fuse_cancel _ _ _ _ _ _ q87 q80 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q89 := Oom.fuse_both _ _ _ _ _ _ q88 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q90 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q80 (Oom.dot (Int.negSucc 999999999999999999) q32 Oom.dotZ))) (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
                             (shield_eq 1000000000000000000))
                           have q91 := Oom.fuse_pos _ _ _ _ _ _ q89 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q90
                           have q92 := Oom.fuse_neg _ _ _ _ _ _ q86 rfl rfl rfl false false q91
                           have q93 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q82 q92)
                           have q94 := Oom.fuse_cancel _ _ _ _ _ _ q87 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q95 := Oom.fuse_both _ _ _ _ _ _ q94 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q96 := Oom.fuse_pos _ _ _ _ _ _ q95 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q93
                           have q97 := Oom.fuse_neg _ _ _ _ _ _ q78 rfl rfl rfl false false q96
                           have q98 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q68 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R0) Oom.dotZ)))) _
                             (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q97
                           have q99 := Oom.fuse_cancel _ _ _ _ _ _ q11 q32 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
                           have q100 := Oom.fuse_cancel _ _ _ _ _ _ q99 q68 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q101 := Oom.fuse_both _ _ _ _ _ _ q100 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q102 := Oom.fuse_pos _ _ _ _ _ _ q101 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q98)
                           have q103 := Oom.fuse_neg _ _ _ _ _ _ q74 rfl rfl rfl false false q102
                           have q104 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q70 q103)
                           have q105 := Oom.fuse_cancel _ _ _ _ _ _ q99 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q106 := Oom.fuse_both _ _ _ _ _ _ q105 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q107 := Oom.fuse_pos _ _ _ _ _ _ q106 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q104
                           have q108 := Oom.fuse_neg _ _ _ _ _ _ q66 rfl rfl rfl false false q107
                           have q109 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q55 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R) Oom.dotZ)))) _
                             (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q108
                           have q110 := Oom.fuse_cancel _ _ _ _ _ _ q11 q32 (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                           have q111 := Oom.fuse_cancel _ _ _ _ _ _ q110 q55 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q112 := Oom.fuse_both _ _ _ _ _ _ q111 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q113 := Oom.fuse_pos _ _ _ _ _ _ q112 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q109)
                           have q114 := Oom.fuse_neg _ _ _ _ _ _ q61 rfl rfl rfl false false q113
                           have q115 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q57 q114)
                           have q116 := Oom.fuse_pos _ _ _ _ _ _ q35 rfl rfl rfl true _ q53 q115
                           let q118 := Oom.V (shield 1000000000000000000 * c.dS)
                           have q120 := fun (q117 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q22 (Oom.dot (Int.negSucc 0) q118 Oom.dotZ)))) => Oom.Laws.V_le _ _ (S_lower c) (@Oom.Order.restore _ _ _ _
                             (@Oom.Order.step _ _ q118 q22 _ _ rfl) q117)
                           have q121 := Oom.fuse_right _ _ _ _ _ _ q2 q27 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                           have q122 := Oom.fuse_left _ _ _ _ _ _ q121 q118 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q123 := Oom.fuse_cancel _ _ _ _ _ _ q122 q22 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q124 := Oom.fuse_both _ _ _ _ _ _ q123 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q125 := Oom.fuse_cancel _ _ _ _ _ _ q11 q27 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                           have q126 := Oom.fuse_cancel _ _ _ _ _ _ q125 q118 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q127 := Oom.fuse_both _ _ _ _ _ _ q126 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q128 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q118 (Oom.dot (Int.negSucc 999999999999999999) q27 Oom.dotZ))) (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
                             (shield_eq 1000000000000000000))
                           have q129 := Oom.fuse_pos _ _ _ _ _ _ q127 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q128
                           have q130 := Oom.fuse_neg _ _ _ _ _ _ q124 rfl rfl rfl false false q129
                           have q131 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q120 q130)
                           have q132 := Oom.fuse_pos _ _ _ _ _ _ q30 rfl rfl rfl true _ q116 q131
                           let q134 := Oom.V (shield 1000000000000000000 * c.S)
                           have q136 := fun (q133 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q3 (Oom.dot (Int.negSucc 0) q134 Oom.dotZ)))) => Oom.Laws.V_le _ _ (dp_lower c) (@Oom.Order.restore _ _ _ _
                             (@Oom.Order.step _ _ q134 q3 _ _ rfl) q133)
                           have q137 := Oom.fuse_right _ _ _ _ _ _ q2 q22 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                           have q138 := Oom.fuse_left _ _ _ _ _ _ q137 q134 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q139 := Oom.fuse_cancel _ _ _ _ _ _ q138 q3 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q140 := Oom.fuse_both _ _ _ _ _ _ q139 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q141 := Oom.fuse_cancel _ _ _ _ _ _ q11 q22 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                           have q142 := Oom.fuse_cancel _ _ _ _ _ _ q141 q134 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q143 := Oom.fuse_both _ _ _ _ _ _ q142 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q144 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q134 (Oom.dot (Int.negSucc 999999999999999999) q22 Oom.dotZ))) (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
                             (shield_eq 1000000000000000000))
                           have q145 := Oom.fuse_pos _ _ _ _ _ _ q143 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q144
                           have q146 := Oom.fuse_neg _ _ _ _ _ _ q140 rfl rfl rfl false false q145
                           have q147 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q136 q146)
                           have q148 := Oom.fuse_pos _ _ _ _ _ _ q25 rfl rfl rfl true _ q132 q147
                           have q149 := Oom.C.num _ _ (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true) (@Eq.refl Bool true)
                           have q150 := Oom.fuse_left _ _ _ _ _ _ q2 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q151 := Oom.fuse_cancel _ _ _ _ _ _ q150 (Oom.L (Nat.clog 2 2)) (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q152 := Oom.fuse_both _ _ _ _ _ _ q151 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q153 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q154 := Oom.fuse_both _ _ _ _ _ _ q153 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q155 := Oom.fuse_pos _ _ _ _ _ _ q154 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 1 rfl 0 (@Eq.refl Bool true)))
                           have q156 := Oom.fuse_neg _ _ _ _ _ _ q152 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q155
                           have q157 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 2)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
                             (Oom.eq_le _ _ q149)) q156
                           have q158 := Oom.fuse_left _ _ _ _ _ _ q11 q3 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                           have q159 := Oom.fuse_cancel _ _ _ _ _ _ q158 (Oom.L (Nat.clog 2 2)) (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q160 := Oom.fuse_both _ _ _ _ _ _ q159 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) rfl
                           have q161 := Oom.fuse_pos _ _ _ _ _ _ q160 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q148 (Oom.FM.Forward.toHolds _ _ q157)
                           have q162 := Oom.fuse_left _ _ _ _ _ _ q4 (Oom.L (Nat.clog 2 2)) (Int.ofNat 1) (Int.ofNat 1) rfl
                           let q163 := Oom.L q19
                           have q164 := Oom.fuse_cancel _ _ _ _ _ _ q162 q163 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q165 := Oom.fuse_both _ _ _ _ _ _ q164 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                           have q166 := Oom.fuse_neg _ _ _ _ _ _ q165 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q161
                           let q167 := Nat.clog 2 (c.s ^ shield 400)
                           let q168 := Nat.clog 2 c.E + q167
                           have q169 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q168))
                           have q170 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (Oom.eq_le _ _ (E_eq c)))
                           let q171 := Nat.clog 2 c.T + Nat.clog 2 c.P
                           have q172 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q171))
                           have q173 := Oom.fuse_right _ _ _ _ _ _ q11 q27 (Int.ofNat 4) (Int.ofNat 4) rfl
                           have q174 := Oom.fuse_left _ _ _ _ _ _ q173 q3 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                           let q175 := Oom.L (Nat.clog 2 c.T)
                           have q176 := Oom.fuse_cancel _ _ _ _ _ _ q174 q175 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q177 := Oom.fuse_both _ _ _ _ _ _ q176 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q178 := Oom.fuse_left _ _ _ _ _ _ q21 q27 (Int.ofNat 4) (Int.ofNat 4) rfl
                           have q179 := Oom.fuse_right _ _ _ _ _ _ q178 q22 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999) rfl
                           have q180 := Oom.fuse_cancel _ _ _ _ _ _ q179 q3 (Int.negSucc 9999) (Int.ofNat 1) rfl
                           have q181 := Oom.fuse_both _ _ _ _ _ _ q180 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q182 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9999999999999999999999999999999999999996) (Int.ofNat 1)
                           have q183 := Oom.fuse_right _ _ _ _ _ _ q182 q32 (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                             (Int.negSucc 9999999999999999999999999999999999999995999999999999999999999999999999999999999999999999999999) rfl
                           have q184 := Oom.fuse_cancel _ _ _ _ _ _ q183 q27 (Int.negSucc 9999999999999999999999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q185 := Oom.fuse_both _ _ _ _ _ _ q184 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q186 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9999999999999999999999999999999999999996000000000000000000000000000000000000000000000000000000)
                             (Int.ofNat 9999999999999999999999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000001)
                           have q187 := Oom.fuse_cancel _ _ _ _ _ _ q186 q32 (Int.negSucc 9999999999999999999999999999999999999995999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q188 := @Eq.refl ℤ (Int.negSucc 9999999999999999999999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000)
                           have q189 := Oom.fuse_both _ _ _ _ _ _ q187 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q188
                           have q190 := Oom.fuse_pos _ _ _ _ _ _ q189 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q48
                           have q191 := Oom.fuse_pos _ _ _ _ _ _ q185 rfl rfl rfl true _ q190 q115
                           have q192 := Oom.fuse_both _ _ _ _ _ _ q26 q27 (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999999999999999999995) rfl
                           have q193 := Oom.fuse_cancel _ _ _ _ _ _ q192 q22 (Int.negSucc 9999999999999999999999) (Int.ofNat 1) rfl
                           have q194 := Oom.fuse_both _ _ _ _ _ _ q193 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q195 := Oom.fuse_pos _ _ _ _ _ _ q194 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q191 q131
                           have q196 := Oom.fuse_pos _ _ _ _ _ _ q181 rfl rfl rfl true _ q195 q147
                           have q197 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (Oom.eq_le _ _ (T_eq c)))
                           have q198 := Oom.fuse_right _ _ _ _ _ _ q2 q27 (Int.ofNat 4) (Int.negSucc 3) rfl
                           let q199 := Oom.L (Nat.clog 2 (2 ^ c.dT))
                           have q200 := Oom.fuse_left _ _ _ _ _ _ q198 q199 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q201 := Oom.fuse_cancel _ _ _ _ _ _ q200 q175 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q202 := Oom.fuse_both _ _ _ _ _ _ q201 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q203 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.C.two c.dT))
                           have q204 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.S ^ 4)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
                           have q205 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 4)
                           have q206 := Oom.fuse_right _ _ _ _ _ _ q205 q27 (Int.ofNat 4) (Int.negSucc 0) rfl
                           let q207 := Oom.L c.S
                           have q208 := Oom.fuse_left _ _ _ _ _ _ q206 q207 (Int.ofNat 4) (Int.ofNat 1) rfl
                           let q209 := Oom.L (c.S ^ 4)
                           have q210 := Oom.fuse_cancel _ _ _ _ _ _ q208 q209 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q211 := Oom.fuse_both _ _ _ _ _ _ q210 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q212 := Oom.fuse_right _ _ _ _ _ _ q2 q27 (Int.ofNat 1) (Int.negSucc 0) rfl
                           let q213 := Oom.L (2 ^ c.dS)
                           have q214 := Oom.fuse_left _ _ _ _ _ _ q212 q213 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q215 := Oom.fuse_cancel _ _ _ _ _ _ q214 q207 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q216 := Oom.fuse_both _ _ _ _ _ _ q215 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q217 := Oom.fuse_cancel _ _ _ _ _ _ q11 q27 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q218 := Oom.fuse_cancel _ _ _ _ _ _ q217 q213 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q219 := Oom.fuse_both _ _ _ _ _ _ q218 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q220 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q213 (Oom.dot (Int.ofNat 1) q27 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dS)))
                           have q221 := Oom.fuse_pos _ _ _ _ _ _ q219 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q220
                           have q222 := Oom.fuse_neg _ _ _ _ _ _ q216 rfl rfl rfl false false q221
                           have q223 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q207 (Oom.dot (Int.ofNat 1) q213 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (S_eq c))) q222
                           have q224 := Oom.fuse_cancel _ _ _ _ _ _ q217 q207 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q225 := Oom.fuse_both _ _ _ _ _ _ q224 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q226 := Oom.fuse_pos _ _ _ _ _ _ q225 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q223)
                           have q227 := Oom.fuse_neg _ _ _ _ _ _ q211 rfl rfl rfl false false q226
                           have q228 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 1)
                           have q229 := Oom.fuse_right _ _ _ _ _ _ q228 q32 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 3999999999999999999999999999999999999999999999999999999) rfl
                           have q230 := Oom.fuse_cancel _ _ _ _ _ _ q229 q27 (Int.negSucc 3) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q231 := Oom.fuse_both _ _ _ _ _ _ q230 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q232 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4000000000000000000000000000000000000000000000000000000) (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000001)
                           have q233 := Oom.fuse_cancel _ _ _ _ _ _ q232 q32 (Int.negSucc 3999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q234 := @Eq.refl ℤ (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000000)
                           have q235 := Oom.fuse_both _ _ _ _ _ _ q233 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q234
                           have q236 := Oom.fuse_pos _ _ _ _ _ _ q235 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q48
                           have q237 := Oom.fuse_pos _ _ _ _ _ _ q231 rfl rfl rfl true _ q236 q115
                           have q238 := Oom.fuse_cancel _ _ _ _ _ _ q198 q209 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q239 := Oom.fuse_both _ _ _ _ _ _ q238 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                           have q240 := Oom.fuse_neg _ _ _ _ _ _ q239 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q237
                           have q241 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q209 (Oom.dot (Int.ofNat 4) q207 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                             (Int.negSucc 0) q209 Oom.dotZ))) _ q204 q227 q240
                           have q242 := Oom.fuse_cancel _ _ _ _ _ _ q11 q27 (Int.negSucc 3) (Int.ofNat 4) rfl
                           have q243 := Oom.fuse_cancel _ _ _ _ _ _ q242 q209 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q244 := Oom.fuse_both _ _ _ _ _ _ q243 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q245 := Oom.fuse_pos _ _ _ _ _ _ q244 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q241)
                           have q246 := Oom.fuse_left _ _ _ _ _ _ q198 q209 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q247 := Oom.fuse_cancel _ _ _ _ _ _ q246 (Oom.L c.dT) (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q248 := Oom.fuse_both _ _ _ _ _ _ q247 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q249 := Oom.fuse_neg _ _ _ _ _ _ q248 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q245
                           have q250 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.dT) (Oom.dot (Int.ofNat 1) q209 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                             (dT_eq c))) q249
                           have q251 := Oom.fuse_cancel _ _ _ _ _ _ q242 (Oom.L c.dT) (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q252 := Oom.fuse_both _ _ _ _ _ _ q251 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q253 := Oom.fuse_pos _ _ _ _ _ _ q252 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q250)
                           have q254 := Oom.fuse_left _ _ _ _ _ _ q198 (Oom.L c.dT) (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q255 := Oom.fuse_cancel _ _ _ _ _ _ q254 q199 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q256 := Oom.fuse_both _ _ _ _ _ _ q255 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q257 := Oom.fuse_neg _ _ _ _ _ _ q256 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q253
                           have q258 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q199 (Oom.dot (Int.ofNat 1) (Oom.L c.dT) Oom.dotZ)))) _ q203 q257
                           have q259 := Oom.fuse_cancel _ _ _ _ _ _ q242 q199 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q260 := Oom.fuse_both _ _ _ _ _ _ q259 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q261 := Oom.fuse_pos _ _ _ _ _ _ q260 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q258)
                           have q262 := Oom.fuse_neg _ _ _ _ _ _ q202 rfl rfl rfl false false q261
                           have q263 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q175 (Oom.dot (Int.ofNat 1) q199 Oom.dotZ)))) _ q197 q262
                           have q264 := Oom.fuse_pos _ _ _ _ _ _ q177 rfl rfl rfl true _ q196 (Oom.FM.Forward.toHolds _ _ q263)
                           have q265 := Oom.fuse_left _ _ _ _ _ _ q4 q175 (Int.ofNat 1) (Int.ofNat 1) rfl
                           let q266 := Oom.L q171
                           have q267 := Oom.fuse_cancel _ _ _ _ _ _ q265 q266 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q268 := Oom.fuse_both _ _ _ _ _ _ q267 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q269 := Oom.fuse_neg _ _ _ _ _ _ q268 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q264
                           have q270 := Oom.Laws.L_leRow _ _ (@Oom.Push.cLog _ _ (@Oom.eq_le _ _ (@P_eq c)))
                           let q271 := 2 ^ c.h
                           let q272 := Nat.clog 2 q271
                           let q273 := q272 + Nat.clog 2 c.h
                           have q274 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q273))
                           have q275 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.C.two c.h))
                           let q276 := c.p ^ shield 10000
                           have q277 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ q276) _ (shield_eq 10000) (@Eq.refl Bool true)
                           have q278 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 10000)
                           have q279 := Oom.fuse_right _ _ _ _ _ _ q278 q3 (Int.ofNat 10000) (Int.negSucc 0) rfl
                           let q280 := Oom.L c.p
                           have q281 := Oom.fuse_left _ _ _ _ _ _ q279 q280 (Int.ofNat 10000) (Int.ofNat 1) rfl
                           let q282 := Oom.L q276
                           have q283 := Oom.fuse_cancel _ _ _ _ _ _ q281 q282 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q284 := Oom.fuse_both _ _ _ _ _ _ q283 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q285 := Oom.fuse_right _ _ _ _ _ _ q2 q3 (Int.ofNat 1) (Int.negSucc 0) rfl
                           let q286 := Oom.L (2 ^ c.dp)
                           have q287 := Oom.fuse_left _ _ _ _ _ _ q285 q286 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q288 := Oom.fuse_cancel _ _ _ _ _ _ q287 q280 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q289 := Oom.fuse_both _ _ _ _ _ _ q288 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q290 := Oom.fuse_cancel _ _ _ _ _ _ q11 q3 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q291 := Oom.fuse_cancel _ _ _ _ _ _ q290 q286 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q292 := Oom.fuse_both _ _ _ _ _ _ q291 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q293 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q286 (Oom.dot (Int.ofNat 1) q3 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dp)))
                           have q294 := Oom.fuse_pos _ _ _ _ _ _ q292 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q293
                           have q295 := Oom.fuse_neg _ _ _ _ _ _ q289 rfl rfl rfl false false q294
                           have q296 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q280 (Oom.dot (Int.ofNat 1) q286 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (p_eq c))) q295
                           have q297 := Oom.fuse_cancel _ _ _ _ _ _ q290 q280 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q298 := Oom.fuse_both _ _ _ _ _ _ q297 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q299 := Oom.fuse_pos _ _ _ _ _ _ q298 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q296)
                           have q300 := Oom.fuse_neg _ _ _ _ _ _ q284 rfl rfl rfl false false q299
                           have q301 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                             (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                           have q302 := Oom.fuse_cancel _ _ _ _ _ _ q301 q32 (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q303 := @Eq.refl ℤ (Int.negSucc 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                           have q304 := Oom.fuse_both _ _ _ _ _ _ q302 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q303
                           have q305 := Oom.fuse_pos _ _ _ _ _ _ q304 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q48
                           have q306 := Oom.fuse_both _ _ _ _ _ _ q34 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                           have q307 := Oom.fuse_pos _ _ _ _ _ _ q306 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q305 q115
                           have q308 := Oom.fuse_both _ _ _ _ _ _ q29 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                           have q309 := Oom.fuse_pos _ _ _ _ _ _ q308 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q307 q131
                           have q310 := Oom.fuse_both _ _ _ _ _ _ q24 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                           have q311 := Oom.fuse_pos _ _ _ _ _ _ q310 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q309 q147
                           have q312 := Oom.fuse_cancel _ _ _ _ _ _ q4 q282 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q313 := Oom.fuse_both _ _ _ _ _ _ q312 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                           have q314 := Oom.fuse_neg _ _ _ _ _ _ q313 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q311
                           let q315 := Oom.dot (Int.negSucc 0) q282 Oom.dotZ
                           have q316 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q282 (Oom.dot (Int.ofNat 10000) q280 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                             (Int.negSucc 0) Oom.dotU q315)) _ q277 q300 q314
                           have q317 := Oom.fuse_cancel _ _ _ _ _ _ q12 q282 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q318 := Oom.fuse_both _ _ _ _ _ _ q317 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q319 := Oom.fuse_pos _ _ _ _ _ _ q318 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q316)
                           have q320 := Oom.fuse_left _ _ _ _ _ _ q4 q282 (Int.ofNat 1) (Int.ofNat 1) rfl
                           let q321 := Oom.L c.h
                           have q322 := Oom.fuse_cancel _ _ _ _ _ _ q320 q321 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q323 := Oom.fuse_both _ _ _ _ _ _ q322 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q324 := Oom.fuse_neg _ _ _ _ _ _ q323 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q319
                           have q325 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q321 (Oom.dot (Int.ofNat 1) q282 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (h_eq c))) q324
                           have q326 := Oom.fuse_cancel _ _ _ _ _ _ q12 q321 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q327 := Oom.fuse_both _ _ _ _ _ _ q326 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q328 := Oom.fuse_pos _ _ _ _ _ _ q327 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q325)
                           have q329 := Oom.fuse_left _ _ _ _ _ _ q4 q321 (Int.ofNat 1) (Int.ofNat 1) rfl
                           let q330 := Oom.L q272
                           have q331 := Oom.fuse_cancel _ _ _ _ _ _ q329 q330 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q332 := Oom.fuse_both _ _ _ _ _ _ q331 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q333 := Oom.fuse_neg _ _ _ _ _ _ q332 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q328
                           have q334 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q330 (Oom.dot (Int.ofNat 1) q321 Oom.dotZ)))) _ q275 q333
                           have q335 := Oom.fuse_cancel _ _ _ _ _ _ q12 q330 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q336 := Oom.fuse_both _ _ _ _ _ _ q335 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q337 := Oom.fuse_pos _ _ _ _ _ _ q336 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q334)
                           have q338 := Oom.fuse_left _ _ _ _ _ _ q4 q330 (Int.ofNat 1) (Int.ofNat 1) rfl
                           let q339 := Oom.L q273
                           have q340 := Oom.fuse_cancel _ _ _ _ _ _ q338 q339 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q341 := Oom.fuse_both _ _ _ _ _ _ q340 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q342 := Oom.fuse_neg _ _ _ _ _ _ q341 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q337
                           have q343 := Oom.fuse_right _ _ _ _ _ _ q11 q27 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q344 := Oom.fuse_left _ _ _ _ _ _ q343 q3 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                           let q345 := Oom.L c.M
                           have q346 := Oom.fuse_right _ _ _ _ _ _ q344 q345 (Int.ofNat 1) (Int.ofNat 1) rfl
                           let q347 := Oom.L (Nat.clog 2 c.h)
                           have q348 := Oom.fuse_cancel _ _ _ _ _ _ q346 q347 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q349 := Oom.fuse_both _ _ _ _ _ _ q348 Oom.dotU (Int.ofNat 0) (Int.ofNat 14) (Int.ofNat 14) rfl
                           have q350 := Oom.fuse_right _ _ _ _ _ _ q11 q32 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q351 := Oom.fuse_left _ _ _ _ _ _ q350 q27 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q352 := Oom.fuse_left _ _ _ _ _ _ q351 q3 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                           have q353 := Oom.fuse_cancel _ _ _ _ _ _ q352 q345 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q354 := Oom.fuse_both _ _ _ _ _ _ q353 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) rfl
                           have q355 := Oom.fuse_left _ _ _ _ _ _ q21 q32 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q356 := Oom.fuse_left _ _ _ _ _ _ q355 q27 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q357 := Oom.fuse_right _ _ _ _ _ _ q356 q22 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999) rfl
                           have q358 := Oom.fuse_cancel _ _ _ _ _ _ q357 q3 (Int.negSucc 9999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q359 := Oom.fuse_both _ _ _ _ _ _ q358 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) rfl
                           have q360 := Oom.fuse_left _ _ _ _ _ _ q26 q32 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q361 := Oom.fuse_both _ _ _ _ _ _ q360 q27 (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999999999999999999998) rfl
                           have q362 := Oom.fuse_cancel _ _ _ _ _ _ q361 q22 (Int.negSucc 9999999999999999999999) (Int.ofNat 1) rfl
                           have q363 := Oom.fuse_both _ _ _ _ _ _ q362 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) (@Eq.refl ℤ (Int.ofNat 14))
                           have q364 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9999999999999999999999999999999999999999) (Int.ofNat 1)
                           have q365 := Oom.fuse_both _ _ _ _ _ _ q364 q32 (Int.ofNat 1) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                             (Int.negSucc 9999999999999999999999999999999999999998999999999999999999999999999999999999999999999999999998) rfl
                           have q366 := Oom.fuse_cancel _ _ _ _ _ _ q365 q27 (Int.negSucc 9999999999999999999999999999999999999998) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q367 := Oom.fuse_both _ _ _ _ _ _ q366 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) (@Eq.refl ℤ (Int.ofNat 14))
                           have q368 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9999999999999999999999999999999999999998999999999999999999999999999999999999999999999999999999)
                             (Int.ofNat 9999999999999999999999999999999999999998999999999999999999999999999999999999999999999999999998999999999999999986)
                           have q369 := Oom.fuse_cancel _ _ _ _ _ _ q368 q32 (Int.negSucc 9999999999999999999999999999999999999998999999999999999999999999999999999999999999999999999998) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q370 := @Eq.refl ℤ (Int.negSucc 9999999999999999999999999999999999999998999999999999999999999999999999999999999999999999999998999999999999999985)
                           have q371 := Oom.fuse_both _ _ _ _ _ _ q369 Oom.dotU (Int.ofNat 14) (Int.negSucc 999999999999999999) (Int.negSucc 0) q370
                           have q372 := Oom.fuse_pos _ _ _ _ _ _ q371 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q48
                           have q373 := Oom.fuse_pos _ _ _ _ _ _ q367 rfl rfl rfl true _ q372 q115
                           have q374 := Oom.fuse_pos _ _ _ _ _ _ q363 rfl rfl rfl true _ q373 q131
                           have q375 := Oom.fuse_pos _ _ _ _ _ _ q359 rfl rfl rfl true _ q374 q147
                           have q376 := Oom.fuse_right _ _ _ _ _ _ q2 q32 (Int.ofNat 1) (Int.negSucc 0) rfl
                           let q377 := Oom.L (2 ^ c.M)
                           have q378 := Oom.fuse_left _ _ _ _ _ _ q376 q377 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q379 := Oom.fuse_cancel _ _ _ _ _ _ q378 q345 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q380 := Oom.fuse_both _ _ _ _ _ _ q379 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q381 := Oom.fuse_cancel _ _ _ _ _ _ q11 q32 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q382 := Oom.fuse_cancel _ _ _ _ _ _ q381 q377 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q383 := Oom.fuse_both _ _ _ _ _ _ q382 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q384 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q377 (Oom.dot (Int.ofNat 1) q32 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.M)))
                           have q385 := Oom.fuse_pos _ _ _ _ _ _ q383 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q384
                           have q386 := Oom.fuse_neg _ _ _ _ _ _ q380 rfl rfl rfl false false q385
                           have q387 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q345 (Oom.dot (Int.ofNat 1) q377 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (M_upper c)) q386
                           have q388 := Oom.fuse_pos _ _ _ _ _ _ q354 rfl rfl rfl true _ q375 (Oom.FM.Forward.toHolds _ _ q387)
                           have q389 := Oom.fuse_right _ _ _ _ _ _ q212 q345 (Int.ofNat 1) (Int.negSucc 0) rfl
                           let q390 := Oom.L (Nat.clog 2 q276)
                           have q391 := Oom.fuse_left _ _ _ _ _ _ q389 q390 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q392 := Oom.fuse_cancel _ _ _ _ _ _ q391 q347 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q393 := Oom.fuse_both _ _ _ _ _ _ q392 Oom.dotU (Int.ofNat 0) (Int.ofNat 14) (Int.negSucc 13) (@Eq.refl ℤ (Int.negSucc 13))
                           let q395 := Oom.L (Nat.clog 2 c.p * shield 10000)
                           let q396 := Oom.L (Nat.clog 2 c.p)
                           have q399 := fun (q394 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q395 (Oom.dot (Int.ofNat 1) (Oom.L (shield 10000)) (Oom.dot (Int.ofNat 1) q396 Oom.dotZ))))) (q397 : Oom.Miss false
                             (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q395 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q395 _ _ _
                             (@Oom.Order.step _ _ q396 _ _ _ rfl) rfl) q394) q397
                           have q400 := Oom.fuse_left _ _ _ _ _ _ q389 q396 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q401 := Oom.fuse_left _ _ _ _ _ _ q400 (Oom.L (shield 10000)) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                           have q402 := Oom.fuse_cancel _ _ _ _ _ _ q401 q395 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q403 := Oom.fuse_both _ _ _ _ _ _ q402 Oom.dotU (Int.ofNat 0) (Int.ofNat 14) (Int.negSucc 13) (@Eq.refl ℤ (Int.negSucc 13))
                           have q404 := Oom.fuse_left _ _ _ _ _ _ q11 q27 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q405 := Oom.fuse_left _ _ _ _ _ _ q404 q345 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q406 := Oom.fuse_left _ _ _ _ _ _ q405 q396 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q407 := Oom.fuse_cancel _ _ _ _ _ _ q406 (Oom.L (shield 10000)) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q408 := Oom.fuse_both _ _ _ _ _ _ q407 Oom.dotU (Int.negSucc 13) (Int.ofNat 14) (Int.ofNat 0) rfl
                           have q409 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (Oom.eq_le _ _ (p_eq c)))
                           have q410 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.C.two c.dp))
                           let q412 := Oom.L (c.M * c.S)
                           have q414 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (c.M * c.S))
                           have q416 := fun (q411 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q412 (Oom.dot (Int.ofNat 1) q207 (Oom.dot (Int.ofNat 1) q345 Oom.dotZ))))) (q413 : Oom.Miss false (Oom.dot
                             (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q412 Oom.dotZ))) => And.left q414 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q412 _ _ _ (@Oom.Order.step _ _ q345 q207 _ _ rfl) rfl) q411) q413
                           have q417 := Oom.fuse_cancel _ _ _ _ _ _ q212 q345 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q418 := Oom.fuse_left _ _ _ _ _ _ q417 q207 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q419 := Oom.fuse_cancel _ _ _ _ _ _ q418 q412 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q420 := Oom.fuse_both _ _ _ _ _ _ q419 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q421 := Oom.fuse_neg _ _ _ _ _ _ q420 rfl rfl rfl false false q226
                           have q422 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 20)
                           have q423 := Oom.fuse_right _ _ _ _ _ _ q422 q32 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 49999999999999999999999999999999999999999999999999999) rfl
                           have q424 := Oom.fuse_cancel _ _ _ _ _ _ q423 q27 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q425 := Oom.fuse_both _ _ _ _ _ _ q424 Oom.dotU (Int.negSucc 59) (Int.ofNat 0) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 59))
                           have q426 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 50000000000000000000000000000000000000000000000000000) (Int.ofNat 50000000000000000000000000000000000000000000000000000000000000000000003)
                           have q427 := Oom.fuse_cancel _ _ _ _ _ _ q426 q32 (Int.negSucc 49999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q428 := @Eq.refl ℤ (Int.negSucc 50000000000000000000000000000000000000000000000000000000000000000000002)
                           have q429 := Oom.fuse_both _ _ _ _ _ _ q427 Oom.dotU (Int.negSucc 2) (Int.negSucc 999999999999999999) (Int.negSucc 0) q428
                           have q430 := Oom.fuse_pos _ _ _ _ _ _ q429 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q48
                           have q431 := Oom.fuse_pos _ _ _ _ _ _ q425 rfl rfl rfl true _ q430 q115
                           have q434 := fun (q432 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q345 (Oom.dot (Int.negSucc 0) (Oom.L (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (M_lower c)
                             (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q345 _ _ rfl) q432)
                           have q435 := Oom.fuse_left _ _ _ _ _ _ q2 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q436 := Oom.fuse_cancel _ _ _ _ _ _ q435 q345 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q437 := Oom.fuse_both _ _ _ _ _ _ q436 Oom.dotU (Int.ofNat 0) (Int.negSucc 58) (Int.ofNat 59) (@Eq.refl ℤ (Int.ofNat 59))
                           have q438 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q439 := Oom.fuse_both _ _ _ _ _ _ q438 Oom.dotU (Int.ofNat 59) (Int.negSucc 58) (Int.ofNat 0) rfl
                           have q440 := Oom.Laws.L_num_lo _ _ (shield_eq 1000000000000000000) 59 rfl
                           have q441 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 58) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 1000000000000000000)) Oom.dotZ)) q440
                           have q442 := Oom.fuse_pos _ _ _ _ _ _ q439 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q441
                           have q443 := Oom.fuse_neg _ _ _ _ _ _ q437 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q442
                           have q444 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q434 q443)
                           have q445 := Oom.fuse_cancel _ _ _ _ _ _ q404 q345 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q446 := Oom.fuse_both _ _ _ _ _ _ q445 Oom.dotU (Int.negSucc 0) (Int.negSucc 58) (Int.negSucc 59) rfl
                           have q447 := Oom.fuse_pos _ _ _ _ _ _ q446 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q431 q444
                           have q448 := Oom.fuse_cancel _ _ _ _ _ _ q389 q412 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q449 := Oom.fuse_both _ _ _ _ _ _ q448 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q450 := Oom.fuse_neg _ _ _ _ _ _ q449 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q447
                           have q451 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q416 q421 q450)
                           have q452 := Oom.fuse_cancel _ _ _ _ _ _ q217 q345 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q453 := Oom.fuse_cancel _ _ _ _ _ _ q452 q412 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q454 := Oom.fuse_both _ _ _ _ _ _ q453 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q455 := Oom.fuse_pos _ _ _ _ _ _ q454 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q451
                           have q456 := Oom.fuse_left _ _ _ _ _ _ q389 q412 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q457 := Oom.fuse_cancel _ _ _ _ _ _ q456 (Oom.L c.dp) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q458 := Oom.fuse_both _ _ _ _ _ _ q457 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q459 := Oom.fuse_neg _ _ _ _ _ _ q458 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q455
                           have q460 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.dp) (Oom.dot (Int.ofNat 1) q412 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                             (dp_eq c))) q459
                           have q461 := Oom.fuse_cancel _ _ _ _ _ _ q452 (Oom.L c.dp) (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q462 := Oom.fuse_both _ _ _ _ _ _ q461 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q463 := Oom.fuse_pos _ _ _ _ _ _ q462 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q460)
                           have q464 := Oom.fuse_left _ _ _ _ _ _ q389 (Oom.L c.dp) (Int.ofNat 1) (Int.ofNat 1) rfl
                           let q465 := Oom.L (Nat.clog 2 (2 ^ c.dp))
                           have q466 := Oom.fuse_cancel _ _ _ _ _ _ q464 q465 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q467 := Oom.fuse_both _ _ _ _ _ _ q466 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q468 := Oom.fuse_neg _ _ _ _ _ _ q467 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q463
                           have q469 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q465 (Oom.dot (Int.ofNat 1) (Oom.L c.dp) Oom.dotZ)))) _ q410 q468
                           have q470 := Oom.fuse_cancel _ _ _ _ _ _ q452 q465 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q471 := Oom.fuse_both _ _ _ _ _ _ q470 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q472 := Oom.fuse_pos _ _ _ _ _ _ q471 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q469)
                           have q473 := Oom.fuse_left _ _ _ _ _ _ q389 q465 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q474 := Oom.fuse_cancel _ _ _ _ _ _ q473 q396 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q475 := Oom.fuse_both _ _ _ _ _ _ q474 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q476 := Oom.fuse_neg _ _ _ _ _ _ q475 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q472
                           have q477 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q396 (Oom.dot (Int.ofNat 1) q465 Oom.dotZ)))) _ q409 q476
                           have q478 := Oom.fuse_cancel _ _ _ _ _ _ q452 q396 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q479 := Oom.fuse_both _ _ _ _ _ _ q478 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q480 := Oom.fuse_pos _ _ _ _ _ _ q479 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q477)
                           have q481 := Oom.fuse_pos _ _ _ _ _ _ q408 rfl rfl rfl true _ q480 (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 10000 (shield_eq 10000) 14 (@Eq.refl Bool true)))
                           have q482 := Oom.fuse_neg _ _ _ _ _ _ q403 rfl rfl rfl false false q481
                           have q483 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2)
                           have q484 := Oom.fuse_right _ _ _ _ _ _ q483 q32 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 499999999999999999999999999999999999999999999999999999) rfl
                           have q485 := Oom.fuse_cancel _ _ _ _ _ _ q484 q27 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q486 := Oom.fuse_both _ _ _ _ _ _ q485 Oom.dotU (Int.negSucc 73) (Int.ofNat 0) (Int.negSucc 36) (@Eq.refl ℤ (Int.negSucc 73))
                           have q487 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 500000000000000000000000000000000000000000000000000000) (Int.ofNat 500000000000000000000000000000000000000000000000000000000000000000000037)
                           have q488 := Oom.fuse_cancel _ _ _ _ _ _ q487 q32 (Int.negSucc 499999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q489 := @Eq.refl ℤ (Int.negSucc 500000000000000000000000000000000000000000000000000000000000000000000036)
                           have q490 := Oom.fuse_both _ _ _ _ _ _ q488 Oom.dotU (Int.negSucc 36) (Int.negSucc 999999999999999999) (Int.negSucc 0) q489
                           have q491 := Oom.fuse_pos _ _ _ _ _ _ q490 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q48
                           have q492 := Oom.fuse_pos _ _ _ _ _ _ q486 rfl rfl rfl true _ q491 q115
                           have q493 := Oom.fuse_both _ _ _ _ _ _ q445 Oom.dotU (Int.negSucc 14) (Int.negSucc 58) (Int.negSucc 73) rfl
                           have q494 := Oom.fuse_pos _ _ _ _ _ _ q493 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q492 q444
                           have q495 := Oom.fuse_cancel _ _ _ _ _ _ q389 q395 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q496 := Oom.fuse_both _ _ _ _ _ _ q495 Oom.dotU (Int.negSucc 0) (Int.ofNat 14) (Int.negSucc 14) (@Eq.refl ℤ (Int.negSucc 14))
                           have q497 := Oom.fuse_neg _ _ _ _ _ _ q496 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q494
                           have q498 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q399 q482 q497)
                           have q499 := Oom.fuse_cancel _ _ _ _ _ _ q452 q395 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q500 := Oom.fuse_both _ _ _ _ _ _ q499 Oom.dotU (Int.negSucc 13) (Int.ofNat 14) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q501 := Oom.fuse_pos _ _ _ _ _ _ q500 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q498
                           have q502 := Oom.fuse_left _ _ _ _ _ _ q389 q395 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q503 := Oom.fuse_cancel _ _ _ _ _ _ q502 q390 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q504 := Oom.fuse_both _ _ _ _ _ _ q503 Oom.dotU (Int.ofNat 0) (Int.ofNat 14) (Int.negSucc 13) (@Eq.refl ℤ (Int.negSucc 13))
                           have q505 := Oom.fuse_neg _ _ _ _ _ _ q504 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q501
                           have q506 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q390 (Oom.dot (Int.ofNat 1) q395 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.C.pow _ _)) q505
                           have q507 := Oom.fuse_cancel _ _ _ _ _ _ q452 q390 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q508 := Oom.fuse_both _ _ _ _ _ _ q507 Oom.dotU (Int.negSucc 13) (Int.ofNat 14) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q509 := Oom.fuse_pos _ _ _ _ _ _ q508 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q506)
                           have q510 := Oom.fuse_neg _ _ _ _ _ _ q393 rfl rfl rfl false false q509
                           have q511 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q347 (Oom.dot (Int.ofNat 1) q390 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.Push.cLog _ q276
                             (Oom.eq_le _ _ (h_eq c)))) q510
                           have q512 := Oom.fuse_pos _ _ _ _ _ _ q349 rfl rfl rfl true _ q388 (Oom.FM.Forward.toHolds _ _ q511)
                           have q513 := Oom.fuse_left _ _ _ _ _ _ q4 q347 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q514 := Oom.fuse_cancel _ _ _ _ _ _ q513 q339 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q515 := Oom.fuse_both _ _ _ _ _ _ q514 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q516 := Oom.fuse_neg _ _ _ _ _ _ q515 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q512
                           have q517 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q339 (Oom.dot (Int.ofNat 1) q330 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                             (Int.negSucc 0) q339 (Oom.dot (Int.ofNat 1) q347 Oom.dotZ)))) _ q274 q342 q516
                           have q518 := Oom.fuse_cancel _ _ _ _ _ _ q12 q339 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q519 := Oom.fuse_both _ _ _ _ _ _ q518 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                           have q520 := Oom.fuse_pos _ _ _ _ _ _ q519 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q517)
                           have q521 := Oom.fuse_left _ _ _ _ _ _ q4 q339 (Int.ofNat 1) (Int.ofNat 1) rfl
                           let q522 := q271 * c.h
                           let q523 := Oom.L (Nat.clog 2 q522)
                           have q524 := Oom.fuse_cancel _ _ _ _ _ _ q521 q523 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q525 := Oom.fuse_both _ _ _ _ _ _ q524 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q526 := Oom.fuse_neg _ _ _ _ _ _ q525 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q520
                           have q527 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q523 (Oom.dot (Int.ofNat 1) q339 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.C.mul _ _)) q526
                           have q528 := Oom.fuse_cancel _ _ _ _ _ _ q12 q523 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q529 := Oom.fuse_both _ _ _ _ _ _ q528 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                           have q530 := Oom.fuse_pos _ _ _ _ _ _ q529 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q527)
                           have q531 := Oom.fuse_left _ _ _ _ _ _ q4 q523 (Int.ofNat 1) (Int.ofNat 1) rfl
                           let q532 := q522 / c.s ^ 4
                           let q533 := Oom.L (Nat.clog 2 q532)
                           have q534 := Oom.fuse_cancel _ _ _ _ _ _ q531 q533 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q535 := Oom.fuse_both _ _ _ _ _ _ q534 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q536 := Oom.fuse_neg _ _ _ _ _ _ q535 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q530
                           have q537 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q533 (Oom.dot (Int.ofNat 1) q523 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.C.div _ _)) q536
                           have q538 := Oom.fuse_cancel _ _ _ _ _ _ q12 q533 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q539 := Oom.fuse_both _ _ _ _ _ _ q538 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                           have q540 := Oom.fuse_pos _ _ _ _ _ _ q539 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q537)
                           have q541 := Oom.fuse_left _ _ _ _ _ _ q4 q533 (Int.ofNat 1) (Int.ofNat 1) rfl
                           let q542 := Oom.L (Nat.clog 2 c.P)
                           have q543 := Oom.fuse_cancel _ _ _ _ _ _ q541 q542 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q544 := Oom.fuse_both _ _ _ _ _ _ q543 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q545 := Oom.fuse_neg _ _ _ _ _ _ q544 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q540
                           have q546 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q542 (Oom.dot (Int.ofNat 1) q533 Oom.dotZ)))) _ q270 q545
                           have q547 := Oom.fuse_cancel _ _ _ _ _ _ q12 q542 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q548 := Oom.fuse_both _ _ _ _ _ _ q547 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                           have q549 := Oom.fuse_pos _ _ _ _ _ _ q548 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q546)
                           have q550 := Oom.fuse_left _ _ _ _ _ _ q4 q542 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q551 := Oom.fuse_cancel _ _ _ _ _ _ q550 q266 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q552 := Oom.fuse_both _ _ _ _ _ _ q551 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q553 := Oom.fuse_neg _ _ _ _ _ _ q552 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q549
                           have q554 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q266 (Oom.dot (Int.ofNat 1) q175 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                             (Int.negSucc 0) q266 (Oom.dot (Int.ofNat 1) q542 Oom.dotZ)))) _ q172 q269 q553
                           have q555 := Oom.fuse_cancel _ _ _ _ _ _ q12 q266 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q556 := Oom.fuse_both _ _ _ _ _ _ q555 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                           have q557 := Oom.fuse_pos _ _ _ _ _ _ q556 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q554)
                           have q558 := Oom.fuse_left _ _ _ _ _ _ q4 q266 (Int.ofNat 1) (Int.ofNat 1) rfl
                           let q559 := Oom.L (Nat.clog 2 (c.T * c.P))
                           have q560 := Oom.fuse_cancel _ _ _ _ _ _ q558 q559 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q561 := Oom.fuse_both _ _ _ _ _ _ q560 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                           have q562 := Oom.fuse_neg _ _ _ _ _ _ q561 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q557
                           have q563 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q559 (Oom.dot (Int.ofNat 1) q266 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.C.mul _ _)) q562
                           have q564 := Oom.fuse_cancel _ _ _ _ _ _ q12 q559 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q565 := Oom.fuse_both _ _ _ _ _ _ q564 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q566 := Oom.fuse_pos _ _ _ _ _ _ q565 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q563)
                           have q567 := Oom.fuse_left _ _ _ _ _ _ q4 q559 (Int.ofNat 1) (Int.ofNat 1) rfl
                           let q568 := Oom.L (Nat.clog 2 c.E)
                           have q569 := Oom.fuse_cancel _ _ _ _ _ _ q567 q568 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q570 := Oom.fuse_both _ _ _ _ _ _ q569 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                           have q571 := Oom.fuse_neg _ _ _ _ _ _ q570 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q566
                           have q572 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q568 (Oom.dot (Int.ofNat 1) q559 Oom.dotZ)))) _ q170 q571
                           have q573 := Oom.fuse_cancel _ _ _ _ _ _ q12 q568 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q574 := Oom.fuse_both _ _ _ _ _ _ q573 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                           have q575 := Oom.fuse_pos _ _ _ _ _ _ q574 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q572)
                           have q576 := Oom.fuse_left _ _ _ _ _ _ q4 q568 (Int.ofNat 1) (Int.ofNat 1) rfl
                           let q577 := Oom.L q168
                           have q578 := Oom.fuse_cancel _ _ _ _ _ _ q576 q577 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q579 := Oom.fuse_both _ _ _ _ _ _ q578 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                           have q580 := Oom.fuse_neg _ _ _ _ _ _ q579 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q575
                           have q581 := Oom.fuse_left _ _ _ _ _ _ q21 q27 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q582 := Oom.fuse_right _ _ _ _ _ _ q581 q22 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999) rfl
                           have q583 := Oom.fuse_cancel _ _ _ _ _ _ q582 q3 (Int.negSucc 9999) (Int.ofNat 1) rfl
                           have q584 := Oom.fuse_both _ _ _ _ _ _ q583 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) (@Eq.refl ℤ (Int.ofNat 7))
                           have q585 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9999999999999999999999999999999999999999000000000000000000000000000000000000000000000000000000)
                             (Int.ofNat 9999999999999999999999999999999999999998999999999999999999999999999999999999999999999999999999999999999999999993)
                           have q586 := Oom.fuse_cancel _ _ _ _ _ _ q585 q32 (Int.negSucc 9999999999999999999999999999999999999998999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q587 := @Eq.refl ℤ (Int.negSucc 9999999999999999999999999999999999999998999999999999999999999999999999999999999999999999999999999999999999999992)
                           have q588 := Oom.fuse_both _ _ _ _ _ _ q586 Oom.dotU (Int.ofNat 7) (Int.negSucc 999999999999999999) (Int.negSucc 0) q587
                           have q589 := Oom.fuse_pos _ _ _ _ _ _ q588 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q48
                           have q590 := Oom.fuse_right _ _ _ _ _ _ q364 q32 (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                             (Int.negSucc 9999999999999999999999999999999999999998999999999999999999999999999999999999999999999999999999) rfl
                           have q591 := Oom.fuse_cancel _ _ _ _ _ _ q590 q27 (Int.negSucc 9999999999999999999999999999999999999998) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q592 := Oom.fuse_both _ _ _ _ _ _ q591 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) (@Eq.refl ℤ (Int.ofNat 7))
                           have q593 := Oom.fuse_pos _ _ _ _ _ _ q592 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q589 q115
                           have q594 := Oom.fuse_both _ _ _ _ _ _ q26 q27 (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999999999999999999998) rfl
                           have q595 := Oom.fuse_cancel _ _ _ _ _ _ q594 q22 (Int.negSucc 9999999999999999999999) (Int.ofNat 1) rfl
                           have q596 := Oom.fuse_both _ _ _ _ _ _ q595 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) (@Eq.refl ℤ (Int.ofNat 7))
                           have q597 := Oom.fuse_pos _ _ _ _ _ _ q596 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q593 q131
                           have q598 := Oom.fuse_pos _ _ _ _ _ _ q584 rfl rfl rfl true _ q597 q147
                           let q600 := Oom.L (Nat.clog 2 c.s * shield 400)
                           let q601 := Oom.L (Nat.clog 2 c.s)
                           have q604 := fun (q599 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q600 (Oom.dot (Int.ofNat 1) (Oom.L (shield 400)) (Oom.dot (Int.ofNat 1) q601 Oom.dotZ))))) (q602 : Oom.Miss false
                             (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q600 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q600 _ _ _
                             (@Oom.Order.step _ _ q601 _ _ _ rfl) rfl) q599) q602
                           have q605 := Oom.fuse_left _ _ _ _ _ _ q212 q601 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q606 := Oom.fuse_left _ _ _ _ _ _ q605 (Oom.L (shield 400)) (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q607 := Oom.fuse_cancel _ _ _ _ _ _ q606 q600 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q608 := Oom.fuse_both _ _ _ _ _ _ q607 Oom.dotU (Int.ofNat 0) (Int.ofNat 9) (Int.negSucc 8) (@Eq.refl ℤ (Int.negSucc 8))
                           have q609 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (Oom.eq_le _ _ (s_eq c)))
                           have q610 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.C.two c.S))
                           have q611 := Oom.fuse_left _ _ _ _ _ _ q212 q207 (Int.ofNat 1) (Int.ofNat 1) rfl
                           let q612 := 2 ^ c.S
                           let q613 := Oom.L (Nat.clog 2 q612)
                           have q614 := Oom.fuse_cancel _ _ _ _ _ _ q611 q613 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q615 := Oom.fuse_both _ _ _ _ _ _ q614 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q616 := Oom.fuse_neg _ _ _ _ _ _ q615 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q226
                           have q617 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q613 (Oom.dot (Int.ofNat 1) q207 Oom.dotZ)))) _ q610 q616
                           have q618 := Oom.fuse_cancel _ _ _ _ _ _ q217 q613 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q619 := Oom.fuse_both _ _ _ _ _ _ q618 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q620 := Oom.fuse_pos _ _ _ _ _ _ q619 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q617)
                           have q621 := Oom.fuse_left _ _ _ _ _ _ q212 q613 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q622 := Oom.fuse_cancel _ _ _ _ _ _ q621 q601 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q623 := Oom.fuse_both _ _ _ _ _ _ q622 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q624 := Oom.fuse_neg _ _ _ _ _ _ q623 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q620
                           have q625 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q601 (Oom.dot (Int.ofNat 1) q613 Oom.dotZ)))) _ q609 q624
                           have q626 := Oom.fuse_cancel _ _ _ _ _ _ q217 q601 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q627 := Oom.fuse_both _ _ _ _ _ _ q626 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q628 := Oom.fuse_pos _ _ _ _ _ _ q627 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q625)
                           have q629 := Oom.fuse_left _ _ _ _ _ _ q404 q601 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q630 := Oom.fuse_cancel _ _ _ _ _ _ q629 (Oom.L (shield 400)) (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q631 := Oom.fuse_both _ _ _ _ _ _ q630 Oom.dotU (Int.negSucc 8) (Int.ofNat 9) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q632 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (shield 400)) Oom.dotZ)) (Oom.Laws.L_num_up _ _ (shield_eq 400) 9 rfl)
                           have q633 := Oom.fuse_pos _ _ _ _ _ _ q631 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q628 q632
                           have q634 := Oom.fuse_neg _ _ _ _ _ _ q608 rfl rfl rfl false false q633
                           have q635 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 10)
                           have q636 := Oom.fuse_right _ _ _ _ _ _ q635 q32 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 99999999999999999999999999999999999999999999999999999) rfl
                           have q637 := Oom.fuse_cancel _ _ _ _ _ _ q636 q27 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q638 := Oom.fuse_both _ _ _ _ _ _ q637 Oom.dotU (Int.negSucc 9) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 9))
                           have q639 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 100000000000000000000000000000000000000000000000000000) (Int.ofNat 100000000000000000000000000000000000000000000000000000000000000000000001)
                           have q640 := Oom.fuse_cancel _ _ _ _ _ _ q639 q32 (Int.negSucc 99999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q641 := @Eq.refl ℤ (Int.negSucc 100000000000000000000000000000000000000000000000000000000000000000000000)
                           have q642 := Oom.fuse_both _ _ _ _ _ _ q640 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q641
                           have q643 := Oom.fuse_pos _ _ _ _ _ _ q642 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q48
                           have q644 := Oom.fuse_pos _ _ _ _ _ _ q638 rfl rfl rfl true _ q643 q115
                           have q645 := Oom.fuse_cancel _ _ _ _ _ _ q212 q600 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q646 := Oom.fuse_both _ _ _ _ _ _ q645 Oom.dotU (Int.negSucc 0) (Int.ofNat 9) (Int.negSucc 9) rfl
                           have q647 := Oom.fuse_neg _ _ _ _ _ _ q646 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q644
                           have q648 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q604 q634 q647)
                           have q649 := Oom.fuse_cancel _ _ _ _ _ _ q217 q600 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q650 := Oom.fuse_both _ _ _ _ _ _ q649 Oom.dotU (Int.negSucc 8) (Int.ofNat 9) (Int.ofNat 0) rfl
                           have q651 := Oom.fuse_pos _ _ _ _ _ _ q650 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q648
                           have q652 := Oom.fuse_left _ _ _ _ _ _ q212 q600 (Int.ofNat 1) (Int.ofNat 1) rfl
                           let q653 := Oom.L q167
                           have q654 := Oom.fuse_cancel _ _ _ _ _ _ q652 q653 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q655 := Oom.fuse_both _ _ _ _ _ _ q654 Oom.dotU (Int.ofNat 0) (Int.ofNat 9) (Int.negSucc 8) (@Eq.refl ℤ (Int.negSucc 8))
                           have q656 := Oom.fuse_neg _ _ _ _ _ _ q655 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q651
                           have q657 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q653 (Oom.dot (Int.ofNat 1) q600 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q167 _ (@Oom.C.pow _ _)) q656
                           have q658 := Oom.fuse_cancel _ _ _ _ _ _ q344 q653 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q659 := Oom.fuse_both _ _ _ _ _ _ q658 Oom.dotU (Int.negSucc 1) (Int.ofNat 9) (Int.ofNat 7) (@Eq.refl ℤ (Int.ofNat 7))
                           have q660 := Oom.fuse_pos _ _ _ _ _ _ q659 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q598 (Oom.FM.Forward.toHolds _ _ q657)
                           have q661 := Oom.fuse_left _ _ _ _ _ _ q4 q653 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q662 := Oom.fuse_cancel _ _ _ _ _ _ q661 q577 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q663 := Oom.fuse_both _ _ _ _ _ _ q662 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                           have q664 := Oom.fuse_neg _ _ _ _ _ _ q663 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q660
                           have q665 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q577 (Oom.dot (Int.ofNat 1) q568 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                             (Int.negSucc 0) q577 (Oom.dot (Int.ofNat 1) q653 Oom.dotZ)))) _ q169 q580 q664
                           have q666 := Oom.fuse_cancel _ _ _ _ _ _ q12 q577 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q667 := Oom.fuse_both _ _ _ _ _ _ q666 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
                           have q668 := Oom.fuse_pos _ _ _ _ _ _ q667 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q665)
                           have q669 := Oom.fuse_left _ _ _ _ _ _ q4 q577 (Int.ofNat 1) (Int.ofNat 1) rfl
                           let q670 := Oom.L (Nat.clog 2 (c.E * c.s ^ shield 400))
                           have q671 := Oom.fuse_cancel _ _ _ _ _ _ q669 q670 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q672 := Oom.fuse_both _ _ _ _ _ _ q671 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                           have q673 := Oom.fuse_neg _ _ _ _ _ _ q672 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q668
                           have q674 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q670 (Oom.dot (Int.ofNat 1) q577 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.C.mul _ _)) q673
                           have q675 := Oom.fuse_cancel _ _ _ _ _ _ q12 q670 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q676 := Oom.fuse_both _ _ _ _ _ _ q675 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
                           have q677 := Oom.fuse_pos _ _ _ _ _ _ q676 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q674)
                           have q678 := Oom.fuse_left _ _ _ _ _ _ q4 q670 (Int.ofNat 1) (Int.ofNat 1) rfl
                           let q679 := Oom.L q18
                           have q680 := Oom.fuse_cancel _ _ _ _ _ _ q678 q679 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q681 := Oom.fuse_both _ _ _ _ _ _ q680 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                           have q682 := Oom.fuse_neg _ _ _ _ _ _ q681 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q677
                           have q683 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q679 (Oom.dot (Int.ofNat 1) q670 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q18 _ (@Oom.Push.cLog _ _
                             (@Oom.eq_le _ _ rfl))) q682
                           have q684 := Oom.fuse_cancel _ _ _ _ _ _ q12 q679 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q685 := Oom.fuse_both _ _ _ _ _ _ q684 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
                           have q686 := Oom.fuse_pos _ _ _ _ _ _ q685 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q683)
                           have q687 := Oom.fuse_left _ _ _ _ _ _ q4 q679 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q688 := Oom.fuse_cancel _ _ _ _ _ _ q687 q163 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q689 := Oom.fuse_both _ _ _ _ _ _ q688 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                           have q690 := Oom.fuse_neg _ _ _ _ _ _ q689 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q686
                           have q691 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q163 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 2)) Oom.dotZ)))) (Oom.Miss false (Oom.dot
                             (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q163 (Oom.dot (Int.ofNat 1) q679 Oom.dotZ)))) _ q20 q166 q690
                           have q692 := Oom.fuse_cancel _ _ _ _ _ _ q12 q163 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q693 := Oom.fuse_both _ _ _ _ _ _ q692 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
                           have q694 := Oom.fuse_pos _ _ _ _ _ _ q693 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q691)
                           have q695 := Oom.fuse_left _ _ _ _ _ _ q4 q163 (Int.ofNat 1) (Int.ofNat 1) rfl
                           let q696 := Oom.L (Nat.clog 2 q5)
                           have q697 := Oom.fuse_cancel _ _ _ _ _ _ q695 q696 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q698 := Oom.fuse_both _ _ _ _ _ _ q697 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                           have q699 := Oom.fuse_neg _ _ _ _ _ _ q698 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q694
                           have q700 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q696 (Oom.dot (Int.ofNat 1) q163 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.C.mul _ _)) q699
                           have q701 := Oom.fuse_cancel _ _ _ _ _ _ q12 q696 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q702 := Oom.fuse_both _ _ _ _ _ _ q701 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
                           have q703 := Oom.fuse_pos _ _ _ _ _ _ q702 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q700)
                           have q704 := Oom.fuse_left _ _ _ _ _ _ q4 q696 (Int.ofNat 1) (Int.ofNat 1) rfl
                           let q705 := Oom.L q15
                           have q706 := Oom.fuse_cancel _ _ _ _ _ _ q704 q705 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q707 := Oom.fuse_both _ _ _ _ _ _ q706 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                           have q708 := Oom.fuse_neg _ _ _ _ _ _ q707 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q703
                           have q709 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 5)
                           have q710 := Oom.fuse_left _ _ _ _ _ _ q709 q3 (Int.negSucc 9999) (Int.negSucc 1999) rfl
                           have q711 := Oom.fuse_cancel _ _ _ _ _ _ q710 (Oom.L (Nat.clog 2 1)) (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q712 := Oom.fuse_both _ _ _ _ _ _ q711 Oom.dotU (Int.negSucc 3) (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q713 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2000) (Int.ofNat 1)
                           have q714 := Oom.fuse_right _ _ _ _ _ _ q713 q22 (Int.negSucc 999999999999999999) (Int.negSucc 1999999999999999999999) rfl
                           have q715 := Oom.fuse_cancel _ _ _ _ _ _ q714 q3 (Int.negSucc 1999) (Int.ofNat 1) rfl
                           have q716 := Oom.fuse_both _ _ _ _ _ _ q715 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q717 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2000000000000000000000) (Int.ofNat 1)
                           have q718 := Oom.fuse_right _ _ _ _ _ _ q717 q27 (Int.negSucc 999999999999999999) (Int.negSucc 1999999999999999999999999999999999999999) rfl
                           have q719 := Oom.fuse_cancel _ _ _ _ _ _ q718 q22 (Int.negSucc 1999999999999999999999) (Int.ofNat 1) rfl
                           have q720 := Oom.fuse_both _ _ _ _ _ _ q719 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q721 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2000000000000000000000000000000000000000) (Int.ofNat 1)
                           have q722 := Oom.fuse_right _ _ _ _ _ _ q721 q32 (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                             (Int.negSucc 1999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                           have q723 := Oom.fuse_cancel _ _ _ _ _ _ q722 q27 (Int.negSucc 1999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q724 := Oom.fuse_both _ _ _ _ _ _ q723 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q725 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                             (Int.ofNat 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                           have q726 := Oom.fuse_cancel _ _ _ _ _ _ q725 q32 (Int.negSucc 1999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q727 := @Eq.refl ℤ (Int.negSucc 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                           have q728 := Oom.fuse_both _ _ _ _ _ _ q726 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q727
                           have q729 := Oom.fuse_pos _ _ _ _ _ _ q728 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q48
                           have q730 := Oom.fuse_pos _ _ _ _ _ _ q724 rfl rfl rfl true _ q729 q115
                           have q731 := Oom.fuse_pos _ _ _ _ _ _ q720 rfl rfl rfl true _ q730 q131
                           have q732 := Oom.fuse_pos _ _ _ _ _ _ q716 rfl rfl rfl true _ q731 q147
                           have q733 := Oom.C.num _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true) (@Eq.refl Bool true)
                           have q734 := Oom.fuse_left _ _ _ _ _ _ q2 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q735 := Oom.fuse_cancel _ _ _ _ _ _ q734 (Oom.L (Nat.clog 2 1)) (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q736 := Oom.fuse_both _ _ _ _ _ _ q735 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q737 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q738 := Oom.fuse_both _ _ _ _ _ _ q737 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                           have q739 := Oom.fuse_pos _ _ _ _ _ _ q738 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                           have q740 := Oom.fuse_neg _ _ _ _ _ _ q736 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q739
                           have q741 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 1)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
                             (Oom.eq_le _ _ q733)) q740
                           have q742 := Oom.fuse_pos _ _ _ _ _ _ q712 rfl rfl rfl true _ q732 (Oom.FM.Forward.toHolds _ _ q741)
                           have q743 := Oom.fuse_left _ _ _ _ _ _ q4 (Oom.L (Nat.clog 2 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q744 := Oom.fuse_cancel _ _ _ _ _ _ q743 q705 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q745 := Oom.fuse_both _ _ _ _ _ _ q744 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                           have q746 := Oom.fuse_neg _ _ _ _ _ _ q745 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q742
                           have q747 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q705 (Oom.dot (Int.ofNat 1) q696 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                             (Int.negSucc 0) q705 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) Oom.dotZ)))) _ (@Oom.Laws.L_max_up _ _ q15 rfl) q708 q746
                           have q748 := Oom.fuse_cancel _ _ _ _ _ _ q12 q705 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q749 := Oom.fuse_both _ _ _ _ _ _ q748 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
                           have q750 := Oom.fuse_pos _ _ _ _ _ _ q749 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q747)
                           have q751 := Oom.fuse_left _ _ _ _ _ _ q4 q705 (Int.ofNat 1) (Int.ofNat 1) rfl
                           let q752 := Oom.L q16
                           have q753 := Oom.fuse_cancel _ _ _ _ _ _ q751 q752 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q754 := Oom.fuse_both _ _ _ _ _ _ q753 Oom.dotU (Int.ofNat 1) (Int.ofNat 5) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                           have q755 := Oom.fuse_neg _ _ _ _ _ _ q754 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q750
                           have q756 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 4)
                           have q757 := Oom.fuse_left _ _ _ _ _ _ q756 q3 (Int.negSucc 9999) (Int.negSucc 2499) rfl
                           have q758 := Oom.fuse_cancel _ _ _ _ _ _ q757 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q759 := Oom.fuse_both _ _ _ _ _ _ q758 Oom.dotU (Int.negSucc 3) (Int.ofNat 0) (Int.negSucc 0) rfl
                           have q760 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2500) (Int.ofNat 1)
                           have q761 := Oom.fuse_right _ _ _ _ _ _ q760 q22 (Int.negSucc 999999999999999999) (Int.negSucc 2499999999999999999999) rfl
                           have q762 := Oom.fuse_cancel _ _ _ _ _ _ q761 q3 (Int.negSucc 2499) (Int.ofNat 1) rfl
                           have q763 := Oom.fuse_both _ _ _ _ _ _ q762 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q764 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2500000000000000000000) (Int.ofNat 1)
                           have q765 := Oom.fuse_right _ _ _ _ _ _ q764 q27 (Int.negSucc 999999999999999999) (Int.negSucc 2499999999999999999999999999999999999999) rfl
                           have q766 := Oom.fuse_cancel _ _ _ _ _ _ q765 q22 (Int.negSucc 2499999999999999999999) (Int.ofNat 1) rfl
                           have q767 := Oom.fuse_both _ _ _ _ _ _ q766 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q768 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2500000000000000000000000000000000000000) (Int.ofNat 1)
                           have q769 := Oom.fuse_right _ _ _ _ _ _ q768 q32 (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                             (Int.negSucc 2499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                           have q770 := Oom.fuse_cancel _ _ _ _ _ _ q769 q27 (Int.negSucc 2499999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q771 := Oom.fuse_both _ _ _ _ _ _ q770 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q772 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                             (Int.ofNat 2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                           have q773 := Oom.fuse_cancel _ _ _ _ _ _ q772 q32 (Int.negSucc 2499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q774 := @Eq.refl ℤ (Int.negSucc 2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                           have q775 := Oom.fuse_both _ _ _ _ _ _ q773 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q774
                           have q776 := Oom.fuse_pos _ _ _ _ _ _ q775 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q48
                           have q777 := Oom.fuse_pos _ _ _ _ _ _ q771 rfl rfl rfl true _ q776 q115
                           have q778 := Oom.fuse_pos _ _ _ _ _ _ q767 rfl rfl rfl true _ q777 q131
                           have q779 := Oom.fuse_pos _ _ _ _ _ _ q763 rfl rfl rfl true _ q778 q147
                           have q780 := Oom.fuse_pos _ _ _ _ _ _ q759 rfl rfl rfl true _ q779 (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 1 (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true)))
                           have q781 := Oom.fuse_left _ _ _ _ _ _ q4 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q782 := Oom.fuse_cancel _ _ _ _ _ _ q781 q752 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q783 := Oom.fuse_both _ _ _ _ _ _ q782 Oom.dotU (Int.ofNat 1) (Int.ofNat 5) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                           have q784 := Oom.fuse_neg _ _ _ _ _ _ q783 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q780
                           have q785 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q752 (Oom.dot (Int.ofNat 1) q705 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                             (Int.negSucc 0) q752 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ q17 q755 q784
                           have q786 := Oom.fuse_cancel _ _ _ _ _ _ q12 q752 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q787 := Oom.fuse_both _ _ _ _ _ _ q786 Oom.dotU (Int.negSucc 4) (Int.ofNat 5) (Int.ofNat 0) rfl
                           have q788 := Oom.fuse_pos _ _ _ _ _ _ q787 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q785)
                           have q789 := Oom.fuse_left _ _ _ _ _ _ q4 q752 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q790 := Oom.fuse_cancel _ _ _ _ _ _ q789 q6 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q791 := Oom.fuse_both _ _ _ _ _ _ q790 Oom.dotU (Int.ofNat 0) (Int.ofNat 5) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
                           have q792 := Oom.fuse_neg _ _ _ _ _ _ q791 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q788
                           have q793 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q6 (Oom.dot (Int.ofNat 1) q752 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.C.add q5 _)) q792
                           have q794 := Oom.fuse_pos _ _ _ _ _ _ q14 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q793)
                           have q795 := Oom.fuse_neg _ _ _ _ _ _ q10 rfl rfl rfl false false q794
                           have q796 := Oom.fuse_right _ _ _ _ _ _ q11 q22 (Int.negSucc 355) (Int.negSucc 355) rfl
                           have q797 := Oom.fuse_cancel _ _ _ _ _ _ q796 q3 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                           let q798 := Oom.V c.dJ
                           have q799 := Oom.fuse_right _ _ _ _ _ _ q797 q798 (Int.ofNat 10) (Int.ofNat 10) rfl
                           let q800 := Oom.V c.dT
                           have q801 := Oom.fuse_right _ _ _ _ _ _ q799 q800 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           let q802 := Oom.V c.h
                           have q803 := Oom.fuse_right _ _ _ _ _ _ q801 q802 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q804 := Oom.fuse_cancel _ _ _ _ _ _ q803 q8 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q805 := Oom.fuse_both _ _ _ _ _ _ q804 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) rfl
                           have q806 := Oom.fuse_left _ _ _ _ _ _ q11 q22 (Int.negSucc 355) (Int.negSucc 355) rfl
                           have q807 := Oom.fuse_left _ _ _ _ _ _ q806 q798 (Int.ofNat 10) (Int.ofNat 10) rfl
                           have q808 := Oom.fuse_both _ _ _ _ _ _ q807 q800 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000) rfl
                           have q809 := Oom.fuse_cancel _ _ _ _ _ _ q808 q802 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q810 := Oom.fuse_both _ _ _ _ _ _ q809 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) rfl
                           have q811 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001) (Int.ofNat 1)
                           have q812 := Oom.fuse_left _ _ _ _ _ _ q811 q22 (Int.negSucc 355) (Int.negSucc 355) rfl
                           have q813 := Oom.fuse_both _ _ _ _ _ _ q812 q798 (Int.ofNat 10) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999989) rfl
                           have q814 := Oom.fuse_cancel _ _ _ _ _ _ q813 q800 (Int.negSucc 1000000000000000000) (Int.ofNat 1) rfl
                           have q815 := Oom.fuse_both _ _ _ _ _ _ q814 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) rfl
                           have q816 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990) (Int.ofNat 1)
                           have q817 := Oom.fuse_left _ _ _ _ _ _ q816 q22 (Int.negSucc 355) (Int.negSucc 355) rfl
                           have q818 := Oom.fuse_right _ _ _ _ _ _ q817 q3 (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999989999999999999999999) rfl
                           have q819 := Oom.fuse_cancel _ _ _ _ _ _ q818 q798 (Int.negSucc 1000000000000000000999999999999999989) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q820 := Oom.fuse_both _ _ _ _ _ _ q819 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) rfl
                           have q821 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990000000000000000000) (Int.ofNat 1)
                           have q822 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999990000000000000000000000000000000000355)
                           have q823 := Oom.fuse_both _ _ _ _ _ _ q821 q22 (Int.negSucc 355) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999990000000000000000000000000000000000355) q822
                           have q824 := Oom.fuse_cancel _ _ _ _ _ _ q823 q3 (Int.negSucc 1000000000000000000999999999999999989999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q825 := Oom.fuse_both _ _ _ _ _ _ q824 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
                           have q826 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990000000000000000000000000000000000356) (Int.ofNat 5)
                           have q827 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999990000000000000000000000000000000000355999999999999999999)
                           have q828 := Oom.fuse_right _ _ _ _ _ _ q826 q27 (Int.negSucc 999999999999999999) (Int.negSucc 200000000000000000199999999999999998000000000000000000000000000000000071199999999999999999) q827
                           have q829 := Oom.fuse_cancel _ _ _ _ _ _ q828 q22 (Int.negSucc 1000000000000000000999999999999999990000000000000000000000000000000000355) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q830 := Oom.fuse_both _ _ _ _ _ _ q829 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 5))
                           have q831 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 200000000000000000199999999999999998000000000000000000000000000000000071200000000000000000) (Int.ofNat 1)
                           have q832 := @Eq.refl ℤ (Int.negSucc 200000000000000000199999999999999998000000000000000000000000000000000071199999999999999999999999999999999999999999999999999999999999999999999999)
                           have q833 := Oom.fuse_right _ _ _ _ _ _ q831 q32 (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                             (Int.negSucc 200000000000000000199999999999999998000000000000000000000000000000000071199999999999999999999999999999999999999999999999999999999999999999999999) q832
                           have q834 := Oom.fuse_cancel _ _ _ _ _ _ q833 q27 (Int.negSucc 200000000000000000199999999999999998000000000000000000000000000000000071199999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q835 := Oom.fuse_both _ _ _ _ _ _ q834 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                           have q836 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 200000000000000000199999999999999998000000000000000000000000000000000071200000000000000000000000000000000000000000000000000000000000000000000000)
                             (Int.ofNat 200000000000000000199999999999999998000000000000000000000000000000000071199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                           have q837 := Oom.fuse_cancel _ _ _ _ _ _ q836 q32 (Int.negSucc 200000000000000000199999999999999998000000000000000000000000000000000071199999999999999999999999999999999999999999999999999999999999999999999999)
                             (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q838 := @Eq.refl ℤ (Int.negSucc 200000000000000000199999999999999998000000000000000000000000000000000071199999999999999999999999999999999999999999999999999999999999999999999999999999999999999998)
                           have q839 := Oom.fuse_both _ _ _ _ _ _ q837 Oom.dotU (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 0) q838
                           have q840 := Oom.fuse_pos _ _ _ _ _ _ q839 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q48
                           have q841 := Oom.fuse_pos _ _ _ _ _ _ q835 rfl rfl rfl true _ q840 q115
                           have q842 := Oom.fuse_pos _ _ _ _ _ _ q830 rfl rfl rfl true _ q841 q131
                           have q843 := Oom.fuse_pos _ _ _ _ _ _ q825 rfl rfl rfl true _ q842 q147
                           let q845 := Oom.V (shield 1000000000000000000 * c.dp)
                           have q847 := fun (q844 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q798 (Oom.dot (Int.negSucc 0) q845 Oom.dotZ)))) => Oom.Laws.V_le _ _ (dJ_lower c) (@Oom.Order.restore _ _ _ _
                             (@Oom.Order.step _ _ q845 q798 _ _ rfl) q844)
                           have q848 := Oom.fuse_right _ _ _ _ _ _ q2 q3 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                           have q849 := Oom.fuse_left _ _ _ _ _ _ q848 q845 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q850 := Oom.fuse_cancel _ _ _ _ _ _ q849 q798 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q851 := Oom.fuse_both _ _ _ _ _ _ q850 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q852 := Oom.fuse_cancel _ _ _ _ _ _ q11 q3 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                           have q853 := Oom.fuse_cancel _ _ _ _ _ _ q852 q845 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q854 := Oom.fuse_both _ _ _ _ _ _ q853 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q855 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q845 (Oom.dot (Int.negSucc 999999999999999999) q3 Oom.dotZ))) (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
                             (shield_eq 1000000000000000000))
                           have q856 := Oom.fuse_pos _ _ _ _ _ _ q854 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q855
                           have q857 := Oom.fuse_neg _ _ _ _ _ _ q851 rfl rfl rfl false false q856
                           have q858 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q847 q857)
                           have q859 := Oom.fuse_pos _ _ _ _ _ _ q820 rfl rfl rfl true _ q843 q858
                           let q861 := Oom.V (shield 1000000000000000000 * c.dJ)
                           have q863 := fun (q860 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q800 (Oom.dot (Int.negSucc 0) q861 Oom.dotZ)))) => Oom.Laws.V_le _ _ (dT_lower c) (@Oom.Order.restore _ _ _ _
                             (@Oom.Order.step _ _ q861 q800 _ _ rfl) q860)
                           have q864 := Oom.fuse_right _ _ _ _ _ _ q2 q798 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                           have q865 := Oom.fuse_left _ _ _ _ _ _ q864 q861 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q866 := Oom.fuse_cancel _ _ _ _ _ _ q865 q800 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q867 := Oom.fuse_both _ _ _ _ _ _ q866 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q868 := Oom.fuse_cancel _ _ _ _ _ _ q11 q798 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                           have q869 := Oom.fuse_cancel _ _ _ _ _ _ q868 q861 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q870 := Oom.fuse_both _ _ _ _ _ _ q869 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q871 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q861 (Oom.dot (Int.negSucc 999999999999999999) q798 Oom.dotZ))) (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
                             (shield_eq 1000000000000000000))
                           have q872 := Oom.fuse_pos _ _ _ _ _ _ q870 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q871
                           have q873 := Oom.fuse_neg _ _ _ _ _ _ q867 rfl rfl rfl false false q872
                           have q874 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q863 q873)
                           have q875 := Oom.fuse_pos _ _ _ _ _ _ q815 rfl rfl rfl true _ q859 q874
                           let q877 := Oom.V (shield 1000000000000000000 * c.dT)
                           have q879 := fun (q876 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q802 (Oom.dot (Int.negSucc 0) q877 Oom.dotZ)))) => Oom.Laws.V_le _ _ (h_lower c) (@Oom.Order.restore _ _ _ _
                             (@Oom.Order.step _ _ q877 q802 _ _ rfl) q876)
                           have q880 := Oom.fuse_right _ _ _ _ _ _ q2 q800 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                           have q881 := Oom.fuse_left _ _ _ _ _ _ q880 q877 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q882 := Oom.fuse_cancel _ _ _ _ _ _ q881 q802 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q883 := Oom.fuse_both _ _ _ _ _ _ q882 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q884 := Oom.fuse_cancel _ _ _ _ _ _ q11 q800 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                           have q885 := Oom.fuse_cancel _ _ _ _ _ _ q884 q877 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q886 := Oom.fuse_both _ _ _ _ _ _ q885 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q887 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q877 (Oom.dot (Int.negSucc 999999999999999999) q800 Oom.dotZ))) (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
                             (shield_eq 1000000000000000000))
                           have q888 := Oom.fuse_pos _ _ _ _ _ _ q886 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q887
                           have q889 := Oom.fuse_neg _ _ _ _ _ _ q883 rfl rfl rfl false false q888
                           have q890 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q879 q889)
                           have q891 := Oom.fuse_pos _ _ _ _ _ _ q810 rfl rfl rfl true _ q875 q890
                           let q893 := Oom.L (budget c)
                           have q896 := Oom.fuse_right _ _ _ _ _ _ q2 q22 (Int.negSucc 355) (Int.ofNat 356) rfl
                           have q897 := Oom.fuse_right _ _ _ _ _ _ q896 q3 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                           have q898 := Oom.fuse_right _ _ _ _ _ _ q897 q798 (Int.ofNat 10) (Int.negSucc 9) rfl
                           have q899 := Oom.fuse_right _ _ _ _ _ _ q898 q800 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                           have q900 := Oom.fuse_right _ _ _ _ _ _ q899 q802 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q901 := Oom.fuse_left _ _ _ _ _ _ q900 q893 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q902 := Oom.fuse_cancel _ _ _ _ _ _ q901 q8 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q903 := Oom.fuse_both _ _ _ _ _ _ q902 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q904 := Oom.fuse_cancel _ _ _ _ _ _ q11 q22 (Int.ofNat 356) (Int.negSucc 355) rfl
                           have q905 := Oom.fuse_cancel _ _ _ _ _ _ q904 q3 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                           have q906 := Oom.fuse_cancel _ _ _ _ _ _ q905 q798 (Int.negSucc 9) (Int.ofNat 10) rfl
                           have q907 := Oom.fuse_cancel _ _ _ _ _ _ q906 q800 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q908 := Oom.fuse_cancel _ _ _ _ _ _ q907 q802 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q909 := Oom.fuse_cancel _ _ _ _ _ _ q908 q893 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q910 := Oom.fuse_both _ _ _ _ _ _ q909 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           let q912 := c.s ^ shield 360
                           let q913 := Oom.L (c.E / c.H * q912)
                           have q915 := fun (q911 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q893 (Oom.dot (Int.negSucc 0) q913 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)
                             (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q913 q893 _ _ rfl) q911)
                           let q917 := Oom.L q912
                           let q918 := Oom.L (c.E / c.H)
                           let q919 := Oom.dot (Int.negSucc 0) q918 Oom.dotZ
                           have q923 := fun (q916 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q913 (Oom.dot (Int.negSucc 0) q917 q919)))) (q920 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q919))
                             (q921 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q917 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q913 _ _ _
                             (@Oom.Order.step _ _ q918 q917 _ q919 rfl) rfl) q916) q920 q921
                           have q924 := Oom.fuse_left _ _ _ _ _ _ q900 q918 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q925 := Oom.fuse_left _ _ _ _ _ _ q924 q917 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q926 := Oom.fuse_cancel _ _ _ _ _ _ q925 q913 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q927 := Oom.fuse_both _ _ _ _ _ _ q926 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q928 := Oom.fuse_both _ _ _ _ _ _ q11 q22 (Int.ofNat 356) (Int.negSucc 359) (Int.negSucc 3) rfl
                           have q929 := Oom.fuse_left _ _ _ _ _ _ q928 q3 (Int.ofNat 10000) (Int.ofNat 10000) rfl
                           have q930 := Oom.fuse_left _ _ _ _ _ _ q929 q798 (Int.negSucc 9) (Int.negSucc 9) rfl
                           have q931 := Oom.fuse_left _ _ _ _ _ _ q930 q800 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                           have q932 := Oom.fuse_left _ _ _ _ _ _ q931 q802 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q933 := Oom.fuse_left _ _ _ _ _ _ q932 q918 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q934 := Oom.fuse_cancel _ _ _ _ _ _ q933 q917 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q935 := Oom.fuse_both _ _ _ _ _ _ q934 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q936 := Oom.fuse_cancel _ _ _ _ _ _ q11 q22 (Int.negSucc 3) (Int.ofNat 4) rfl
                           have q937 := Oom.fuse_cancel _ _ _ _ _ _ q936 q3 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                           have q938 := Oom.fuse_cancel _ _ _ _ _ _ q937 q798 (Int.negSucc 9) (Int.ofNat 10) rfl
                           have q939 := Oom.fuse_cancel _ _ _ _ _ _ q938 q800 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q940 := Oom.fuse_cancel _ _ _ _ _ _ q939 q802 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q941 := Oom.fuse_cancel _ _ _ _ _ _ q940 q918 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q942 := Oom.fuse_both _ _ _ _ _ _ q941 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           let q944 := Oom.L c.H
                           let q945 := Oom.L c.E
                           have q947 := Oom.binary_num _ _ (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true)
                           have q948 := Oom.binary_eq _ _ (T_eq c) (Binary.pow c.dT q947)
                           have q949 := Oom.binary_eq _ _ (p_eq c) (Binary.pow c.dp q947)
                           have q950 := Oom.binary_eq _ _ (h_eq c) (Binary.pow (shield 10000) q949)
                           have q951 := Binary.pow 4 (Oom.binary_eq _ _ (s_eq c) (Binary.pow c.S q947))
                           have q952 := Binary.div (Binary.mul (Binary.pow c.h q947) q950) q951
                           have q953 := Binary.mul q948 (Oom.binary_eq _ _ (P_eq c) q952)
                           have q954 := Oom.binary_eq _ _ (H_eq c) (Binary.pow c.dH q947)
                           have q956 := fun (q943 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q918 (Oom.dot (Int.ofNat 1) q944 (Oom.dot (Int.negSucc 0) q945 Oom.dotZ))))) (q946 : Oom.Miss false (Oom.dot
                             (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q944 Oom.dotZ))) => Oom.Laws.L_div_exact _ _ _ rfl (Oom.binary_eq _ _ (E_eq c) q953) q954 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q918 _ _ _
                             (@Oom.Order.step _ _ q945 q944 _ _ rfl) rfl) q943) q946
                           have q957 := Oom.fuse_right _ _ _ _ _ _ q2 q22 (Int.ofNat 4) (Int.negSucc 3) rfl
                           have q958 := Oom.fuse_right _ _ _ _ _ _ q957 q3 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                           have q959 := Oom.fuse_right _ _ _ _ _ _ q958 q798 (Int.ofNat 10) (Int.negSucc 9) rfl
                           have q960 := Oom.fuse_right _ _ _ _ _ _ q959 q800 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                           have q961 := Oom.fuse_right _ _ _ _ _ _ q960 q802 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q962 := Oom.fuse_left _ _ _ _ _ _ q961 q945 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q963 := Oom.fuse_left _ _ _ _ _ _ q962 q944 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q964 := Oom.fuse_cancel _ _ _ _ _ _ q963 q918 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q965 := Oom.fuse_both _ _ _ _ _ _ q964 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q966 := Oom.fuse_left _ _ _ _ _ _ q11 q22 (Int.negSucc 3) (Int.negSucc 3) rfl
                           have q967 := Oom.fuse_left _ _ _ _ _ _ q966 q3 (Int.ofNat 10000) (Int.ofNat 10000) rfl
                           have q968 := Oom.fuse_cancel _ _ _ _ _ _ q967 q798 (Int.negSucc 9) (Int.ofNat 10) rfl
                           have q969 := Oom.fuse_left _ _ _ _ _ _ q968 q800 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                           have q970 := Oom.fuse_left _ _ _ _ _ _ q969 q802 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q971 := Oom.fuse_left _ _ _ _ _ _ q970 q945 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q972 := Oom.fuse_cancel _ _ _ _ _ _ q971 q944 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q973 := Oom.fuse_both _ _ _ _ _ _ q972 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q974 := Oom.fuse_cancel _ _ _ _ _ _ q937 q800 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q975 := Oom.fuse_cancel _ _ _ _ _ _ q974 q802 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q976 := Oom.fuse_cancel _ _ _ _ _ _ q975 q945 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q977 := Oom.fuse_both _ _ _ _ _ _ q976 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           let q979 := Oom.L (c.T * c.P)
                           have q981 := fun (q978 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q945 (Oom.dot (Int.negSucc 0) q979 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (E_eq c)))
                             (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q979 q945 _ _ rfl) q978)
                           have q982 := Oom.fuse_right _ _ _ _ _ _ q958 q800 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q983 := Oom.fuse_right _ _ _ _ _ _ q982 q802 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                           have q984 := Oom.fuse_left _ _ _ _ _ _ q983 q979 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q985 := Oom.fuse_cancel _ _ _ _ _ _ q984 q945 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q986 := Oom.fuse_both _ _ _ _ _ _ q985 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           let q988 := Oom.L c.P
                           let q989 := Oom.L c.T
                           have q993 := fun (q987 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q979 (Oom.dot (Int.negSucc 0) q988 (Oom.dot (Int.negSucc 0) q989 Oom.dotZ))))) (q990 : Oom.Miss false (Oom.dot
                             (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q989 Oom.dotZ))) (q991 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q988 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl
                             (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q979 _ _ _ (@Oom.Order.step _ _ q989 q988 _ _ rfl) rfl) q987) q990 q991
                           have q994 := Oom.fuse_left _ _ _ _ _ _ q982 q989 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q995 := Oom.fuse_right _ _ _ _ _ _ q994 q802 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                           have q996 := Oom.fuse_left _ _ _ _ _ _ q995 q988 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q997 := Oom.fuse_cancel _ _ _ _ _ _ q996 q979 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q998 := Oom.fuse_both _ _ _ _ _ _ q997 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q999 := Oom.fuse_left _ _ _ _ _ _ q937 q800 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q1000 := Oom.fuse_left _ _ _ _ _ _ q999 q989 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q1001 := Oom.fuse_cancel _ _ _ _ _ _ q1000 q802 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1002 := Oom.fuse_cancel _ _ _ _ _ _ q1001 q988 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1003 := Oom.fuse_both _ _ _ _ _ _ q1002 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           let q1005 := Oom.L (2 ^ c.dT)
                           have q1007 := fun (q1004 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q989 (Oom.dot (Int.negSucc 0) q1005 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (T_eq c)))
                             (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q1005 q989 _ _ rfl) q1004)
                           have q1008 := Oom.fuse_right _ _ _ _ _ _ q2 q800 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q1009 := Oom.fuse_left _ _ _ _ _ _ q1008 q1005 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q1010 := Oom.fuse_cancel _ _ _ _ _ _ q1009 q989 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q1011 := Oom.fuse_both _ _ _ _ _ _ q1010 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1012 := Oom.fuse_cancel _ _ _ _ _ _ q11 q800 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q1013 := Oom.fuse_cancel _ _ _ _ _ _ q1012 q1005 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q1014 := Oom.fuse_both _ _ _ _ _ _ q1013 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q1015 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1005 (Oom.dot (Int.negSucc 0) q800 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dT)))
                           have q1016 := Oom.fuse_pos _ _ _ _ _ _ q1014 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1015
                           have q1017 := Oom.fuse_neg _ _ _ _ _ _ q1011 rfl rfl rfl false false q1016
                           have q1018 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1007 q1017)
                           have q1019 := Oom.fuse_cancel _ _ _ _ _ _ q1012 q989 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q1020 := Oom.fuse_both _ _ _ _ _ _ q1019 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q1021 := Oom.fuse_pos _ _ _ _ _ _ q1020 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1018
                           let q1023 := Oom.L q532
                           have q1025 := fun (q1022 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q988 (Oom.dot (Int.negSucc 0) q1023 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (P_eq c)))
                             (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q1023 q988 _ _ rfl) q1022)
                           have q1026 := Oom.fuse_right _ _ _ _ _ _ q958 q802 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q1027 := Oom.fuse_left _ _ _ _ _ _ q1026 q1023 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q1028 := Oom.fuse_cancel _ _ _ _ _ _ q1027 q988 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1029 := Oom.fuse_both _ _ _ _ _ _ q1028 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           let q1031 := Oom.L (c.s ^ 4)
                           let q1032 := Oom.L q522
                           let q1034 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1031 Oom.dotZ)
                           have q1036 := fun (q1030 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1023 (Oom.dot (Int.ofNat 1) q1031 (Oom.dot (Int.negSucc 0) q1032 Oom.dotZ))))) (q1033 : Oom.Miss false q1034) =>
                             Oom.Laws.L_div_exact _ _ _ rfl (Binary.mul (Binary.pow c.h q947) q950) q951 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1023 _ _ _ (@Oom.Order.step _ _ q1032 q1031 _ _ rfl) rfl) q1030) q1033
                           have q1037 := Oom.fuse_left _ _ _ _ _ _ q1026 q1032 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q1038 := Oom.fuse_left _ _ _ _ _ _ q1037 q1031 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                           have q1039 := Oom.fuse_cancel _ _ _ _ _ _ q1038 q1023 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1040 := Oom.fuse_both _ _ _ _ _ _ q1039 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1041 := Oom.fuse_left _ _ _ _ _ _ q936 q3 (Int.ofNat 10000) (Int.ofNat 10000) rfl
                           have q1042 := Oom.fuse_left _ _ _ _ _ _ q1041 q802 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q1043 := Oom.fuse_left _ _ _ _ _ _ q1042 q1032 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q1044 := Oom.fuse_cancel _ _ _ _ _ _ q1043 q1031 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1045 := Oom.fuse_both _ _ _ _ _ _ q1044 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q1046 := Oom.fuse_cancel _ _ _ _ _ _ q11 q3 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                           have q1047 := Oom.fuse_cancel _ _ _ _ _ _ q1046 q802 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q1048 := Oom.fuse_cancel _ _ _ _ _ _ q1047 q1032 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q1049 := Oom.fuse_both _ _ _ _ _ _ q1048 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           let q1051 := Oom.L q271
                           let q1052 := Oom.dot (Int.negSucc 0) q1051 Oom.dotZ
                           have q1056 := fun (q1050 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1032 (Oom.dot (Int.negSucc 0) q321 q1052)))) (q1053 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q1052))
                             (q1054 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q321 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1032 _ _ _
                             (@Oom.Order.step _ _ q1051 q321 _ q1052 rfl) rfl) q1050) q1053 q1054
                           have q1057 := Oom.fuse_right _ _ _ _ _ _ q2 q3 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                           have q1058 := Oom.fuse_right _ _ _ _ _ _ q1057 q802 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q1059 := Oom.fuse_left _ _ _ _ _ _ q1058 q1051 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q1060 := Oom.fuse_left _ _ _ _ _ _ q1059 q321 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q1061 := Oom.fuse_cancel _ _ _ _ _ _ q1060 q1032 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q1062 := Oom.fuse_both _ _ _ _ _ _ q1061 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q1063 := Oom.fuse_left _ _ _ _ _ _ q1046 q802 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q1064 := Oom.fuse_left _ _ _ _ _ _ q1063 q1051 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q1065 := Oom.fuse_cancel _ _ _ _ _ _ q1064 q321 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1066 := Oom.fuse_both _ _ _ _ _ _ q1065 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1067 := Oom.fuse_cancel _ _ _ _ _ _ q11 q802 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q1068 := Oom.fuse_cancel _ _ _ _ _ _ q1067 q1051 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q1069 := Oom.fuse_both _ _ _ _ _ _ q1068 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q1070 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1051 (Oom.dot (Int.negSucc 0) q802 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ q271))
                           have q1071 := Oom.fuse_pos _ _ _ _ _ _ q1069 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1070
                           have q1074 := fun (q1072 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q321 q315))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (h_eq c))) (@Oom.Order.restore _ _ _ _
                             (@Oom.Order.step _ _ q282 q321 _ q315 rfl) q1072)
                           have q1075 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ q276) _ (shield_eq 10000) (@Eq.refl Bool true)
                           have q1076 := Oom.fuse_right _ _ _ _ _ _ q278 q3 (Int.negSucc 9999) (Int.ofNat 1) rfl
                           have q1077 := Oom.fuse_left _ _ _ _ _ _ q1076 q280 (Int.negSucc 9999) (Int.negSucc 0) rfl
                           have q1078 := Oom.fuse_cancel _ _ _ _ _ _ q1077 q282 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q1079 := Oom.fuse_both _ _ _ _ _ _ q1078 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1082 := fun (q1080 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q280 (Oom.dot (Int.negSucc 0) q286 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (p_eq c)))
                             (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q286 q280 _ _ rfl) q1080)
                           have q1083 := Oom.fuse_right _ _ _ _ _ _ q2 q3 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q1084 := Oom.fuse_left _ _ _ _ _ _ q1083 q286 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q1085 := Oom.fuse_cancel _ _ _ _ _ _ q1084 q280 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q1086 := Oom.fuse_both _ _ _ _ _ _ q1085 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1087 := Oom.fuse_cancel _ _ _ _ _ _ q11 q3 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q1088 := Oom.fuse_cancel _ _ _ _ _ _ q1087 q286 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q1089 := Oom.fuse_both _ _ _ _ _ _ q1088 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q1090 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q286 (Oom.dot (Int.negSucc 0) q3 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dp)))
                           have q1091 := Oom.fuse_pos _ _ _ _ _ _ q1089 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1090
                           have q1092 := Oom.fuse_neg _ _ _ _ _ _ q1086 rfl rfl rfl false false q1091
                           have q1093 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1082 q1092)
                           have q1094 := Oom.fuse_cancel _ _ _ _ _ _ q1087 q280 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q1095 := Oom.fuse_both _ _ _ _ _ _ q1094 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q1096 := Oom.fuse_pos _ _ _ _ _ _ q1095 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1093
                           have q1097 := Oom.fuse_neg _ _ _ _ _ _ q1079 rfl rfl rfl false false q1096
                           have q1098 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q282 (Oom.dot (Int.negSucc 9999) q280 Oom.dotZ)))) _ q1075 q1097
                           have q1099 := Oom.fuse_cancel _ _ _ _ _ _ q1046 q282 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q1100 := Oom.fuse_both _ _ _ _ _ _ q1099 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q1101 := Oom.fuse_pos _ _ _ _ _ _ q1100 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1098)
                           have q1102 := Oom.fuse_left _ _ _ _ _ _ q1057 q282 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q1103 := Oom.fuse_cancel _ _ _ _ _ _ q1102 q321 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q1104 := Oom.fuse_both _ _ _ _ _ _ q1103 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1105 := Oom.fuse_neg _ _ _ _ _ _ q1104 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1101
                           have q1106 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1074 q1105)
                           have q1107 := Oom.fuse_pos _ _ _ _ _ _ q1066 rfl rfl rfl true _ q1071 q1106
                           have q1108 := Oom.fuse_neg _ _ _ _ _ _ q1062 rfl rfl rfl false false q1107
                           have q1109 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000) (Int.ofNat 1)
                           have q1110 := Oom.fuse_right _ _ _ _ _ _ q1109 q798 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
                           have q1111 := Oom.fuse_cancel _ _ _ _ _ _ q1110 q800 (Int.negSucc 999999999999999999) (Int.ofNat 1) rfl
                           have q1112 := Oom.fuse_both _ _ _ _ _ _ q1111 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q1113 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000) (Int.ofNat 1)
                           have q1114 := Oom.fuse_right _ _ _ _ _ _ q1113 q3 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                           have q1115 := Oom.fuse_cancel _ _ _ _ _ _ q1114 q798 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1116 := Oom.fuse_both _ _ _ _ _ _ q1115 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q1117 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                           have q1118 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                           have q1119 := Oom.fuse_right _ _ _ _ _ _ q1117 q22 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) q1118
                           have q1120 := Oom.fuse_cancel _ _ _ _ _ _ q1119 q3 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1121 := Oom.fuse_both _ _ _ _ _ _ q1120 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q1122 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                           have q1123 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                           have q1124 := Oom.fuse_right _ _ _ _ _ _ q1122 q27 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q1123
                           have q1125 := Oom.fuse_cancel _ _ _ _ _ _ q1124 q22 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1126 := Oom.fuse_both _ _ _ _ _ _ q1125 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q1127 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                           have q1128 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                           have q1129 := Oom.fuse_right _ _ _ _ _ _ q1127 q32 (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                             (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q1128
                           have q1130 := Oom.fuse_cancel _ _ _ _ _ _ q1129 q27 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1131 := Oom.fuse_both _ _ _ _ _ _ q1130 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q1132 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                             (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                           have q1133 := Oom.fuse_cancel _ _ _ _ _ _ q1132 q32 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                             (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1134 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                           have q1135 := Oom.fuse_both _ _ _ _ _ _ q1133 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1134
                           have q1136 := Oom.fuse_pos _ _ _ _ _ _ q1135 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q48
                           have q1137 := Oom.fuse_pos _ _ _ _ _ _ q1131 rfl rfl rfl false _ q1136 q115
                           have q1138 := Oom.fuse_pos _ _ _ _ _ _ q1126 rfl rfl rfl false _ q1137 q131
                           have q1139 := Oom.fuse_pos _ _ _ _ _ _ q1121 rfl rfl rfl false _ q1138 q147
                           have q1140 := Oom.fuse_pos _ _ _ _ _ _ q1116 rfl rfl rfl false _ q1139 q858
                           have q1141 := Oom.fuse_pos _ _ _ _ _ _ q1112 rfl rfl rfl false _ q1140 q874
                           have q1142 := Oom.fuse_right _ _ _ _ _ _ q11 q800 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                           have q1143 := Oom.fuse_cancel _ _ _ _ _ _ q1142 q802 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q1144 := Oom.fuse_both _ _ _ _ _ _ q1143 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q1145 := Oom.fuse_pos _ _ _ _ _ _ q1144 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1141 q890
                           have q1146 := Oom.fuse_right _ _ _ _ _ _ q11 q802 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q1147 := Oom.fuse_cancel _ _ _ _ _ _ q1146 q1051 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q1148 := Oom.fuse_both _ _ _ _ _ _ q1147 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                           have q1149 := Oom.fuse_pos _ _ _ _ _ _ q1148 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1145 q1070
                           let q1150 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1032 (Oom.dot (Int.negSucc 0) q802 (Oom.dot (Int.negSucc 9999) q3 Oom.dotZ)))
                           have q1151 := Oom.FM.Forward.constImp (Oom.Miss false q1150) _ q1149
                           have q1152 := Oom.fuse_pos _ _ _ _ _ _ q304 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q48
                           have q1153 := Oom.fuse_pos _ _ _ _ _ _ q306 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1152 q115
                           have q1154 := Oom.fuse_pos _ _ _ _ _ _ q308 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1153 q131
                           have q1155 := Oom.fuse_pos _ _ _ _ _ _ q310 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1154 q147
                           have q1156 := Oom.fuse_right _ _ _ _ _ _ q11 q3 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                           have q1157 := Oom.fuse_cancel _ _ _ _ _ _ q1156 q321 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q1158 := Oom.fuse_both _ _ _ _ _ _ q1157 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                           have q1159 := Oom.fuse_pos _ _ _ _ _ _ q1158 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1155 q1106
                           have q1160 := Oom.FM.Forward.constImp (Oom.Miss false q1150) _ q1159
                           have q1161 := Oom.FM.Forward.lift3 _ _ _ _ q1056 q1108 q1151 q1160
                           have q1162 := Oom.fuse_pos _ _ _ _ _ _ q1049 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1161)
                           have q1163 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.s ^ 4)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
                           have q1164 := Oom.fuse_right _ _ _ _ _ _ q205 q22 (Int.ofNat 4) (Int.negSucc 0) rfl
                           let q1165 := Oom.L c.s
                           have q1166 := Oom.fuse_left _ _ _ _ _ _ q1164 q1165 (Int.ofNat 4) (Int.ofNat 1) rfl
                           have q1167 := Oom.fuse_cancel _ _ _ _ _ _ q1166 q1031 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q1168 := Oom.fuse_both _ _ _ _ _ _ q1167 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1169 := Oom.fuse_right _ _ _ _ _ _ q2 q22 (Int.ofNat 1) (Int.negSucc 0) rfl
                           let q1170 := Oom.L q612
                           have q1171 := Oom.fuse_left _ _ _ _ _ _ q1169 q1170 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q1172 := Oom.fuse_cancel _ _ _ _ _ _ q1171 q1165 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q1173 := Oom.fuse_both _ _ _ _ _ _ q1172 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1174 := Oom.fuse_cancel _ _ _ _ _ _ q11 q22 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q1175 := Oom.fuse_cancel _ _ _ _ _ _ q1174 q1170 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q1176 := Oom.fuse_both _ _ _ _ _ _ q1175 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q1177 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1170 (Oom.dot (Int.ofNat 1) q22 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ q612))
                           have q1178 := Oom.fuse_pos _ _ _ _ _ _ q1176 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1177
                           have q1179 := Oom.fuse_neg _ _ _ _ _ _ q1173 rfl rfl rfl false false q1178
                           have q1180 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1165 (Oom.dot (Int.ofNat 1) q1170 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (s_eq c))) q1179
                           have q1181 := Oom.fuse_cancel _ _ _ _ _ _ q1174 q1165 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q1182 := Oom.fuse_both _ _ _ _ _ _ q1181 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q1183 := Oom.fuse_pos _ _ _ _ _ _ q1182 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1180)
                           have q1184 := Oom.fuse_neg _ _ _ _ _ _ q1168 rfl rfl rfl false false q1183
                           have q1185 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4000000000000000000) (Int.ofNat 1)
                           have q1186 := Oom.fuse_right _ _ _ _ _ _ q1185 q32 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 3999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                           have q1187 := Oom.fuse_cancel _ _ _ _ _ _ q1186 q27 (Int.negSucc 3999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1188 := Oom.fuse_both _ _ _ _ _ _ q1187 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q1189 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000000)
                             (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                           have q1190 := Oom.fuse_cancel _ _ _ _ _ _ q1189 q32 (Int.negSucc 3999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1191 := @Eq.refl ℤ (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                           have q1192 := Oom.fuse_both _ _ _ _ _ _ q1190 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1191
                           have q1193 := Oom.fuse_pos _ _ _ _ _ _ q1192 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q48
                           have q1194 := Oom.fuse_pos _ _ _ _ _ _ q1188 rfl rfl rfl true _ q1193 q115
                           have q1195 := Oom.fuse_right _ _ _ _ _ _ q228 q27 (Int.negSucc 999999999999999999) (Int.negSucc 3999999999999999999) rfl
                           have q1196 := Oom.fuse_cancel _ _ _ _ _ _ q1195 q22 (Int.negSucc 3) (Int.ofNat 1) rfl
                           have q1197 := Oom.fuse_both _ _ _ _ _ _ q1196 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q1198 := Oom.fuse_pos _ _ _ _ _ _ q1197 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1194 q131
                           have q1199 := Oom.fuse_cancel _ _ _ _ _ _ q957 q1031 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q1200 := Oom.fuse_both _ _ _ _ _ _ q1199 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                           have q1201 := Oom.fuse_neg _ _ _ _ _ _ q1200 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1198
                           have q1202 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1031 (Oom.dot (Int.ofNat 4) q1165 Oom.dotZ)))) (Oom.Miss false q1034) _ q1163 q1184 q1201
                           have q1203 := Oom.fuse_pos _ _ _ _ _ _ q1045 rfl rfl rfl true _ q1162 (Oom.FM.Forward.toHolds _ _ q1202)
                           have q1204 := Oom.fuse_neg _ _ _ _ _ _ q1040 rfl rfl rfl false false q1203
                           have q1205 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.s ^ 4)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
                           have q1206 := Oom.fuse_right _ _ _ _ _ _ q205 q22 (Int.negSucc 3) (Int.ofNat 1) rfl
                           have q1207 := Oom.fuse_left _ _ _ _ _ _ q1206 q1165 (Int.negSucc 3) (Int.negSucc 0) rfl
                           have q1208 := Oom.fuse_cancel _ _ _ _ _ _ q1207 q1031 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q1209 := Oom.fuse_both _ _ _ _ _ _ q1208 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1212 := fun (q1210 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1165 (Oom.dot (Int.negSucc 0) q1170 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (s_eq c)))
                             (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q1170 q1165 _ _ rfl) q1210)
                           have q1213 := Oom.fuse_right _ _ _ _ _ _ q2 q22 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q1214 := Oom.fuse_left _ _ _ _ _ _ q1213 q1170 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q1215 := Oom.fuse_cancel _ _ _ _ _ _ q1214 q1165 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q1216 := Oom.fuse_both _ _ _ _ _ _ q1215 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1217 := Oom.fuse_cancel _ _ _ _ _ _ q11 q22 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q1218 := Oom.fuse_cancel _ _ _ _ _ _ q1217 q1170 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q1219 := Oom.fuse_both _ _ _ _ _ _ q1218 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q1220 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1170 (Oom.dot (Int.negSucc 0) q22 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ q612))
                           have q1221 := Oom.fuse_pos _ _ _ _ _ _ q1219 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1220
                           have q1222 := Oom.fuse_neg _ _ _ _ _ _ q1216 rfl rfl rfl false false q1221
                           have q1223 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1212 q1222)
                           have q1224 := Oom.fuse_cancel _ _ _ _ _ _ q1217 q1165 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q1225 := Oom.fuse_both _ _ _ _ _ _ q1224 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q1226 := Oom.fuse_pos _ _ _ _ _ _ q1225 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1223
                           have q1227 := Oom.fuse_neg _ _ _ _ _ _ q1209 rfl rfl rfl false false q1226
                           have q1228 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1031 (Oom.dot (Int.negSucc 3) q1165 Oom.dotZ)))) _ q1205 q1227
                           have q1229 := Oom.fuse_right _ _ _ _ _ _ q11 q22 (Int.negSucc 3) (Int.negSucc 3) rfl
                           have q1230 := Oom.fuse_cancel _ _ _ _ _ _ q1229 q1031 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q1231 := Oom.fuse_both _ _ _ _ _ _ q1230 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                           have q1232 := Oom.fuse_pos _ _ _ _ _ _ q1192 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q48
                           have q1233 := Oom.fuse_pos _ _ _ _ _ _ q1188 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1232 q115
                           have q1234 := Oom.fuse_pos _ _ _ _ _ _ q1197 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1233 q131
                           have q1235 := Oom.fuse_pos _ _ _ _ _ _ q1231 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1234 (Oom.FM.Forward.toHolds _ _ q1228)
                           let q1236 := Oom.dot (Int.negSucc 9999) q3 (Oom.dot (Int.ofNat 4) q22 Oom.dotZ)
                           have q1237 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1023 (Oom.dot (Int.negSucc 0) q802 q1236)))) _ q1235
                           have q1238 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1036 q1204 q1237)
                           have q1239 := Oom.fuse_cancel _ _ _ _ _ _ q937 q802 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q1240 := Oom.fuse_cancel _ _ _ _ _ _ q1239 q1023 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1241 := Oom.fuse_both _ _ _ _ _ _ q1240 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1242 := Oom.fuse_pos _ _ _ _ _ _ q1241 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1238
                           have q1243 := Oom.fuse_neg _ _ _ _ _ _ q1029 rfl rfl rfl false false q1242
                           have q1244 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1025 q1243)
                           have q1245 := Oom.fuse_pos _ _ _ _ _ _ q1003 rfl rfl rfl true _ q1021 q1244
                           have q1246 := Oom.fuse_neg _ _ _ _ _ _ q998 rfl rfl rfl false false q1245
                           have q1247 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                             (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                           have q1248 := Oom.fuse_cancel _ _ _ _ _ _ q1247 q32 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1)
                             (@Eq.refl ℤ (Int.ofNat 0))
                           have q1249 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                           have q1250 := Oom.fuse_both _ _ _ _ _ _ q1248 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1249
                           have q1251 := Oom.fuse_pos _ _ _ _ _ _ q1250 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q48
                           have q1252 := Oom.fuse_right _ _ _ _ _ _ q1122 q32 (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                             (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                           have q1253 := Oom.fuse_cancel _ _ _ _ _ _ q1252 q27 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1254 := Oom.fuse_both _ _ _ _ _ _ q1253 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q1255 := Oom.fuse_pos _ _ _ _ _ _ q1254 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1251 q115
                           have q1256 := Oom.fuse_right _ _ _ _ _ _ q1117 q27 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                           have q1257 := Oom.fuse_cancel _ _ _ _ _ _ q1256 q22 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1258 := Oom.fuse_both _ _ _ _ _ _ q1257 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q1259 := Oom.fuse_pos _ _ _ _ _ _ q1258 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1255 q131
                           have q1260 := Oom.fuse_right _ _ _ _ _ _ q1113 q22 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                           have q1261 := Oom.fuse_cancel _ _ _ _ _ _ q1260 q3 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1262 := Oom.fuse_both _ _ _ _ _ _ q1261 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q1263 := Oom.fuse_pos _ _ _ _ _ _ q1262 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1259 q147
                           have q1264 := Oom.fuse_right _ _ _ _ _ _ q1109 q3 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
                           have q1265 := Oom.fuse_cancel _ _ _ _ _ _ q1264 q798 (Int.negSucc 999999999999999999) (Int.ofNat 1) rfl
                           have q1266 := Oom.fuse_both _ _ _ _ _ _ q1265 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q1267 := Oom.fuse_pos _ _ _ _ _ _ q1266 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1263 q858
                           have q1268 := Oom.fuse_right _ _ _ _ _ _ q11 q798 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                           have q1269 := Oom.fuse_cancel _ _ _ _ _ _ q1268 q800 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q1270 := Oom.fuse_both _ _ _ _ _ _ q1269 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q1271 := Oom.fuse_pos _ _ _ _ _ _ q1270 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1267 q874
                           have q1272 := Oom.fuse_right _ _ _ _ _ _ q11 q800 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q1273 := Oom.fuse_cancel _ _ _ _ _ _ q1272 q989 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q1274 := Oom.fuse_both _ _ _ _ _ _ q1273 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                           have q1275 := Oom.fuse_pos _ _ _ _ _ _ q1274 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1271 q1018
                           let q1276 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q979 (Oom.dot (Int.negSucc 0) q802 (Oom.dot (Int.negSucc 0) q800 q1236)))
                           have q1277 := Oom.FM.Forward.constImp (Oom.Miss false q1276) _ q1275
                           have q1278 := Oom.fuse_right _ _ _ _ _ _ q11 q22 (Int.ofNat 4) (Int.ofNat 4) rfl
                           have q1279 := Oom.fuse_right _ _ _ _ _ _ q1278 q3 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                           have q1280 := Oom.fuse_right _ _ _ _ _ _ q1279 q802 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q1281 := Oom.fuse_cancel _ _ _ _ _ _ q1280 q988 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q1282 := Oom.fuse_both _ _ _ _ _ _ q1281 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                           have q1283 := Oom.fuse_left _ _ _ _ _ _ q11 q22 (Int.ofNat 4) (Int.ofNat 4) rfl
                           have q1284 := Oom.fuse_left _ _ _ _ _ _ q1283 q3 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                           have q1285 := Oom.fuse_right _ _ _ _ _ _ q1284 q800 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                           have q1286 := Oom.fuse_cancel _ _ _ _ _ _ q1285 q802 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q1287 := Oom.fuse_both _ _ _ _ _ _ q1286 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                           have q1288 := Oom.fuse_left _ _ _ _ _ _ q1109 q22 (Int.ofNat 4) (Int.ofNat 4) rfl
                           have q1289 := Oom.fuse_left _ _ _ _ _ _ q1288 q3 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                           have q1290 := Oom.fuse_right _ _ _ _ _ _ q1289 q798 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
                           have q1291 := Oom.fuse_cancel _ _ _ _ _ _ q1290 q800 (Int.negSucc 999999999999999999) (Int.ofNat 1) rfl
                           have q1292 := Oom.fuse_both _ _ _ _ _ _ q1291 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                           have q1293 := Oom.fuse_left _ _ _ _ _ _ q1113 q22 (Int.ofNat 4) (Int.ofNat 4) rfl
                           have q1294 := Oom.fuse_both _ _ _ _ _ _ q1293 q3 (Int.negSucc 9999) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999) rfl
                           have q1295 := Oom.fuse_cancel _ _ _ _ _ _ q1294 q798 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1296 := Oom.fuse_both _ _ _ _ _ _ q1295 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q1297 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000010000) (Int.ofNat 1)
                           have q1298 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995)
                           have q1299 := Oom.fuse_both _ _ _ _ _ _ q1297 q22 (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995) q1298
                           have q1300 := Oom.fuse_cancel _ _ _ _ _ _ q1299 q3 (Int.negSucc 1000000000000000000000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1301 := Oom.fuse_both _ _ _ _ _ _ q1300 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q1302 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996) (Int.ofNat 1)
                           have q1303 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999)
                           have q1304 := Oom.fuse_right _ _ _ _ _ _ q1302 q27 (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999) q1303
                           have q1305 := Oom.fuse_cancel _ _ _ _ _ _ q1304 q22 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1306 := Oom.fuse_both _ _ _ _ _ _ q1305 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q1307 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000) (Int.ofNat 1)
                           have q1308 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999)
                           have q1309 := Oom.fuse_right _ _ _ _ _ _ q1307 q32 (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                             (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999) q1308
                           have q1310 := Oom.fuse_cancel _ _ _ _ _ _ q1309 q27 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1311 := Oom.fuse_both _ _ _ _ _ _ q1310 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q1312 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000)
                             (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                           have q1313 := Oom.fuse_cancel _ _ _ _ _ _ q1312 q32 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999)
                             (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1314 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                           have q1315 := Oom.fuse_both _ _ _ _ _ _ q1313 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1314
                           have q1316 := Oom.fuse_pos _ _ _ _ _ _ q1315 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q48
                           have q1317 := Oom.fuse_pos _ _ _ _ _ _ q1311 rfl rfl rfl false _ q1316 q115
                           have q1318 := Oom.fuse_pos _ _ _ _ _ _ q1306 rfl rfl rfl false _ q1317 q131
                           have q1319 := Oom.fuse_pos _ _ _ _ _ _ q1301 rfl rfl rfl false _ q1318 q147
                           have q1320 := Oom.fuse_pos _ _ _ _ _ _ q1296 rfl rfl rfl false _ q1319 q858
                           have q1321 := Oom.fuse_pos _ _ _ _ _ _ q1292 rfl rfl rfl false _ q1320 q874
                           have q1322 := Oom.fuse_pos _ _ _ _ _ _ q1287 rfl rfl rfl false _ q1321 q890
                           have q1323 := Oom.fuse_pos _ _ _ _ _ _ q1282 rfl rfl rfl false _ q1322 q1244
                           have q1324 := Oom.FM.Forward.constImp (Oom.Miss false q1276) _ q1323
                           have q1325 := Oom.FM.Forward.lift3 _ _ _ _ q993 q1246 q1277 q1324
                           have q1326 := Oom.fuse_cancel _ _ _ _ _ _ q975 q979 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q1327 := Oom.fuse_both _ _ _ _ _ _ q1326 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1328 := Oom.fuse_pos _ _ _ _ _ _ q1327 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1325)
                           have q1329 := Oom.fuse_neg _ _ _ _ _ _ q986 rfl rfl rfl false false q1328
                           have q1330 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q981 q1329)
                           have q1331 := Oom.fuse_pos _ _ _ _ _ _ q977 rfl rfl rfl true _ Oom.miss_zero q1330
                           have q1332 := Oom.fuse_right _ _ _ _ _ _ q2 q798 (Int.ofNat 10) (Int.negSucc 9) rfl
                           let q1333 := Oom.L (2 ^ c.dH)
                           have q1334 := Oom.fuse_left _ _ _ _ _ _ q1332 q1333 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q1335 := Oom.fuse_cancel _ _ _ _ _ _ q1334 q944 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q1336 := Oom.fuse_both _ _ _ _ _ _ q1335 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1337 := Oom.fuse_cancel _ _ _ _ _ _ q11 q798 (Int.negSucc 9) (Int.ofNat 10) rfl
                           let q1338 := Oom.V (10 * c.dJ)
                           have q1339 := Oom.fuse_cancel _ _ _ _ _ _ q1337 q1338 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q1340 := Oom.fuse_both _ _ _ _ _ _ q1339 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q1341 := Oom.Laws.V_mul_l_up _ _ _ (@Eq.refl ℕ (10 * c.dJ)) _ (@Eq.refl ℕ 10)
                           have q1342 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1338 (Oom.dot (Int.ofNat 10) q798 Oom.dotZ))) q1341
                           have q1343 := Oom.fuse_pos _ _ _ _ _ _ q1340 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1342
                           have q1344 := Oom.fuse_left _ _ _ _ _ _ q1332 q1338 (Int.ofNat 1) (Int.ofNat 1) rfl
                           let q1345 := Oom.V c.dH
                           have q1346 := Oom.fuse_cancel _ _ _ _ _ _ q1344 q1345 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q1347 := Oom.fuse_both _ _ _ _ _ _ q1346 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1348 := Oom.fuse_neg _ _ _ _ _ _ q1347 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1343
                           have q1349 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1345 (Oom.dot (Int.ofNat 1) q1338 Oom.dotZ)))) _ (Oom.Laws.V_le _ _ (Oom.eq_le _ _ (dH_eq c))) q1348
                           have q1350 := Oom.fuse_cancel _ _ _ _ _ _ q1337 q1345 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q1351 := Oom.fuse_both _ _ _ _ _ _ q1350 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q1352 := Oom.fuse_pos _ _ _ _ _ _ q1351 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1349)
                           have q1353 := Oom.fuse_left _ _ _ _ _ _ q1332 q1345 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q1354 := Oom.fuse_cancel _ _ _ _ _ _ q1353 q1333 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q1355 := Oom.fuse_both _ _ _ _ _ _ q1354 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1356 := Oom.fuse_neg _ _ _ _ _ _ q1355 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1352
                           have q1357 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1333 (Oom.dot (Int.ofNat 1) q1345 Oom.dotZ)))) _ (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ
                             (2 ^ c.dH))) q1356
                           have q1358 := Oom.fuse_cancel _ _ _ _ _ _ q1337 q1333 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q1359 := Oom.fuse_both _ _ _ _ _ _ q1358 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q1360 := Oom.fuse_pos _ _ _ _ _ _ q1359 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1357)
                           have q1361 := Oom.fuse_neg _ _ _ _ _ _ q1336 rfl rfl rfl false false q1360
                           have q1362 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q944 (Oom.dot (Int.ofNat 1) q1333 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (H_eq c))) q1361
                           have q1363 := Oom.fuse_pos _ _ _ _ _ _ q973 rfl rfl rfl true _ q1331 (Oom.FM.Forward.toHolds _ _ q1362)
                           have q1364 := Oom.fuse_neg _ _ _ _ _ _ q965 rfl rfl rfl false false q1363
                           have q1365 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10) (Int.ofNat 1)
                           have q1366 := Oom.fuse_right _ _ _ _ _ _ q1365 q3 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999) rfl
                           have q1367 := Oom.fuse_cancel _ _ _ _ _ _ q1366 q798 (Int.negSucc 9) (Int.ofNat 1) rfl
                           have q1368 := Oom.fuse_both _ _ _ _ _ _ q1367 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q1369 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000) (Int.ofNat 1)
                           have q1370 := Oom.fuse_right _ _ _ _ _ _ q1369 q22 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999999999999999999) rfl
                           have q1371 := Oom.fuse_cancel _ _ _ _ _ _ q1370 q3 (Int.negSucc 9999999999999999999) (Int.ofNat 1) rfl
                           have q1372 := Oom.fuse_both _ _ _ _ _ _ q1371 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q1373 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000000000000000000) (Int.ofNat 1)
                           have q1374 := Oom.fuse_right _ _ _ _ _ _ q1373 q27 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999999999999999999999999999999999999) rfl
                           have q1375 := Oom.fuse_cancel _ _ _ _ _ _ q1374 q22 (Int.negSucc 9999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1376 := Oom.fuse_both _ _ _ _ _ _ q1375 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q1377 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                           have q1378 := @Eq.refl ℤ (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                           have q1379 := Oom.fuse_right _ _ _ _ _ _ q1377 q32 (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                             (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q1378
                           have q1380 := Oom.fuse_cancel _ _ _ _ _ _ q1379 q27 (Int.negSucc 9999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1381 := Oom.fuse_both _ _ _ _ _ _ q1380 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q1382 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                             (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                           have q1383 := Oom.fuse_cancel _ _ _ _ _ _ q1382 q32 (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ
                             (Int.ofNat 0))
                           have q1384 := @Eq.refl ℤ (Int.negSucc 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                           have q1385 := Oom.fuse_both _ _ _ _ _ _ q1383 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1384
                           have q1386 := Oom.fuse_pos _ _ _ _ _ _ q1385 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q48
                           have q1387 := Oom.fuse_pos _ _ _ _ _ _ q1381 rfl rfl rfl false _ q1386 q115
                           have q1388 := Oom.fuse_pos _ _ _ _ _ _ q1376 rfl rfl rfl false _ q1387 q131
                           have q1389 := Oom.fuse_pos _ _ _ _ _ _ q1372 rfl rfl rfl false _ q1388 q147
                           have q1390 := Oom.fuse_pos _ _ _ _ _ _ q1368 rfl rfl rfl false _ q1389 q858
                           have q1393 := fun (q1391 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q944 (Oom.dot (Int.negSucc 0) q1333 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (H_eq c)))
                             (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q1333 q944 _ _ rfl) q1391)
                           have q1394 := Oom.fuse_right _ _ _ _ _ _ q2 q798 (Int.negSucc 9) (Int.ofNat 10) rfl
                           have q1395 := Oom.fuse_left _ _ _ _ _ _ q1394 q1333 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q1396 := Oom.fuse_cancel _ _ _ _ _ _ q1395 q944 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q1397 := Oom.fuse_both _ _ _ _ _ _ q1396 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1400 := fun (q1398 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1345 (Oom.dot (Int.negSucc 0) q1338 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (dH_eq c)))
                             (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q1338 q1345 _ _ rfl) q1398)
                           have q1401 := Oom.fuse_cancel _ _ _ _ _ _ q11 q798 (Int.ofNat 10) (Int.negSucc 9) rfl
                           have q1402 := Oom.fuse_cancel _ _ _ _ _ _ q1401 q1338 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q1403 := Oom.fuse_both _ _ _ _ _ _ q1402 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q1404 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ (10 * c.dJ)) _ (@Eq.refl ℕ 10)
                           have q1405 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1338 (Oom.dot (Int.negSucc 9) q798 Oom.dotZ))) q1404
                           have q1406 := Oom.fuse_pos _ _ _ _ _ _ q1403 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1405
                           have q1407 := Oom.fuse_left _ _ _ _ _ _ q1394 q1338 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q1408 := Oom.fuse_cancel _ _ _ _ _ _ q1407 q1345 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q1409 := Oom.fuse_both _ _ _ _ _ _ q1408 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1410 := Oom.fuse_neg _ _ _ _ _ _ q1409 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1406
                           have q1411 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1400 q1410)
                           have q1412 := Oom.fuse_cancel _ _ _ _ _ _ q1401 q1345 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q1413 := Oom.fuse_both _ _ _ _ _ _ q1412 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q1414 := Oom.fuse_pos _ _ _ _ _ _ q1413 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1411
                           have q1415 := Oom.fuse_left _ _ _ _ _ _ q1394 q1345 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q1416 := Oom.fuse_cancel _ _ _ _ _ _ q1415 q1333 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q1417 := Oom.fuse_both _ _ _ _ _ _ q1416 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1418 := Oom.fuse_neg _ _ _ _ _ _ q1417 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1414
                           have q1419 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1333 (Oom.dot (Int.negSucc 0) q1345 Oom.dotZ)))) _ (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ
                             (2 ^ c.dH))) q1418
                           have q1420 := Oom.fuse_cancel _ _ _ _ _ _ q1401 q1333 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q1421 := Oom.fuse_both _ _ _ _ _ _ q1420 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q1422 := Oom.fuse_pos _ _ _ _ _ _ q1421 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1419)
                           have q1423 := Oom.fuse_neg _ _ _ _ _ _ q1397 rfl rfl rfl false false q1422
                           have q1424 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1393 q1423)
                           have q1425 := Oom.fuse_right _ _ _ _ _ _ q11 q798 (Int.negSucc 9) (Int.negSucc 9) rfl
                           have q1426 := Oom.fuse_cancel _ _ _ _ _ _ q1425 q944 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q1427 := Oom.fuse_both _ _ _ _ _ _ q1426 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                           have q1428 := Oom.fuse_pos _ _ _ _ _ _ q1427 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1390 q1424
                           have q1429 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q918 (Oom.dot (Int.negSucc 0) q802 (Oom.dot (Int.negSucc 0) q800 (Oom.dot
                             (Int.ofNat 10) q798 q1236)))))) _ q1428
                           have q1430 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q956 q1364 q1429)
                           have q1431 := Oom.fuse_pos _ _ _ _ _ _ q942 rfl rfl rfl true _ Oom.miss_zero q1430
                           have q1432 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ q912) _ (shield_eq 360) (@Eq.refl Bool true)
                           have q1433 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 360)
                           have q1434 := Oom.fuse_right _ _ _ _ _ _ q1433 q22 (Int.negSucc 359) (Int.ofNat 1) rfl
                           have q1435 := Oom.fuse_left _ _ _ _ _ _ q1434 q1165 (Int.negSucc 359) (Int.negSucc 0) rfl
                           have q1436 := Oom.fuse_cancel _ _ _ _ _ _ q1435 q917 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q1437 := Oom.fuse_both _ _ _ _ _ _ q1436 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q1438 := Oom.fuse_neg _ _ _ _ _ _ q1437 rfl rfl rfl false false q1226
                           have q1439 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q917 (Oom.dot (Int.negSucc 359) q1165 Oom.dotZ)))) _ q1432 q1438
                           have q1440 := Oom.fuse_pos _ _ _ _ _ _ q935 rfl rfl rfl true _ q1431 (Oom.FM.Forward.toHolds _ _ q1439)
                           have q1441 := Oom.fuse_neg _ _ _ _ _ _ q927 rfl rfl rfl false false q1440
                           have q1442 := Oom.fuse_right _ _ _ _ _ _ q1279 q798 (Int.ofNat 10) (Int.ofNat 10) rfl
                           have q1443 := Oom.fuse_right _ _ _ _ _ _ q1442 q800 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q1444 := Oom.fuse_right _ _ _ _ _ _ q1443 q802 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q1445 := Oom.fuse_cancel _ _ _ _ _ _ q1444 q918 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1446 := Oom.fuse_both _ _ _ _ _ _ q1445 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                           have q1447 := Oom.fuse_left _ _ _ _ _ _ q1284 q798 (Int.ofNat 10) (Int.ofNat 10) rfl
                           have q1448 := Oom.fuse_both _ _ _ _ _ _ q1447 q800 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000) rfl
                           have q1449 := Oom.fuse_cancel _ _ _ _ _ _ q1448 q802 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1450 := Oom.fuse_both _ _ _ _ _ _ q1449 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q1451 := Oom.fuse_left _ _ _ _ _ _ q811 q22 (Int.ofNat 4) (Int.ofNat 4) rfl
                           have q1452 := Oom.fuse_left _ _ _ _ _ _ q1451 q3 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                           have q1453 := Oom.fuse_both _ _ _ _ _ _ q1452 q798 (Int.ofNat 10) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999989) rfl
                           have q1454 := Oom.fuse_cancel _ _ _ _ _ _ q1453 q800 (Int.negSucc 1000000000000000000) (Int.ofNat 1) rfl
                           have q1455 := Oom.fuse_both _ _ _ _ _ _ q1454 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                           have q1456 := Oom.fuse_left _ _ _ _ _ _ q816 q22 (Int.ofNat 4) (Int.ofNat 4) rfl
                           have q1457 := Oom.fuse_both _ _ _ _ _ _ q1456 q3 (Int.negSucc 9999) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999990000000000000009999) rfl
                           have q1458 := Oom.fuse_cancel _ _ _ _ _ _ q1457 q798 (Int.negSucc 1000000000000000000999999999999999989) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1459 := Oom.fuse_both _ _ _ _ _ _ q1458 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q1460 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990000000000000010000) (Int.ofNat 1)
                           have q1461 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999990000000000000009999999999999999999995)
                           have q1462 := Oom.fuse_both _ _ _ _ _ _ q1460 q22 (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999990000000000000009999999999999999999995) q1461
                           have q1463 := Oom.fuse_cancel _ _ _ _ _ _ q1462 q3 (Int.negSucc 1000000000000000000999999999999999990000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1464 := Oom.fuse_both _ _ _ _ _ _ q1463 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q1465 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990000000000000009999999999999999999996) (Int.ofNat 1)
                           have q1466 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999990000000000000009999999999999999999995999999999999999999)
                           have q1467 := Oom.fuse_right _ _ _ _ _ _ q1465 q27 (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999990000000000000009999999999999999999995999999999999999999) q1466
                           have q1468 := Oom.fuse_cancel _ _ _ _ _ _ q1467 q22 (Int.negSucc 1000000000000000000999999999999999990000000000000009999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1469 := Oom.fuse_both _ _ _ _ _ _ q1468 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q1470 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990000000000000009999999999999999999996000000000000000000) (Int.ofNat 1)
                           have q1471 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999990000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999)
                           have q1472 := Oom.fuse_right _ _ _ _ _ _ q1470 q32 (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                             (Int.negSucc 1000000000000000000999999999999999990000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999) q1471
                           have q1473 := Oom.fuse_cancel _ _ _ _ _ _ q1472 q27 (Int.negSucc 1000000000000000000999999999999999990000000000000009999999999999999999995999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1474 := Oom.fuse_both _ _ _ _ _ _ q1473 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q1475 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000)
                             (Int.ofNat 1000000000000000000999999999999999990000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                           have q1476 := Oom.fuse_cancel _ _ _ _ _ _ q1475 q32 (Int.negSucc 1000000000000000000999999999999999990000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999)
                             (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1477 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999990000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                           have q1478 := Oom.fuse_both _ _ _ _ _ _ q1476 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1477
                           have q1479 := Oom.fuse_pos _ _ _ _ _ _ q1478 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q48
                           have q1480 := Oom.fuse_pos _ _ _ _ _ _ q1474 rfl rfl rfl false _ q1479 q115
                           have q1481 := Oom.fuse_pos _ _ _ _ _ _ q1469 rfl rfl rfl false _ q1480 q131
                           have q1482 := Oom.fuse_pos _ _ _ _ _ _ q1464 rfl rfl rfl false _ q1481 q147
                           have q1483 := Oom.fuse_pos _ _ _ _ _ _ q1459 rfl rfl rfl false _ q1482 q858
                           have q1484 := Oom.fuse_pos _ _ _ _ _ _ q1455 rfl rfl rfl false _ q1483 q874
                           have q1485 := Oom.fuse_pos _ _ _ _ _ _ q1450 rfl rfl rfl false _ q1484 q890
                           have q1486 := Oom.fuse_pos _ _ _ _ _ _ q1446 rfl rfl rfl false _ q1485 q1430
                           let q1487 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q913 (Oom.dot (Int.negSucc 0) q802 (Oom.dot (Int.negSucc 0) q800 (Oom.dot (Int.ofNat 10) q798 (Oom.dot (Int.negSucc 9999) q3 (Oom.dot
                             (Int.negSucc 355) q22 Oom.dotZ))))))
                           have q1488 := Oom.FM.Forward.constImp (Oom.Miss false q1487) _ q1486
                           have q1489 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 360) (Int.ofNat 1)
                           have q1490 := Oom.fuse_right _ _ _ _ _ _ q1489 q27 (Int.negSucc 999999999999999999) (Int.negSucc 359999999999999999999) rfl
                           have q1491 := Oom.fuse_cancel _ _ _ _ _ _ q1490 q22 (Int.negSucc 359) (Int.ofNat 1) rfl
                           have q1492 := Oom.fuse_both _ _ _ _ _ _ q1491 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q1493 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 360000000000000000000) (Int.ofNat 1)
                           have q1494 := Oom.fuse_right _ _ _ _ _ _ q1493 q32 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 359999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                           have q1495 := Oom.fuse_cancel _ _ _ _ _ _ q1494 q27 (Int.negSucc 359999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1496 := Oom.fuse_both _ _ _ _ _ _ q1495 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q1497 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 360000000000000000000000000000000000000000000000000000000000000000000000000)
                             (Int.ofNat 360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                           have q1498 := Oom.fuse_cancel _ _ _ _ _ _ q1497 q32 (Int.negSucc 359999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1499 := @Eq.refl ℤ (Int.negSucc 360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                           have q1500 := Oom.fuse_both _ _ _ _ _ _ q1498 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1499
                           have q1501 := Oom.fuse_pos _ _ _ _ _ _ q1500 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q48
                           have q1502 := Oom.fuse_pos _ _ _ _ _ _ q1496 rfl rfl rfl false _ q1501 q115
                           have q1503 := Oom.fuse_pos _ _ _ _ _ _ q1492 rfl rfl rfl false _ q1502 q131
                           have q1504 := Oom.fuse_right _ _ _ _ _ _ q11 q22 (Int.negSucc 359) (Int.negSucc 359) rfl
                           have q1505 := Oom.fuse_cancel _ _ _ _ _ _ q1504 q917 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q1506 := Oom.fuse_both _ _ _ _ _ _ q1505 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                           have q1507 := Oom.fuse_pos _ _ _ _ _ _ q1506 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1503 (Oom.FM.Forward.toHolds _ _ q1439)
                           have q1508 := Oom.FM.Forward.constImp (Oom.Miss false q1487) _ q1507
                           have q1509 := Oom.FM.Forward.lift3 _ _ _ _ q923 q1441 q1488 q1508
                           have q1510 := Oom.fuse_cancel _ _ _ _ _ _ q908 q913 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q1511 := Oom.fuse_both _ _ _ _ _ _ q1510 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1512 := Oom.fuse_pos _ _ _ _ _ _ q1511 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1509)
                           have q1513 := Oom.fuse_left _ _ _ _ _ _ q900 q913 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q1514 := Oom.fuse_cancel _ _ _ _ _ _ q1513 q893 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1515 := Oom.fuse_both _ _ _ _ _ _ q1514 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1516 := Oom.fuse_neg _ _ _ _ _ _ q1515 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1512
                           have q1517 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q915 q1516)
                           have q1518 := Oom.fuse_pos _ _ _ _ _ _ q910 rfl rfl rfl true _ Oom.miss_zero q1517
                           have q1519 := Oom.fuse_neg _ _ _ _ _ _ q903 rfl rfl rfl true true q1518
                           have q1523 := fun (q1 : Nat.lt (budget c) (width (Signed (graphExp c)))) => have q895 := (fun (q892 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q8 (Oom.dot
                             (Int.negSucc 0) q893 Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q893 q8 _ _ rfl) q892) :); have q1520 := (Oom.FM.Forward.toHolds _ _
                             (Oom.FM.Forward.lift1 _ _ q895 q1519) :); have q1521 := (Oom.fuse_pos _ _ _ _ _ _ q805 rfl rfl rfl false _ q891 q1520 :);
                             (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q8 (Oom.dot (Int.ofNat 1) q6 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _
                                (@Signed.width_eq _))) q795 q1521 :)
                           exact Nat.le_of_not_gt q1523)
    unfold V; (set_option backward.isDefEq.respectTransparency false in
               rename_i qi1 qi2
               let q2 := graphSize c
               let q3 := graphExp c
               let q4 := budget c
               let q5 := Nat.card (Pin SignType ⊕ (R ⊕ Fin c.dH ⊕ Pin (Signed q3) ⊕ G) ⊕ Fin q4)
               let q6 := 3 * q5
               let q8 := Oom.L q6
               let q9 := Oom.L q5
               have q12 := fun (q7 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q8 (Oom.dot (Int.ofNat 1) q9 (Oom.dot (Int.ofNat 1) (Oom.L 3) Oom.dotZ))))) (q10 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
                 (Oom.dot (Int.negSucc 0) q8 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q6)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q8 _ _ _ (@Oom.Order.step _ _ _ q9 _ _ rfl) rfl) q7) q10
               have q13 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
               let q14 := Oom.V c.S
               have q15 := Oom.fuse_right _ _ _ _ _ _ q13 q14 (Int.ofNat 356) (Int.negSucc 355) rfl
               let q16 := Oom.V c.dp
               have q17 := Oom.fuse_right _ _ _ _ _ _ q15 q16 (Int.ofNat 10000) (Int.negSucc 9999) rfl
               let q18 := Oom.V c.dJ
               have q19 := Oom.fuse_right _ _ _ _ _ _ q17 q18 (Int.negSucc 9) (Int.ofNat 10) rfl
               let q20 := Oom.V c.dT
               have q21 := Oom.fuse_right _ _ _ _ _ _ q19 q20 (Int.ofNat 1) (Int.negSucc 0) rfl
               let q22 := Oom.V c.h
               have q23 := Oom.fuse_right _ _ _ _ _ _ q21 q22 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q24 := Oom.fuse_left _ _ _ _ _ _ q23 (Oom.L 3) (Int.ofNat 1) (Int.ofNat 1) rfl
               have q25 := Oom.fuse_left _ _ _ _ _ _ q24 q9 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q26 := Oom.fuse_cancel _ _ _ _ _ _ q25 q8 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q27 := Oom.fuse_both _ _ _ _ _ _ q26 Oom.dotU (Int.ofNat 0) (Int.ofNat 7) (Int.negSucc 6) rfl
               have q28 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
               have q29 := Oom.fuse_cancel _ _ _ _ _ _ q28 q14 (Int.negSucc 355) (Int.ofNat 356) rfl
               have q30 := Oom.fuse_cancel _ _ _ _ _ _ q29 q16 (Int.negSucc 9999) (Int.ofNat 10000) rfl
               have q31 := Oom.fuse_cancel _ _ _ _ _ _ q30 q18 (Int.ofNat 10) (Int.negSucc 9) rfl
               have q32 := Oom.fuse_cancel _ _ _ _ _ _ q31 q20 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q33 := Oom.fuse_cancel _ _ _ _ _ _ q32 q22 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q34 := Oom.fuse_left _ _ _ _ _ _ q33 (Oom.L 3) (Int.ofNat 1) (Int.ofNat 1) rfl
               have q35 := Oom.fuse_cancel _ _ _ _ _ _ q34 q9 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q36 := Oom.fuse_both _ _ _ _ _ _ q35 Oom.dotU (Int.negSucc 6) (Int.ofNat 5) (Int.negSucc 1) rfl
               have q37 := @Finite.instSum _ _ (@Signed.instFinitePin q3) (@Finite.of_fintype G qi2)
               have q38 := @Finite.instSum _ _ (@Finite.of_fintype (Fin c.dH) (Fin.fintype c.dH)) q37
               have q39 := @Finite.instSum _ _ (@Finite.instSum _ _ qi1 q38) (@Finite.of_fintype (Fin q4) (Fin.fintype q4))
               have q40 := Oom.eq_le _ _ (@Nat.card_sum _ _ instFinitePinSignType q39)
               let q41 := Nat.card ((R ⊕ Fin c.dH ⊕ Pin (Signed q3) ⊕ G) ⊕ Fin q4)
               let q42 := Nat.card (Pin SignType) + q41
               have q43 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q42))
               have q44 := Oom.fuse_left _ _ _ _ _ _ q28 q14 (Int.negSucc 355) (Int.negSucc 355) rfl
               have q45 := Oom.fuse_left _ _ _ _ _ _ q44 q16 (Int.negSucc 9999) (Int.negSucc 9999) rfl
               have q46 := Oom.fuse_left _ _ _ _ _ _ q45 q18 (Int.ofNat 10) (Int.ofNat 10) rfl
               have q47 := Oom.fuse_left _ _ _ _ _ _ q46 q20 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q48 := Oom.fuse_left _ _ _ _ _ _ q47 q22 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q49 := Oom.fuse_cancel _ _ _ _ _ _ q48 (Oom.L (Nat.card (Pin SignType))) (Int.ofNat 1) (Int.negSucc 0) rfl
               have q50 := Oom.fuse_both _ _ _ _ _ _ q49 Oom.dotU (Int.negSucc 3) (Int.ofNat 1) (Int.negSucc 2) rfl
               have q51 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001) (Int.ofNat 1)
               have q52 := Oom.fuse_left _ _ _ _ _ _ q51 q14 (Int.negSucc 355) (Int.negSucc 355) rfl
               have q53 := Oom.fuse_left _ _ _ _ _ _ q52 q16 (Int.negSucc 9999) (Int.negSucc 9999) rfl
               have q54 := Oom.fuse_both _ _ _ _ _ _ q53 q18 (Int.ofNat 10) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999989) rfl
               have q55 := Oom.fuse_cancel _ _ _ _ _ _ q54 q20 (Int.negSucc 1000000000000000000) (Int.ofNat 1) rfl
               have q56 := Oom.fuse_both _ _ _ _ _ _ q55 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) rfl
               have q57 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990) (Int.ofNat 1)
               have q58 := Oom.fuse_left _ _ _ _ _ _ q57 q14 (Int.negSucc 355) (Int.negSucc 355) rfl
               have q59 := Oom.fuse_both _ _ _ _ _ _ q58 q16 (Int.negSucc 9999) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999990000000000000009999) rfl
               have q60 := Oom.fuse_cancel _ _ _ _ _ _ q59 q18 (Int.negSucc 1000000000000000000999999999999999989) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q61 := Oom.fuse_both _ _ _ _ _ _ q60 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) rfl
               have q62 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990000000000000010000) (Int.ofNat 1)
               have q63 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999990000000000000010000000000000000000355)
               have q64 := Oom.fuse_both _ _ _ _ _ _ q62 q14 (Int.negSucc 355) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999990000000000000010000000000000000000355) q63
               have q65 := Oom.fuse_cancel _ _ _ _ _ _ q64 q16 (Int.negSucc 1000000000000000000999999999999999990000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q66 := Oom.fuse_both _ _ _ _ _ _ q65 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
               have q67 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990000000000000010000000000000000000356) (Int.ofNat 1)
               have q68 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999990000000000000010000000000000000000355999999999999999999)
               let q69 := Oom.V c.dS
               have q70 := Oom.fuse_right _ _ _ _ _ _ q67 q69 (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999990000000000000010000000000000000000355999999999999999999) q68
               have q71 := Oom.fuse_cancel _ _ _ _ _ _ q70 q14 (Int.negSucc 1000000000000000000999999999999999990000000000000010000000000000000000355) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q72 := Oom.fuse_both _ _ _ _ _ _ q71 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
               have q73 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990000000000000010000000000000000000356000000000000000000) (Int.ofNat 1)
               have q74 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999990000000000000010000000000000000000355999999999999999999999999999999999999999999999999999999999999999999999999)
               let q75 := Oom.V c.M
               have q76 := Oom.fuse_right _ _ _ _ _ _ q73 q75 (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                 (Int.negSucc 1000000000000000000999999999999999990000000000000010000000000000000000355999999999999999999999999999999999999999999999999999999999999999999999999) q74
               have q77 := Oom.fuse_cancel _ _ _ _ _ _ q76 q69 (Int.negSucc 1000000000000000000999999999999999990000000000000010000000000000000000355999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q78 := Oom.fuse_both _ _ _ _ _ _ q77 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
               have q81 := fun (q79 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q75 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (M_lower c)
                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q75 _ _ rfl) q79)
               have q82 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
               have q83 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q82)
               have q84 := Oom.fuse_cancel _ _ _ _ _ _ q28 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
               have q85 := Oom.fuse_both _ _ _ _ _ _ q84 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
               have q86 := Oom.fuse_pos _ _ _ _ _ _ q85 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q83
               have q87 := Oom.fuse_left _ _ _ _ _ _ q13 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
               have q88 := Oom.fuse_cancel _ _ _ _ _ _ q87 q75 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q89 := Oom.fuse_both _ _ _ _ _ _ q88 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
               have q90 := Oom.fuse_neg _ _ _ _ _ _ q89 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q86
               have q91 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q81 q90)
               have q92 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990000000000000010000000000000000000356000000000000000000000000000000000000000000000000000000000000000000000000)
                 (Int.ofNat 1000000000000000000999999999999999990000000000000010000000000000000000356000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003)
               have q93 := Oom.fuse_cancel _ _ _ _ _ _ q92 q75 (Int.negSucc 1000000000000000000999999999999999990000000000000010000000000000000000355999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1)
                 (@Eq.refl ℤ (Int.ofNat 0))
               have q94 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999990000000000000010000000000000000000356000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002)
               have q95 := Oom.fuse_both _ _ _ _ _ _ q93 Oom.dotU (Int.negSucc 2) (Int.negSucc 999999999999999999) (Int.negSucc 0) q94
               have q96 := Oom.fuse_pos _ _ _ _ _ _ q95 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q91
               let q98 := Oom.V (shield 1000000000000000000 * c.R)
               have q100 := fun (q97 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q69 (Oom.dot (Int.negSucc 0) q98 Oom.dotZ)))) => Oom.Laws.V_le _ _ (dS_lower c) (@Oom.Order.restore _ _ _ _
                 (@Oom.Order.step _ _ q98 q69 _ _ rfl) q97)
               have q101 := Oom.fuse_right _ _ _ _ _ _ q13 q75 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) rfl
               have q102 := Oom.fuse_left _ _ _ _ _ _ q101 q98 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q103 := Oom.fuse_cancel _ _ _ _ _ _ q102 q69 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q104 := Oom.fuse_both _ _ _ _ _ _ q103 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q105 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
               have q106 := Oom.fuse_right _ _ _ _ _ _ q105 q75 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
               have q107 := Oom.fuse_left _ _ _ _ _ _ q106 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
               have q108 := Oom.fuse_cancel _ _ _ _ _ _ q107 q98 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q109 := Oom.fuse_both _ _ _ _ _ _ q108 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               let q111 := Oom.V (shield 1000000000000000000 * c.R0)
               have q113 := fun (q110 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) q111 Oom.dotZ)))) => Oom.Laws.V_le _ _ (R_lower c) (@Oom.Order.restore _ _ _ _
                 (@Oom.Order.step _ _ q111 _ _ _ rfl) q110)
               have q114 := Oom.fuse_right _ _ _ _ _ _ q13 q75 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
               have q115 := Oom.fuse_left _ _ _ _ _ _ q114 q111 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q116 := Oom.fuse_cancel _ _ _ _ _ _ q115 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q117 := Oom.fuse_both _ _ _ _ _ _ q116 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q118 := Oom.fuse_right _ _ _ _ _ _ q105 q75 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
               have q119 := Oom.fuse_left _ _ _ _ _ _ q118 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
               have q120 := Oom.fuse_cancel _ _ _ _ _ _ q119 q111 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q121 := Oom.fuse_both _ _ _ _ _ _ q120 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               let q123 := Oom.V (shield 1000000000000000000 * c.M)
               have q125 := fun (q122 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) q123 Oom.dotZ)))) => Oom.Laws.V_le _ _ (R0_lower c) (@Oom.Order.restore _ _ _ _
                 (@Oom.Order.step _ _ q123 _ _ _ rfl) q122)
               have q126 := Oom.fuse_right _ _ _ _ _ _ q13 q75 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
               have q127 := Oom.fuse_left _ _ _ _ _ _ q126 q123 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q128 := Oom.fuse_cancel _ _ _ _ _ _ q127 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q129 := Oom.fuse_both _ _ _ _ _ _ q128 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q130 := Oom.fuse_cancel _ _ _ _ _ _ q28 q75 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
               have q131 := Oom.fuse_cancel _ _ _ _ _ _ q130 q123 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q132 := Oom.fuse_both _ _ _ _ _ _ q131 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q133 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q123 (Oom.dot (Int.negSucc 999999999999999999) q75 Oom.dotZ))) (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
                 (shield_eq 1000000000000000000))
               have q134 := Oom.fuse_pos _ _ _ _ _ _ q132 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q133
               have q135 := Oom.fuse_neg _ _ _ _ _ _ q129 rfl rfl rfl false false q134
               have q136 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q125 q135)
               have q137 := Oom.fuse_cancel _ _ _ _ _ _ q130 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
               have q138 := Oom.fuse_both _ _ _ _ _ _ q137 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q139 := Oom.fuse_pos _ _ _ _ _ _ q138 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q136
               have q140 := Oom.fuse_neg _ _ _ _ _ _ q121 rfl rfl rfl false false q139
               have q141 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q111 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R0) Oom.dotZ)))) _
                 (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q140
               have q142 := Oom.fuse_cancel _ _ _ _ _ _ q28 q75 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
               have q143 := Oom.fuse_cancel _ _ _ _ _ _ q142 q111 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q144 := Oom.fuse_both _ _ _ _ _ _ q143 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q145 := Oom.fuse_pos _ _ _ _ _ _ q144 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q141)
               have q146 := Oom.fuse_neg _ _ _ _ _ _ q117 rfl rfl rfl false false q145
               have q147 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q113 q146)
               have q148 := Oom.fuse_cancel _ _ _ _ _ _ q142 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
               have q149 := Oom.fuse_both _ _ _ _ _ _ q148 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q150 := Oom.fuse_pos _ _ _ _ _ _ q149 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q147
               have q151 := Oom.fuse_neg _ _ _ _ _ _ q109 rfl rfl rfl false false q150
               have q152 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q98 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R) Oom.dotZ)))) _
                 (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q151
               have q153 := Oom.fuse_cancel _ _ _ _ _ _ q28 q75 (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
               have q154 := Oom.fuse_cancel _ _ _ _ _ _ q153 q98 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q155 := Oom.fuse_both _ _ _ _ _ _ q154 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q156 := Oom.fuse_pos _ _ _ _ _ _ q155 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q152)
               have q157 := Oom.fuse_neg _ _ _ _ _ _ q104 rfl rfl rfl false false q156
               have q158 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q100 q157)
               have q159 := Oom.fuse_pos _ _ _ _ _ _ q78 rfl rfl rfl true _ q96 q158
               let q161 := Oom.V (shield 1000000000000000000 * c.dS)
               have q163 := fun (q160 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q14 (Oom.dot (Int.negSucc 0) q161 Oom.dotZ)))) => Oom.Laws.V_le _ _ (S_lower c) (@Oom.Order.restore _ _ _ _
                 (@Oom.Order.step _ _ q161 q14 _ _ rfl) q160)
               have q164 := Oom.fuse_right _ _ _ _ _ _ q13 q69 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
               have q165 := Oom.fuse_left _ _ _ _ _ _ q164 q161 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q166 := Oom.fuse_cancel _ _ _ _ _ _ q165 q14 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q167 := Oom.fuse_both _ _ _ _ _ _ q166 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q168 := Oom.fuse_cancel _ _ _ _ _ _ q28 q69 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
               have q169 := Oom.fuse_cancel _ _ _ _ _ _ q168 q161 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q170 := Oom.fuse_both _ _ _ _ _ _ q169 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q171 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q161 (Oom.dot (Int.negSucc 999999999999999999) q69 Oom.dotZ))) (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
                 (shield_eq 1000000000000000000))
               have q172 := Oom.fuse_pos _ _ _ _ _ _ q170 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q171
               have q173 := Oom.fuse_neg _ _ _ _ _ _ q167 rfl rfl rfl false false q172
               have q174 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q163 q173)
               have q175 := Oom.fuse_pos _ _ _ _ _ _ q72 rfl rfl rfl true _ q159 q174
               let q177 := Oom.V (shield 1000000000000000000 * c.S)
               have q179 := fun (q176 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q16 (Oom.dot (Int.negSucc 0) q177 Oom.dotZ)))) => Oom.Laws.V_le _ _ (dp_lower c) (@Oom.Order.restore _ _ _ _
                 (@Oom.Order.step _ _ q177 q16 _ _ rfl) q176)
               have q180 := Oom.fuse_right _ _ _ _ _ _ q13 q14 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
               have q181 := Oom.fuse_left _ _ _ _ _ _ q180 q177 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q182 := Oom.fuse_cancel _ _ _ _ _ _ q181 q16 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q183 := Oom.fuse_both _ _ _ _ _ _ q182 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q184 := Oom.fuse_cancel _ _ _ _ _ _ q28 q14 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
               have q185 := Oom.fuse_cancel _ _ _ _ _ _ q184 q177 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q186 := Oom.fuse_both _ _ _ _ _ _ q185 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q187 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q177 (Oom.dot (Int.negSucc 999999999999999999) q14 Oom.dotZ))) (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
                 (shield_eq 1000000000000000000))
               have q188 := Oom.fuse_pos _ _ _ _ _ _ q186 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q187
               have q189 := Oom.fuse_neg _ _ _ _ _ _ q183 rfl rfl rfl false false q188
               have q190 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q179 q189)
               have q191 := Oom.fuse_pos _ _ _ _ _ _ q66 rfl rfl rfl true _ q175 q190
               let q193 := Oom.V (shield 1000000000000000000 * c.dp)
               have q195 := fun (q192 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q18 (Oom.dot (Int.negSucc 0) q193 Oom.dotZ)))) => Oom.Laws.V_le _ _ (dJ_lower c) (@Oom.Order.restore _ _ _ _
                 (@Oom.Order.step _ _ q193 q18 _ _ rfl) q192)
               have q196 := Oom.fuse_right _ _ _ _ _ _ q13 q16 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
               have q197 := Oom.fuse_left _ _ _ _ _ _ q196 q193 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q198 := Oom.fuse_cancel _ _ _ _ _ _ q197 q18 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q199 := Oom.fuse_both _ _ _ _ _ _ q198 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q200 := Oom.fuse_cancel _ _ _ _ _ _ q28 q16 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
               have q201 := Oom.fuse_cancel _ _ _ _ _ _ q200 q193 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q202 := Oom.fuse_both _ _ _ _ _ _ q201 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q203 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q193 (Oom.dot (Int.negSucc 999999999999999999) q16 Oom.dotZ))) (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
                 (shield_eq 1000000000000000000))
               have q204 := Oom.fuse_pos _ _ _ _ _ _ q202 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q203
               have q205 := Oom.fuse_neg _ _ _ _ _ _ q199 rfl rfl rfl false false q204
               have q206 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q195 q205)
               have q207 := Oom.fuse_pos _ _ _ _ _ _ q61 rfl rfl rfl true _ q191 q206
               let q209 := Oom.V (shield 1000000000000000000 * c.dJ)
               have q211 := fun (q208 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q20 (Oom.dot (Int.negSucc 0) q209 Oom.dotZ)))) => Oom.Laws.V_le _ _ (dT_lower c) (@Oom.Order.restore _ _ _ _
                 (@Oom.Order.step _ _ q209 q20 _ _ rfl) q208)
               have q212 := Oom.fuse_right _ _ _ _ _ _ q13 q18 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
               have q213 := Oom.fuse_left _ _ _ _ _ _ q212 q209 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q214 := Oom.fuse_cancel _ _ _ _ _ _ q213 q20 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q215 := Oom.fuse_both _ _ _ _ _ _ q214 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q216 := Oom.fuse_cancel _ _ _ _ _ _ q28 q18 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
               have q217 := Oom.fuse_cancel _ _ _ _ _ _ q216 q209 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q218 := Oom.fuse_both _ _ _ _ _ _ q217 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q219 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q209 (Oom.dot (Int.negSucc 999999999999999999) q18 Oom.dotZ))) (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
                 (shield_eq 1000000000000000000))
               have q220 := Oom.fuse_pos _ _ _ _ _ _ q218 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q219
               have q221 := Oom.fuse_neg _ _ _ _ _ _ q215 rfl rfl rfl false false q220
               have q222 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q211 q221)
               have q223 := Oom.fuse_pos _ _ _ _ _ _ q56 rfl rfl rfl true _ q207 q222
               let q225 := Oom.V (shield 1000000000000000000 * c.dT)
               have q227 := fun (q224 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q22 (Oom.dot (Int.negSucc 0) q225 Oom.dotZ)))) => Oom.Laws.V_le _ _ (h_lower c) (@Oom.Order.restore _ _ _ _
                 (@Oom.Order.step _ _ q225 q22 _ _ rfl) q224)
               have q228 := Oom.fuse_right _ _ _ _ _ _ q13 q20 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
               have q229 := Oom.fuse_left _ _ _ _ _ _ q228 q225 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q230 := Oom.fuse_cancel _ _ _ _ _ _ q229 q22 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q231 := Oom.fuse_both _ _ _ _ _ _ q230 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q232 := Oom.fuse_cancel _ _ _ _ _ _ q28 q20 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
               have q233 := Oom.fuse_cancel _ _ _ _ _ _ q232 q225 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q234 := Oom.fuse_both _ _ _ _ _ _ q233 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q235 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q225 (Oom.dot (Int.negSucc 999999999999999999) q20 Oom.dotZ))) (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
                 (shield_eq 1000000000000000000))
               have q236 := Oom.fuse_pos _ _ _ _ _ _ q234 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q235
               have q237 := Oom.fuse_neg _ _ _ _ _ _ q231 rfl rfl rfl false false q236
               have q238 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q227 q237)
               have q239 := Oom.fuse_both _ _ _ _ _ _ q46 q20 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000) rfl
               have q240 := Oom.fuse_cancel _ _ _ _ _ _ q239 q22 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q241 := Oom.fuse_both _ _ _ _ _ _ q240 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
               have q242 := Oom.fuse_pos _ _ _ _ _ _ q241 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q223 q238
               have q243 := Oom.eq_le _ _ (@card_pin SignType instBusSignType)
               have q244 := Oom.fuse_cancel _ _ _ _ _ _ q28 (Oom.L (width SignType)) (Int.ofNat 1) (Int.negSucc 0) rfl
               have q245 := Oom.fuse_both _ _ _ _ _ _ q244 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
               have q246 := Oom.fuse_left _ _ _ _ _ _ q13 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
               have q247 := Oom.fuse_cancel _ _ _ _ _ _ q246 (Oom.L (width SignType)) (Int.negSucc 0) (Int.negSucc 0) rfl
               have q248 := Oom.fuse_both _ _ _ _ _ _ q247 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) rfl
               have q249 := Oom.fuse_cancel _ _ _ _ _ _ q28 (Oom.L 2) (Int.ofNat 1) (Int.negSucc 0) rfl
               have q250 := Oom.fuse_both _ _ _ _ _ _ q249 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
               have q251 := Oom.fuse_pos _ _ _ _ _ _ q250 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 2 rfl 1 (@Eq.refl Bool true)))
               have q252 := Oom.fuse_neg _ _ _ _ _ _ q248 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q251
               have q253 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (width SignType)) (Oom.dot (Int.ofNat 1) (Oom.L 2) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
                 (Oom.eq_le _ _ width_sign)) q252
               have q254 := Oom.fuse_pos _ _ _ _ _ _ q245 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q253)
               have q255 := Oom.fuse_left _ _ _ _ _ _ q13 (Oom.L (width SignType)) (Int.ofNat 1) (Int.ofNat 1) rfl
               have q256 := Oom.fuse_cancel _ _ _ _ _ _ q255 (Oom.L (Nat.card (Pin SignType))) (Int.negSucc 0) (Int.negSucc 0) rfl
               have q257 := Oom.fuse_both _ _ _ _ _ _ q256 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) rfl
               have q258 := Oom.fuse_neg _ _ _ _ _ _ q257 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q254
               have q259 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card (Pin SignType))) (Oom.dot (Int.ofNat 1) (Oom.L (width SignType)) Oom.dotZ)))) _
                 (Oom.Laws.L_leRow _ _ q243) q258
               have q260 := Oom.fuse_pos _ _ _ _ _ _ q50 rfl rfl rfl true _ q242 (Oom.FM.Forward.toHolds _ _ q259)
               have q261 := Oom.fuse_left _ _ _ _ _ _ q23 (Oom.L (Nat.card (Pin SignType))) (Int.ofNat 1) (Int.ofNat 1) rfl
               let q262 := Oom.L q42
               have q263 := Oom.fuse_cancel _ _ _ _ _ _ q261 q262 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q264 := Oom.fuse_both _ _ _ _ _ _ q263 Oom.dotU (Int.ofNat 1) (Int.ofNat 5) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
               have q265 := Oom.fuse_neg _ _ _ _ _ _ q264 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q260
               let q266 := Nat.card (R ⊕ Fin c.dH ⊕ Pin (Signed q3) ⊕ G)
               let q267 := Nat.card (Fin q4)
               let q268 := q266 + q267
               have q269 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q268))
               let q270 := Nat.card (Fin c.dH ⊕ Pin (Signed q3) ⊕ G)
               let q271 := Nat.card R + q270
               have q272 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q271))
               have q273 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2)
               have q274 := Oom.fuse_cancel _ _ _ _ _ _ q273 q14 (Int.negSucc 355) (Int.ofNat 356) rfl
               have q275 := Oom.fuse_cancel _ _ _ _ _ _ q274 q16 (Int.negSucc 9999) (Int.ofNat 10000) rfl
               have q276 := Oom.fuse_cancel _ _ _ _ _ _ q275 q18 (Int.ofNat 10) (Int.negSucc 9) rfl
               have q277 := Oom.fuse_cancel _ _ _ _ _ _ q276 q20 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q278 := Oom.fuse_cancel _ _ _ _ _ _ q277 q22 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q279 := Oom.fuse_cancel _ _ _ _ _ _ q278 (Oom.L (Nat.card R)) (Int.ofNat 1) (Int.negSucc 0) rfl
               have q280 := Oom.fuse_both _ _ _ _ _ _ q279 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 0) rfl
               let q282 := c.s ^ shield 360
               let q283 := Oom.L (c.E / c.H * q282)
               let q284 := Oom.L q282
               let q285 := Oom.L (c.E / c.H)
               have q288 := fun (q281 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q283 (Oom.dot (Int.ofNat 1) q284 (Oom.dot (Int.ofNat 1) q285 Oom.dotZ))))) (q286 : Oom.Miss false (Oom.dot
                 (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q283 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ q282 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q283 _ _ _
                 (@Oom.Order.step _ _ q285 q284 _ _ rfl) rfl) q281) q286
               have q289 := Oom.fuse_left _ _ _ _ _ _ q23 q285 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q290 := Oom.fuse_left _ _ _ _ _ _ q289 q284 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
               have q291 := Oom.fuse_cancel _ _ _ _ _ _ q290 q283 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q292 := Oom.fuse_both _ _ _ _ _ _ q291 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q293 := Oom.fuse_both _ _ _ _ _ _ q28 q14 (Int.negSucc 355) (Int.ofNat 360) (Int.ofNat 4) rfl
               have q294 := Oom.fuse_left _ _ _ _ _ _ q293 q16 (Int.negSucc 9999) (Int.negSucc 9999) rfl
               have q295 := Oom.fuse_left _ _ _ _ _ _ q294 q18 (Int.ofNat 10) (Int.ofNat 10) rfl
               have q296 := Oom.fuse_left _ _ _ _ _ _ q295 q20 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q297 := Oom.fuse_left _ _ _ _ _ _ q296 q22 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q298 := Oom.fuse_left _ _ _ _ _ _ q297 q285 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q299 := Oom.fuse_cancel _ _ _ _ _ _ q298 q284 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q300 := Oom.fuse_both _ _ _ _ _ _ q299 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q301 := Oom.fuse_cancel _ _ _ _ _ _ q28 q14 (Int.ofNat 4) (Int.negSucc 3) rfl
               have q302 := Oom.fuse_cancel _ _ _ _ _ _ q301 q16 (Int.negSucc 9999) (Int.ofNat 10000) rfl
               have q303 := Oom.fuse_cancel _ _ _ _ _ _ q302 q18 (Int.ofNat 10) (Int.negSucc 9) rfl
               have q304 := Oom.fuse_cancel _ _ _ _ _ _ q303 q20 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q305 := Oom.fuse_cancel _ _ _ _ _ _ q304 q22 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q306 := Oom.fuse_cancel _ _ _ _ _ _ q305 q285 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q307 := Oom.fuse_both _ _ _ _ _ _ q306 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               let q309 := Oom.L c.H
               let q310 := Oom.L c.E
               have q313 := fun (q308 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q285 (Oom.dot (Int.negSucc 0) q309 (Oom.dot (Int.ofNat 1) q310 Oom.dotZ))))) (q311 : Oom.Miss false (Oom.dot
                 (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q285 Oom.dotZ))) => And.left (Oom.Laws.L_div_up _ _ _ (@Eq.refl ℕ (c.E / c.H))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q285 _ _ _
                 (@Oom.Order.step _ _ q310 q309 _ _ rfl) rfl) q308) q311
               have q314 := Oom.fuse_right _ _ _ _ _ _ q13 q14 (Int.negSucc 3) (Int.ofNat 4) rfl
               have q315 := Oom.fuse_right _ _ _ _ _ _ q314 q16 (Int.ofNat 10000) (Int.negSucc 9999) rfl
               have q316 := Oom.fuse_right _ _ _ _ _ _ q315 q18 (Int.negSucc 9) (Int.ofNat 10) rfl
               have q317 := Oom.fuse_right _ _ _ _ _ _ q316 q20 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q318 := Oom.fuse_right _ _ _ _ _ _ q317 q22 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q319 := Oom.fuse_left _ _ _ _ _ _ q318 q310 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q320 := Oom.fuse_left _ _ _ _ _ _ q319 q309 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q321 := Oom.fuse_cancel _ _ _ _ _ _ q320 q285 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q322 := Oom.fuse_both _ _ _ _ _ _ q321 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q323 := Oom.fuse_left _ _ _ _ _ _ q28 q14 (Int.ofNat 4) (Int.ofNat 4) rfl
               have q324 := Oom.fuse_left _ _ _ _ _ _ q323 q16 (Int.negSucc 9999) (Int.negSucc 9999) rfl
               have q325 := Oom.fuse_cancel _ _ _ _ _ _ q324 q18 (Int.ofNat 10) (Int.negSucc 9) rfl
               have q326 := Oom.fuse_left _ _ _ _ _ _ q325 q20 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q327 := Oom.fuse_left _ _ _ _ _ _ q326 q22 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q328 := Oom.fuse_left _ _ _ _ _ _ q327 q310 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q329 := Oom.fuse_cancel _ _ _ _ _ _ q328 q309 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q330 := Oom.fuse_both _ _ _ _ _ _ q329 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q331 := Oom.fuse_cancel _ _ _ _ _ _ q302 q20 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q332 := Oom.fuse_cancel _ _ _ _ _ _ q331 q22 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q333 := Oom.fuse_cancel _ _ _ _ _ _ q332 q310 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q334 := Oom.fuse_both _ _ _ _ _ _ q333 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q335 := Oom.fuse_right _ _ _ _ _ _ q315 q20 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q336 := Oom.fuse_right _ _ _ _ _ _ q335 q22 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               let q337 := Oom.L (c.T * c.P)
               have q338 := Oom.fuse_left _ _ _ _ _ _ q336 q337 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
               have q339 := Oom.fuse_cancel _ _ _ _ _ _ q338 q310 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q340 := Oom.fuse_both _ _ _ _ _ _ q339 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               let q342 := Oom.L c.P
               let q343 := Oom.L c.T
               let q345 := Oom.dot (Int.negSucc 0) q337 Oom.dotZ
               have q346 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (c.T * c.P))
               have q348 := fun (q341 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q337 (Oom.dot (Int.ofNat 1) q342 (Oom.dot (Int.ofNat 1) q343 Oom.dotZ))))) (q344 : Oom.Miss false (Oom.dot
                 (Int.negSucc 0) Oom.dotU q345)) => And.left q346 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q337 _ _ _ (@Oom.Order.step _ _ q343 q342 _ _ rfl) rfl) q341) q344
               have q349 := Oom.fuse_left _ _ _ _ _ _ q335 q343 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q350 := Oom.fuse_right _ _ _ _ _ _ q349 q22 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q351 := Oom.fuse_left _ _ _ _ _ _ q350 q342 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
               have q352 := Oom.fuse_cancel _ _ _ _ _ _ q351 q337 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q353 := Oom.fuse_both _ _ _ _ _ _ q352 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q354 := Oom.fuse_left _ _ _ _ _ _ q302 q20 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q355 := Oom.fuse_left _ _ _ _ _ _ q354 q343 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
               have q356 := Oom.fuse_cancel _ _ _ _ _ _ q355 q22 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q357 := Oom.fuse_cancel _ _ _ _ _ _ q356 q342 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q358 := Oom.fuse_both _ _ _ _ _ _ q357 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q359 := Oom.fuse_right _ _ _ _ _ _ q13 q20 (Int.ofNat 1) (Int.negSucc 0) rfl
               let q360 := 2 ^ c.dT
               let q361 := Oom.L q360
               have q362 := Oom.fuse_left _ _ _ _ _ _ q359 q361 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q363 := Oom.fuse_cancel _ _ _ _ _ _ q362 q343 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q364 := Oom.fuse_both _ _ _ _ _ _ q363 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q365 := Oom.fuse_cancel _ _ _ _ _ _ q28 q20 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q366 := Oom.fuse_cancel _ _ _ _ _ _ q365 q361 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q367 := Oom.fuse_both _ _ _ _ _ _ q366 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q368 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q361 (Oom.dot (Int.ofNat 1) q20 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ q360))
               have q369 := Oom.fuse_pos _ _ _ _ _ _ q367 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q368
               have q370 := Oom.fuse_neg _ _ _ _ _ _ q364 rfl rfl rfl false false q369
               have q371 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q343 (Oom.dot (Int.ofNat 1) q361 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (T_eq c))) q370
               have q372 := Oom.fuse_cancel _ _ _ _ _ _ q365 q343 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q373 := Oom.fuse_both _ _ _ _ _ _ q372 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q374 := Oom.fuse_pos _ _ _ _ _ _ q373 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q371)
               have q375 := Oom.fuse_right _ _ _ _ _ _ q315 q22 (Int.ofNat 1) (Int.negSucc 0) rfl
               let q376 := 2 ^ c.h
               let q377 := q376 * c.h
               let q378 := q377 / c.s ^ 4
               let q379 := Oom.L q378
               have q380 := Oom.fuse_left _ _ _ _ _ _ q375 q379 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
               have q381 := Oom.fuse_cancel _ _ _ _ _ _ q380 q342 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q382 := Oom.fuse_both _ _ _ _ _ _ q381 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               let q384 := Oom.L (c.s ^ 4)
               let q385 := Oom.L q377
               let q387 := Oom.dot (Int.negSucc 0) q379 Oom.dotZ
               have q389 := fun (q383 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q379 (Oom.dot (Int.negSucc 0) q384 (Oom.dot (Int.ofNat 1) q385 Oom.dotZ))))) (q386 : Oom.Miss false (Oom.dot
                 (Int.negSucc 0) Oom.dotU q387)) => And.left (Oom.Laws.L_div_up _ _ _ (@Eq.refl ℕ q378)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q379 _ _ _ (@Oom.Order.step _ _ q385 q384 _ _ rfl) rfl) q383) q386
               have q390 := Oom.fuse_left _ _ _ _ _ _ q375 q385 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q391 := Oom.fuse_left _ _ _ _ _ _ q390 q384 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q392 := Oom.fuse_cancel _ _ _ _ _ _ q391 q379 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q393 := Oom.fuse_both _ _ _ _ _ _ q392 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q394 := Oom.fuse_left _ _ _ _ _ _ q301 q16 (Int.negSucc 9999) (Int.negSucc 9999) rfl
               have q395 := Oom.fuse_left _ _ _ _ _ _ q394 q22 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q396 := Oom.fuse_left _ _ _ _ _ _ q395 q385 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
               have q397 := Oom.fuse_cancel _ _ _ _ _ _ q396 q384 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q398 := Oom.fuse_both _ _ _ _ _ _ q397 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q399 := Oom.fuse_cancel _ _ _ _ _ _ q28 q16 (Int.negSucc 9999) (Int.ofNat 10000) rfl
               have q400 := Oom.fuse_cancel _ _ _ _ _ _ q399 q22 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q401 := Oom.fuse_cancel _ _ _ _ _ _ q400 q385 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q402 := Oom.fuse_both _ _ _ _ _ _ q401 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               let q404 := Oom.L c.h
               let q405 := Oom.L q376
               let q407 := Oom.dot (Int.negSucc 0) q385 Oom.dotZ
               have q409 := fun (q403 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q385 (Oom.dot (Int.ofNat 1) q404 (Oom.dot (Int.ofNat 1) q405 Oom.dotZ))))) (q406 : Oom.Miss false (Oom.dot
                 (Int.negSucc 0) Oom.dotU q407)) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q377)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q385 _ _ _ (@Oom.Order.step _ _ q405 q404 _ _ rfl) rfl) q403) q406
               have q410 := Oom.fuse_right _ _ _ _ _ _ q13 q16 (Int.ofNat 10000) (Int.negSucc 9999) rfl
               have q411 := Oom.fuse_right _ _ _ _ _ _ q410 q22 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q412 := Oom.fuse_left _ _ _ _ _ _ q411 q405 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q413 := Oom.fuse_left _ _ _ _ _ _ q412 q404 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
               have q414 := Oom.fuse_cancel _ _ _ _ _ _ q413 q385 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q415 := Oom.fuse_both _ _ _ _ _ _ q414 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q416 := Oom.fuse_left _ _ _ _ _ _ q399 q22 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q417 := Oom.fuse_left _ _ _ _ _ _ q416 q405 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q418 := Oom.fuse_cancel _ _ _ _ _ _ q417 q404 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q419 := Oom.fuse_both _ _ _ _ _ _ q418 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q420 := Oom.fuse_cancel _ _ _ _ _ _ q28 q22 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q421 := Oom.fuse_cancel _ _ _ _ _ _ q420 q405 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q422 := Oom.fuse_both _ _ _ _ _ _ q421 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q423 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q405 (Oom.dot (Int.ofNat 1) q22 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ q376))
               have q424 := Oom.fuse_pos _ _ _ _ _ _ q422 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q423
               let q425 := c.p ^ shield 10000
               have q426 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ q425) _ (shield_eq 10000) (@Eq.refl Bool true)
               have q427 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 10000)
               have q428 := Oom.fuse_right _ _ _ _ _ _ q427 q16 (Int.ofNat 10000) (Int.negSucc 0) rfl
               let q429 := Oom.L c.p
               have q430 := Oom.fuse_left _ _ _ _ _ _ q428 q429 (Int.ofNat 10000) (Int.ofNat 1) rfl
               let q431 := Oom.L q425
               have q432 := Oom.fuse_cancel _ _ _ _ _ _ q430 q431 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q433 := Oom.fuse_both _ _ _ _ _ _ q432 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q434 := Oom.fuse_right _ _ _ _ _ _ q13 q16 (Int.ofNat 1) (Int.negSucc 0) rfl
               let q435 := Oom.L (2 ^ c.dp)
               have q436 := Oom.fuse_left _ _ _ _ _ _ q434 q435 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q437 := Oom.fuse_cancel _ _ _ _ _ _ q436 q429 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q438 := Oom.fuse_both _ _ _ _ _ _ q437 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q439 := Oom.fuse_cancel _ _ _ _ _ _ q28 q16 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q440 := Oom.fuse_cancel _ _ _ _ _ _ q439 q435 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q441 := Oom.fuse_both _ _ _ _ _ _ q440 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q442 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q435 (Oom.dot (Int.ofNat 1) q16 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dp)))
               have q443 := Oom.fuse_pos _ _ _ _ _ _ q441 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q442
               have q444 := Oom.fuse_neg _ _ _ _ _ _ q438 rfl rfl rfl false false q443
               have q445 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q429 (Oom.dot (Int.ofNat 1) q435 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (p_eq c))) q444
               have q446 := Oom.fuse_cancel _ _ _ _ _ _ q439 q429 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q447 := Oom.fuse_both _ _ _ _ _ _ q446 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q448 := Oom.fuse_pos _ _ _ _ _ _ q447 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q445)
               have q449 := Oom.fuse_neg _ _ _ _ _ _ q433 rfl rfl rfl false false q448
               have q450 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000) (Int.ofNat 1)
               have q451 := Oom.fuse_right _ _ _ _ _ _ q450 q14 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999) rfl
               have q452 := Oom.fuse_cancel _ _ _ _ _ _ q451 q16 (Int.negSucc 9999) (Int.ofNat 1) rfl
               have q453 := Oom.fuse_both _ _ _ _ _ _ q452 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q454 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000) (Int.ofNat 1)
               have q455 := Oom.fuse_right _ _ _ _ _ _ q454 q69 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999999999999999999999) rfl
               have q456 := Oom.fuse_cancel _ _ _ _ _ _ q455 q14 (Int.negSucc 9999999999999999999999) (Int.ofNat 1) rfl
               have q457 := Oom.fuse_both _ _ _ _ _ _ q456 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q458 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000000000000000000000) (Int.ofNat 1)
               have q459 := Oom.fuse_right _ _ _ _ _ _ q458 q75 (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                 (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
               have q460 := Oom.fuse_cancel _ _ _ _ _ _ q459 q69 (Int.negSucc 9999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q461 := Oom.fuse_both _ _ _ _ _ _ q460 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q462 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                 (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
               have q463 := Oom.fuse_cancel _ _ _ _ _ _ q462 q75 (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q464 := @Eq.refl ℤ (Int.negSucc 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
               have q465 := Oom.fuse_both _ _ _ _ _ _ q463 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q464
               have q466 := Oom.fuse_pos _ _ _ _ _ _ q465 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q91
               have q467 := Oom.fuse_pos _ _ _ _ _ _ q461 rfl rfl rfl true _ q466 q158
               have q468 := Oom.fuse_pos _ _ _ _ _ _ q457 rfl rfl rfl true _ q467 q174
               have q469 := Oom.fuse_pos _ _ _ _ _ _ q453 rfl rfl rfl true _ q468 q190
               have q470 := Oom.fuse_cancel _ _ _ _ _ _ q410 q431 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q471 := Oom.fuse_both _ _ _ _ _ _ q470 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
               have q472 := Oom.fuse_neg _ _ _ _ _ _ q471 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q469
               let q473 := Oom.dot (Int.negSucc 0) q431 Oom.dotZ
               have q474 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q431 (Oom.dot (Int.ofNat 10000) q429 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                 (Int.negSucc 0) Oom.dotU q473)) _ q426 q449 q472
               have q475 := Oom.fuse_cancel _ _ _ _ _ _ q399 q431 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q476 := Oom.fuse_both _ _ _ _ _ _ q475 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q477 := Oom.fuse_pos _ _ _ _ _ _ q476 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q474)
               have q478 := Oom.fuse_left _ _ _ _ _ _ q410 q431 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q479 := Oom.fuse_cancel _ _ _ _ _ _ q478 q404 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q480 := Oom.fuse_both _ _ _ _ _ _ q479 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q481 := Oom.fuse_neg _ _ _ _ _ _ q480 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q477
               have q482 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q404 (Oom.dot (Int.ofNat 1) q431 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (h_eq c))) q481
               have q483 := Oom.fuse_pos _ _ _ _ _ _ q419 rfl rfl rfl true _ q424 (Oom.FM.Forward.toHolds _ _ q482)
               have q484 := Oom.fuse_neg _ _ _ _ _ _ q415 rfl rfl rfl false false q483
               have q485 := Oom.fuse_left _ _ _ _ _ _ q28 q16 (Int.negSucc 9999) (Int.negSucc 9999) rfl
               have q486 := Oom.fuse_right _ _ _ _ _ _ q485 q20 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
               have q487 := Oom.fuse_cancel _ _ _ _ _ _ q486 q22 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q488 := Oom.fuse_both _ _ _ _ _ _ q487 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q489 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000) (Int.ofNat 1)
               have q490 := Oom.fuse_left _ _ _ _ _ _ q489 q16 (Int.negSucc 9999) (Int.negSucc 9999) rfl
               have q491 := Oom.fuse_right _ _ _ _ _ _ q490 q18 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
               have q492 := Oom.fuse_cancel _ _ _ _ _ _ q491 q20 (Int.negSucc 999999999999999999) (Int.ofNat 1) rfl
               have q493 := Oom.fuse_both _ _ _ _ _ _ q492 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
               have q494 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000) (Int.ofNat 1)
               have q495 := Oom.fuse_both _ _ _ _ _ _ q494 q16 (Int.negSucc 9999) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999) rfl
               have q496 := Oom.fuse_cancel _ _ _ _ _ _ q495 q18 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q497 := Oom.fuse_both _ _ _ _ _ _ q496 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q498 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000010000) (Int.ofNat 1)
               have q499 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999)
               have q500 := Oom.fuse_right _ _ _ _ _ _ q498 q14 (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999) q499
               have q501 := Oom.fuse_cancel _ _ _ _ _ _ q500 q16 (Int.negSucc 1000000000000000000000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q502 := Oom.fuse_both _ _ _ _ _ _ q501 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q503 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000010000000000000000000000) (Int.ofNat 1)
               have q504 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999999999999999999999)
               have q505 := Oom.fuse_right _ _ _ _ _ _ q503 q69 (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999999999999999999999) q504
               have q506 := Oom.fuse_cancel _ _ _ _ _ _ q505 q14 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q507 := Oom.fuse_both _ _ _ _ _ _ q506 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q508 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000) (Int.ofNat 1)
               have q509 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
               have q510 := Oom.fuse_right _ _ _ _ _ _ q508 q75 (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q509
               have q511 := Oom.fuse_cancel _ _ _ _ _ _ q510 q69 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q512 := Oom.fuse_both _ _ _ _ _ _ q511 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q513 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                 (Int.ofNat 1000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
               have q514 := Oom.fuse_cancel _ _ _ _ _ _ q513 q75 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1)
                 (@Eq.refl ℤ (Int.ofNat 0))
               have q515 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
               have q516 := Oom.fuse_both _ _ _ _ _ _ q514 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q515
               have q517 := Oom.fuse_pos _ _ _ _ _ _ q516 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q91
               have q518 := Oom.fuse_pos _ _ _ _ _ _ q512 rfl rfl rfl true _ q517 q158
               have q519 := Oom.fuse_pos _ _ _ _ _ _ q507 rfl rfl rfl true _ q518 q174
               have q520 := Oom.fuse_pos _ _ _ _ _ _ q502 rfl rfl rfl true _ q519 q190
               have q521 := Oom.fuse_pos _ _ _ _ _ _ q497 rfl rfl rfl true _ q520 q206
               have q522 := Oom.fuse_pos _ _ _ _ _ _ q493 rfl rfl rfl true _ q521 q222
               have q523 := Oom.fuse_pos _ _ _ _ _ _ q488 rfl rfl rfl true _ q522 q238
               have q524 := Oom.fuse_cancel _ _ _ _ _ _ q411 q385 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q525 := Oom.fuse_both _ _ _ _ _ _ q524 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q526 := Oom.fuse_neg _ _ _ _ _ _ q525 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q523
               have q527 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q409 q484 q526)
               have q528 := Oom.fuse_pos _ _ _ _ _ _ q402 rfl rfl rfl true _ Oom.miss_zero q527
               have q529 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.s ^ 4)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
               have q530 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 4)
               have q531 := Oom.fuse_right _ _ _ _ _ _ q530 q14 (Int.negSucc 3) (Int.ofNat 1) rfl
               let q532 := Oom.L c.s
               have q533 := Oom.fuse_left _ _ _ _ _ _ q531 q532 (Int.negSucc 3) (Int.negSucc 0) rfl
               have q534 := Oom.fuse_cancel _ _ _ _ _ _ q533 q384 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q535 := Oom.fuse_both _ _ _ _ _ _ q534 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               let q537 := 2 ^ c.S
               let q538 := Oom.L q537
               have q540 := fun (q536 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q532 (Oom.dot (Int.negSucc 0) q538 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (s_eq c)))
                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q538 q532 _ _ rfl) q536)
               have q541 := Oom.fuse_right _ _ _ _ _ _ q13 q14 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q542 := Oom.fuse_left _ _ _ _ _ _ q541 q538 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q543 := Oom.fuse_cancel _ _ _ _ _ _ q542 q532 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q544 := Oom.fuse_both _ _ _ _ _ _ q543 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q545 := Oom.fuse_cancel _ _ _ _ _ _ q28 q14 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q546 := Oom.fuse_cancel _ _ _ _ _ _ q545 q538 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q547 := Oom.fuse_both _ _ _ _ _ _ q546 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q548 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q538 (Oom.dot (Int.negSucc 0) q14 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ q537))
               have q549 := Oom.fuse_pos _ _ _ _ _ _ q547 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q548
               have q550 := Oom.fuse_neg _ _ _ _ _ _ q544 rfl rfl rfl false false q549
               have q551 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q540 q550)
               have q552 := Oom.fuse_cancel _ _ _ _ _ _ q545 q532 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q553 := Oom.fuse_both _ _ _ _ _ _ q552 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q554 := Oom.fuse_pos _ _ _ _ _ _ q553 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q551
               have q555 := Oom.fuse_neg _ _ _ _ _ _ q535 rfl rfl rfl false false q554
               have q556 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q384 (Oom.dot (Int.negSucc 3) q532 Oom.dotZ)))) _ q529 q555
               have q557 := Oom.fuse_pos _ _ _ _ _ _ q398 rfl rfl rfl true _ q528 (Oom.FM.Forward.toHolds _ _ q556)
               have q558 := Oom.fuse_neg _ _ _ _ _ _ q393 rfl rfl rfl false false q557
               have q559 := Oom.fuse_left _ _ _ _ _ _ q489 q14 (Int.ofNat 4) (Int.ofNat 4) rfl
               have q560 := Oom.fuse_left _ _ _ _ _ _ q559 q16 (Int.negSucc 9999) (Int.negSucc 9999) rfl
               have q561 := Oom.fuse_right _ _ _ _ _ _ q560 q18 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
               have q562 := Oom.fuse_cancel _ _ _ _ _ _ q561 q20 (Int.negSucc 999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q563 := Oom.fuse_both _ _ _ _ _ _ q562 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
               have q564 := Oom.fuse_left _ _ _ _ _ _ q494 q14 (Int.ofNat 4) (Int.ofNat 4) rfl
               have q565 := Oom.fuse_both _ _ _ _ _ _ q564 q16 (Int.negSucc 9999) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999) rfl
               have q566 := Oom.fuse_cancel _ _ _ _ _ _ q565 q18 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q567 := Oom.fuse_both _ _ _ _ _ _ q566 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q568 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996) (Int.ofNat 1)
               have q569 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999)
               have q570 := Oom.fuse_right _ _ _ _ _ _ q568 q69 (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999) q569
               have q571 := Oom.fuse_cancel _ _ _ _ _ _ q570 q14 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q572 := Oom.fuse_both _ _ _ _ _ _ q571 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q573 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000) (Int.ofNat 1)
               have q574 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999)
               have q575 := Oom.fuse_right _ _ _ _ _ _ q573 q75 (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999) q574
               have q576 := Oom.fuse_cancel _ _ _ _ _ _ q575 q69 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q577 := Oom.fuse_both _ _ _ _ _ _ q576 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q578 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000)
                 (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
               have q579 := Oom.fuse_cancel _ _ _ _ _ _ q578 q75 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1)
                 (@Eq.refl ℤ (Int.ofNat 0))
               have q580 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
               have q581 := Oom.fuse_both _ _ _ _ _ _ q579 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q580
               have q582 := Oom.fuse_pos _ _ _ _ _ _ q581 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q91
               have q583 := Oom.fuse_pos _ _ _ _ _ _ q577 rfl rfl rfl true _ q582 q158
               have q584 := Oom.fuse_pos _ _ _ _ _ _ q572 rfl rfl rfl true _ q583 q174
               have q585 := Oom.fuse_both _ _ _ _ _ _ q498 q14 (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995) rfl
               have q586 := Oom.fuse_cancel _ _ _ _ _ _ q585 q16 (Int.negSucc 1000000000000000000000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q587 := Oom.fuse_both _ _ _ _ _ _ q586 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q588 := Oom.fuse_pos _ _ _ _ _ _ q587 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q584 q190
               have q589 := Oom.fuse_pos _ _ _ _ _ _ q567 rfl rfl rfl true _ q588 q206
               have q590 := Oom.fuse_pos _ _ _ _ _ _ q563 rfl rfl rfl true _ q589 q222
               have q591 := Oom.fuse_right _ _ _ _ _ _ q324 q20 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
               have q592 := Oom.fuse_cancel _ _ _ _ _ _ q591 q22 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q593 := Oom.fuse_both _ _ _ _ _ _ q592 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q594 := Oom.fuse_pos _ _ _ _ _ _ q593 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q590 q238
               have q595 := Oom.fuse_cancel _ _ _ _ _ _ q375 q379 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q596 := Oom.fuse_both _ _ _ _ _ _ q595 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q597 := Oom.fuse_neg _ _ _ _ _ _ q596 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q594
               have q598 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q389 q558 q597)
               have q599 := Oom.fuse_cancel _ _ _ _ _ _ q302 q22 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q600 := Oom.fuse_cancel _ _ _ _ _ _ q599 q379 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q601 := Oom.fuse_both _ _ _ _ _ _ q600 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q602 := Oom.fuse_pos _ _ _ _ _ _ q601 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q598
               have q603 := Oom.fuse_neg _ _ _ _ _ _ q382 rfl rfl rfl false false q602
               have q604 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q342 (Oom.dot (Int.ofNat 1) q379 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@P_eq c))) q603
               have q605 := Oom.fuse_pos _ _ _ _ _ _ q358 rfl rfl rfl true _ q374 (Oom.FM.Forward.toHolds _ _ q604)
               have q606 := Oom.fuse_neg _ _ _ _ _ _ q353 rfl rfl rfl false false q605
               have q607 := Oom.fuse_left _ _ _ _ _ _ q51 q14 (Int.ofNat 4) (Int.ofNat 4) rfl
               have q608 := Oom.fuse_left _ _ _ _ _ _ q607 q16 (Int.negSucc 9999) (Int.negSucc 9999) rfl
               have q609 := Oom.fuse_right _ _ _ _ _ _ q608 q18 (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999999) rfl
               have q610 := Oom.fuse_cancel _ _ _ _ _ _ q609 q20 (Int.negSucc 1000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q611 := Oom.fuse_both _ _ _ _ _ _ q610 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
               have q612 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000) (Int.ofNat 1)
               have q613 := Oom.fuse_left _ _ _ _ _ _ q612 q14 (Int.ofNat 4) (Int.ofNat 4) rfl
               have q614 := Oom.fuse_both _ _ _ _ _ _ q613 q16 (Int.negSucc 9999) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000001000000000000000000000000000000009999) rfl
               have q615 := Oom.fuse_cancel _ _ _ _ _ _ q614 q18 (Int.negSucc 1000000000000000000999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q616 := Oom.fuse_both _ _ _ _ _ _ q615 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
               have q617 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000010000) (Int.ofNat 1)
               have q618 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995)
               have q619 := Oom.fuse_both _ _ _ _ _ _ q617 q14 (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) q618
               have q620 := Oom.fuse_cancel _ _ _ _ _ _ q619 q16 (Int.negSucc 1000000000000000001000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q621 := Oom.fuse_both _ _ _ _ _ _ q620 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q622 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996) (Int.ofNat 1)
               have q623 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999)
               have q624 := Oom.fuse_right _ _ _ _ _ _ q622 q69 (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999) q623
               have q625 := Oom.fuse_cancel _ _ _ _ _ _ q624 q14 (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q626 := Oom.fuse_both _ _ _ _ _ _ q625 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q627 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000) (Int.ofNat 1)
               have q628 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999)
               have q629 := Oom.fuse_right _ _ _ _ _ _ q627 q75 (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                 (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999) q628
               have q630 := Oom.fuse_cancel _ _ _ _ _ _ q629 q69 (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q631 := Oom.fuse_both _ _ _ _ _ _ q630 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q632 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000)
                 (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
               have q633 := Oom.fuse_cancel _ _ _ _ _ _ q632 q75 (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1)
                 (@Eq.refl ℤ (Int.ofNat 0))
               have q634 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
               have q635 := Oom.fuse_both _ _ _ _ _ _ q633 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q634
               have q636 := Oom.fuse_pos _ _ _ _ _ _ q635 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q91
               have q637 := Oom.fuse_pos _ _ _ _ _ _ q631 rfl rfl rfl true _ q636 q158
               have q638 := Oom.fuse_pos _ _ _ _ _ _ q626 rfl rfl rfl true _ q637 q174
               have q639 := Oom.fuse_pos _ _ _ _ _ _ q621 rfl rfl rfl true _ q638 q190
               have q640 := Oom.fuse_pos _ _ _ _ _ _ q616 rfl rfl rfl true _ q639 q206
               have q641 := Oom.fuse_pos _ _ _ _ _ _ q611 rfl rfl rfl true _ q640 q222
               have q642 := Oom.fuse_both _ _ _ _ _ _ q324 q20 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000) rfl
               have q643 := Oom.fuse_cancel _ _ _ _ _ _ q642 q22 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q644 := Oom.fuse_both _ _ _ _ _ _ q643 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q645 := Oom.fuse_pos _ _ _ _ _ _ q644 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q641 q238
               have q646 := Oom.fuse_cancel _ _ _ _ _ _ q336 q337 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q647 := Oom.fuse_both _ _ _ _ _ _ q646 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q648 := Oom.fuse_neg _ _ _ _ _ _ q647 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q645
               have q649 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q348 q606 q648)
               have q650 := Oom.fuse_cancel _ _ _ _ _ _ q332 q337 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q651 := Oom.fuse_both _ _ _ _ _ _ q650 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q652 := Oom.fuse_pos _ _ _ _ _ _ q651 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q649
               have q653 := Oom.fuse_neg _ _ _ _ _ _ q340 rfl rfl rfl false false q652
               have q654 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q310 (Oom.dot (Int.ofNat 1) q337 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (E_eq c))) q653
               have q655 := Oom.fuse_pos _ _ _ _ _ _ q334 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q654)
               let q657 := Oom.L (2 ^ c.dH)
               have q659 := fun (q656 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q309 (Oom.dot (Int.negSucc 0) q657 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (H_eq c)))
                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q657 q309 _ _ rfl) q656)
               have q660 := Oom.fuse_right _ _ _ _ _ _ q13 q18 (Int.negSucc 9) (Int.ofNat 10) rfl
               have q661 := Oom.fuse_left _ _ _ _ _ _ q660 q657 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q662 := Oom.fuse_cancel _ _ _ _ _ _ q661 q309 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q663 := Oom.fuse_both _ _ _ _ _ _ q662 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               let q665 := Oom.V c.dH
               let q666 := 10 * c.dJ
               let q667 := Oom.V q666
               have q669 := fun (q664 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q665 (Oom.dot (Int.negSucc 0) q667 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (dH_eq c)))
                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q667 q665 _ _ rfl) q664)
               have q670 := Oom.fuse_cancel _ _ _ _ _ _ q28 q18 (Int.ofNat 10) (Int.negSucc 9) rfl
               have q671 := Oom.fuse_cancel _ _ _ _ _ _ q670 q667 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q672 := Oom.fuse_both _ _ _ _ _ _ q671 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q673 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ q666) _ (@Eq.refl ℕ 10)
               have q674 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q667 (Oom.dot (Int.negSucc 9) q18 Oom.dotZ))) q673
               have q675 := Oom.fuse_pos _ _ _ _ _ _ q672 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q674
               have q676 := Oom.fuse_left _ _ _ _ _ _ q660 q667 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q677 := Oom.fuse_cancel _ _ _ _ _ _ q676 q665 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q678 := Oom.fuse_both _ _ _ _ _ _ q677 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q679 := Oom.fuse_neg _ _ _ _ _ _ q678 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q675
               have q680 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q669 q679)
               have q681 := Oom.fuse_cancel _ _ _ _ _ _ q670 q665 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q682 := Oom.fuse_both _ _ _ _ _ _ q681 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q683 := Oom.fuse_pos _ _ _ _ _ _ q682 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q680
               have q684 := Oom.fuse_left _ _ _ _ _ _ q660 q665 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q685 := Oom.fuse_cancel _ _ _ _ _ _ q684 q657 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q686 := Oom.fuse_both _ _ _ _ _ _ q685 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q687 := Oom.fuse_neg _ _ _ _ _ _ q686 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q683
               have q688 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q657 (Oom.dot (Int.negSucc 0) q665 Oom.dotZ)))) _ (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dH))) q687
               have q689 := Oom.fuse_cancel _ _ _ _ _ _ q670 q657 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q690 := Oom.fuse_both _ _ _ _ _ _ q689 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q691 := Oom.fuse_pos _ _ _ _ _ _ q690 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q688)
               have q692 := Oom.fuse_neg _ _ _ _ _ _ q663 rfl rfl rfl false false q691
               have q693 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q659 q692)
               have q694 := Oom.fuse_pos _ _ _ _ _ _ q330 rfl rfl rfl true _ q655 q693
               have q695 := Oom.fuse_neg _ _ _ _ _ _ q322 rfl rfl rfl false false q694
               have q696 := Oom.fuse_left _ _ _ _ _ _ q324 q18 (Int.ofNat 10) (Int.ofNat 10) rfl
               have q697 := Oom.fuse_both _ _ _ _ _ _ q696 q20 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000) (@Eq.refl ℤ (Int.negSucc 1000000000000000000))
               have q698 := Oom.fuse_cancel _ _ _ _ _ _ q697 q22 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q699 := Oom.fuse_both _ _ _ _ _ _ q698 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q700 := Oom.fuse_left _ _ _ _ _ _ q57 q14 (Int.ofNat 4) (Int.ofNat 4) rfl
               have q701 := Oom.fuse_both _ _ _ _ _ _ q700 q16 (Int.negSucc 9999) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999990000000000000009999) rfl
               have q702 := Oom.fuse_cancel _ _ _ _ _ _ q701 q18 (Int.negSucc 1000000000000000000999999999999999989) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q703 := Oom.fuse_both _ _ _ _ _ _ q702 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q704 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990000000000000009999999999999999999996) (Int.ofNat 1)
               have q705 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999990000000000000009999999999999999999995999999999999999999)
               have q706 := Oom.fuse_right _ _ _ _ _ _ q704 q69 (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999990000000000000009999999999999999999995999999999999999999) q705
               have q707 := Oom.fuse_cancel _ _ _ _ _ _ q706 q14 (Int.negSucc 1000000000000000000999999999999999990000000000000009999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q708 := Oom.fuse_both _ _ _ _ _ _ q707 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q709 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990000000000000009999999999999999999996000000000000000000) (Int.ofNat 1)
               have q710 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999990000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999)
               have q711 := Oom.fuse_right _ _ _ _ _ _ q709 q75 (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                 (Int.negSucc 1000000000000000000999999999999999990000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999) q710
               have q712 := Oom.fuse_cancel _ _ _ _ _ _ q711 q69 (Int.negSucc 1000000000000000000999999999999999990000000000000009999999999999999999995999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q713 := Oom.fuse_both _ _ _ _ _ _ q712 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q714 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000)
                 (Int.ofNat 1000000000000000000999999999999999990000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
               have q715 := Oom.fuse_cancel _ _ _ _ _ _ q714 q75 (Int.negSucc 1000000000000000000999999999999999990000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1)
                 (@Eq.refl ℤ (Int.ofNat 0))
               have q716 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999990000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
               have q717 := Oom.fuse_both _ _ _ _ _ _ q715 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q716
               have q718 := Oom.fuse_pos _ _ _ _ _ _ q717 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q91
               have q719 := Oom.fuse_pos _ _ _ _ _ _ q713 rfl rfl rfl true _ q718 q158
               have q720 := Oom.fuse_pos _ _ _ _ _ _ q708 rfl rfl rfl true _ q719 q174
               have q721 := Oom.fuse_both _ _ _ _ _ _ q62 q14 (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999990000000000000009999999999999999999995) rfl
               have q722 := Oom.fuse_cancel _ _ _ _ _ _ q721 q16 (Int.negSucc 1000000000000000000999999999999999990000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q723 := Oom.fuse_both _ _ _ _ _ _ q722 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q724 := Oom.fuse_pos _ _ _ _ _ _ q723 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q720 q190
               have q725 := Oom.fuse_pos _ _ _ _ _ _ q703 rfl rfl rfl true _ q724 q206
               have q726 := Oom.fuse_both _ _ _ _ _ _ q608 q18 (Int.ofNat 10) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999989) rfl
               have q727 := Oom.fuse_cancel _ _ _ _ _ _ q726 q20 (Int.negSucc 1000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q728 := Oom.fuse_both _ _ _ _ _ _ q727 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q729 := Oom.fuse_pos _ _ _ _ _ _ q728 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q725 q222
               have q730 := Oom.fuse_pos _ _ _ _ _ _ q699 rfl rfl rfl true _ q729 q238
               have q731 := Oom.fuse_cancel _ _ _ _ _ _ q318 q285 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q732 := Oom.fuse_both _ _ _ _ _ _ q731 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q733 := Oom.fuse_neg _ _ _ _ _ _ q732 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q730
               have q734 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q313 q695 q733)
               have q735 := Oom.fuse_pos _ _ _ _ _ _ q307 rfl rfl rfl true _ Oom.miss_zero q734
               have q736 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ q282) _ (shield_eq 360) (@Eq.refl Bool true)
               have q737 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 360)
               have q738 := Oom.fuse_right _ _ _ _ _ _ q737 q14 (Int.ofNat 360) (Int.negSucc 0) rfl
               have q739 := Oom.fuse_left _ _ _ _ _ _ q738 q532 (Int.ofNat 360) (Int.ofNat 1) rfl
               have q740 := Oom.fuse_cancel _ _ _ _ _ _ q739 q284 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q741 := Oom.fuse_both _ _ _ _ _ _ q740 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q742 := Oom.fuse_right _ _ _ _ _ _ q13 q14 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q743 := Oom.fuse_left _ _ _ _ _ _ q742 q538 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q744 := Oom.fuse_cancel _ _ _ _ _ _ q743 q532 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q745 := Oom.fuse_both _ _ _ _ _ _ q744 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q746 := Oom.fuse_cancel _ _ _ _ _ _ q28 q14 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q747 := Oom.fuse_cancel _ _ _ _ _ _ q746 q538 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q748 := Oom.fuse_both _ _ _ _ _ _ q747 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q749 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q538 (Oom.dot (Int.ofNat 1) q14 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ q537))
               have q750 := Oom.fuse_pos _ _ _ _ _ _ q748 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q749
               have q751 := Oom.fuse_neg _ _ _ _ _ _ q745 rfl rfl rfl false false q750
               have q752 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q532 (Oom.dot (Int.ofNat 1) q538 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (s_eq c))) q751
               have q753 := Oom.fuse_cancel _ _ _ _ _ _ q746 q532 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q754 := Oom.fuse_both _ _ _ _ _ _ q753 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q755 := Oom.fuse_pos _ _ _ _ _ _ q754 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q752)
               have q756 := Oom.fuse_neg _ _ _ _ _ _ q741 rfl rfl rfl false false q755
               have q757 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 360) (Int.ofNat 1)
               have q758 := Oom.fuse_right _ _ _ _ _ _ q757 q69 (Int.negSucc 999999999999999999) (Int.negSucc 359999999999999999999) rfl
               have q759 := Oom.fuse_cancel _ _ _ _ _ _ q758 q14 (Int.negSucc 359) (Int.ofNat 1) rfl
               have q760 := Oom.fuse_both _ _ _ _ _ _ q759 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q761 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 360000000000000000000) (Int.ofNat 1)
               have q762 := Oom.fuse_right _ _ _ _ _ _ q761 q75 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 359999999999999999999999999999999999999999999999999999999999999999999999999) rfl
               have q763 := Oom.fuse_cancel _ _ _ _ _ _ q762 q69 (Int.negSucc 359999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q764 := Oom.fuse_both _ _ _ _ _ _ q763 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q765 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 360000000000000000000000000000000000000000000000000000000000000000000000000)
                 (Int.ofNat 360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
               have q766 := Oom.fuse_cancel _ _ _ _ _ _ q765 q75 (Int.negSucc 359999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q767 := @Eq.refl ℤ (Int.negSucc 360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
               have q768 := Oom.fuse_both _ _ _ _ _ _ q766 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q767
               have q769 := Oom.fuse_pos _ _ _ _ _ _ q768 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q91
               have q770 := Oom.fuse_pos _ _ _ _ _ _ q764 rfl rfl rfl true _ q769 q158
               have q771 := Oom.fuse_pos _ _ _ _ _ _ q760 rfl rfl rfl true _ q770 q174
               have q772 := Oom.fuse_right _ _ _ _ _ _ q13 q14 (Int.ofNat 360) (Int.negSucc 359) rfl
               have q773 := Oom.fuse_cancel _ _ _ _ _ _ q772 q284 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q774 := Oom.fuse_both _ _ _ _ _ _ q773 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
               have q775 := Oom.fuse_neg _ _ _ _ _ _ q774 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q771
               have q776 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q284 (Oom.dot (Int.ofNat 360) q532 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                 (Int.negSucc 0) q284 Oom.dotZ))) _ q736 q756 q775
               have q777 := Oom.fuse_pos _ _ _ _ _ _ q300 rfl rfl rfl true _ q735 (Oom.FM.Forward.toHolds _ _ q776)
               have q778 := Oom.fuse_neg _ _ _ _ _ _ q292 rfl rfl rfl false false q777
               have q779 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990000000000000010000000000000000000356000000000000000000000000000000000000000000000000000000000000000000000000)
                 (Int.ofNat 1000000000000000000999999999999999990000000000000010000000000000000000356000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
               have q780 := Oom.fuse_cancel _ _ _ _ _ _ q779 q75 (Int.negSucc 1000000000000000000999999999999999990000000000000010000000000000000000355999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1)
                 (@Eq.refl ℤ (Int.ofNat 0))
               have q781 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999990000000000000010000000000000000000356000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
               have q782 := Oom.fuse_both _ _ _ _ _ _ q780 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q781
               have q783 := Oom.fuse_pos _ _ _ _ _ _ q782 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q91
               have q784 := Oom.fuse_both _ _ _ _ _ _ q77 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
               have q785 := Oom.fuse_pos _ _ _ _ _ _ q784 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q783 q158
               have q786 := Oom.fuse_both _ _ _ _ _ _ q71 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
               have q787 := Oom.fuse_pos _ _ _ _ _ _ q786 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q785 q174
               have q788 := Oom.fuse_both _ _ _ _ _ _ q65 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
               have q789 := Oom.fuse_pos _ _ _ _ _ _ q788 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q787 q190
               have q790 := Oom.fuse_both _ _ _ _ _ _ q60 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
               have q791 := Oom.fuse_pos _ _ _ _ _ _ q790 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q789 q206
               have q792 := Oom.fuse_both _ _ _ _ _ _ q55 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
               have q793 := Oom.fuse_pos _ _ _ _ _ _ q792 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q791 q222
               have q794 := Oom.fuse_both _ _ _ _ _ _ q240 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
               have q795 := Oom.fuse_pos _ _ _ _ _ _ q794 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q793 q238
               have q796 := Oom.fuse_cancel _ _ _ _ _ _ q23 q283 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q797 := Oom.fuse_both _ _ _ _ _ _ q796 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q798 := Oom.fuse_neg _ _ _ _ _ _ q797 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q795
               have q799 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q288 q778 q798)
               have q800 := Oom.fuse_cancel _ _ _ _ _ _ q33 q283 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q801 := Oom.fuse_both _ _ _ _ _ _ q800 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q802 := Oom.fuse_pos _ _ _ _ _ _ q801 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q799
               have q803 := Oom.fuse_left _ _ _ _ _ _ q23 q283 (Int.ofNat 1) (Int.ofNat 1) rfl
               let q804 := Oom.L q4
               have q805 := Oom.fuse_cancel _ _ _ _ _ _ q803 q804 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q806 := Oom.fuse_both _ _ _ _ _ _ q805 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q807 := Oom.fuse_neg _ _ _ _ _ _ q806 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q802
               have q808 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q804 (Oom.dot (Int.ofNat 1) q283 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q4 _ (@Oom.eq_le q4 _ rfl)) q807
               have q809 := Oom.fuse_cancel _ _ _ _ _ _ q33 q804 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q810 := Oom.fuse_both _ _ _ _ _ _ q809 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q811 := Oom.fuse_pos _ _ _ _ _ _ q810 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q808)
               have q812 := Oom.fuse_left _ _ _ _ _ _ q23 q804 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q813 := Oom.fuse_cancel _ _ _ _ _ _ q812 (Oom.L (Nat.card R)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q814 := Oom.fuse_both _ _ _ _ _ _ q813 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q815 := Oom.fuse_neg _ _ _ _ _ _ q814 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q811
               let q816 := Oom.dot (Int.ofNat 1) q804 Oom.dotZ
               have q817 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card R)) q816))) _ (Oom.Laws.L_leRow _ _ r) q815
               have q818 := Oom.fuse_pos _ _ _ _ _ _ q280 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q817)
               have q819 := Oom.fuse_left _ _ _ _ _ _ q23 (Oom.L (Nat.card R)) (Int.ofNat 1) (Int.ofNat 1) rfl
               let q820 := Oom.L q271
               have q821 := Oom.fuse_cancel _ _ _ _ _ _ q819 q820 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q822 := Oom.fuse_both _ _ _ _ _ _ q821 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
               have q823 := Oom.fuse_neg _ _ _ _ _ _ q822 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q818
               let q824 := Nat.card (Pin (Signed q3) ⊕ G)
               let q825 := Nat.card (Fin c.dH) + q824
               have q826 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q825))
               have q827 := Oom.fuse_right _ _ _ _ _ _ q28 q69 (Int.ofNat 2) (Int.ofNat 2) rfl
               have q828 := Oom.fuse_left _ _ _ _ _ _ q827 q14 (Int.negSucc 355) (Int.negSucc 355) rfl
               have q829 := Oom.fuse_left _ _ _ _ _ _ q828 q16 (Int.negSucc 9999) (Int.negSucc 9999) rfl
               have q830 := Oom.fuse_left _ _ _ _ _ _ q829 q18 (Int.ofNat 10) (Int.ofNat 10) (@Eq.refl ℤ (Int.ofNat 10))
               have q831 := Oom.fuse_left _ _ _ _ _ _ q830 q20 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q832 := Oom.fuse_left _ _ _ _ _ _ q831 q22 (Int.negSucc 0) (Int.negSucc 0) rfl
               let q833 := Oom.L (Nat.card (Fin c.dH))
               have q834 := Oom.fuse_cancel _ _ _ _ _ _ q832 q833 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q835 := Oom.fuse_both _ _ _ _ _ _ q834 Oom.dotU (Int.negSucc 0) (Int.ofNat 4) (Int.ofNat 3) rfl
               have q836 := Oom.fuse_left _ _ _ _ _ _ q28 q69 (Int.ofNat 2) (Int.ofNat 2) rfl
               have q837 := Oom.fuse_left _ _ _ _ _ _ q836 q14 (Int.negSucc 355) (Int.negSucc 355) rfl
               have q838 := Oom.fuse_left _ _ _ _ _ _ q837 q16 (Int.negSucc 9999) (Int.negSucc 9999) rfl
               have q839 := Oom.fuse_left _ _ _ _ _ _ q838 q18 (Int.ofNat 10) (Int.ofNat 10) (@Eq.refl ℤ (Int.ofNat 10))
               have q840 := Oom.fuse_both _ _ _ _ _ _ q839 q20 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000) rfl
               have q841 := Oom.fuse_cancel _ _ _ _ _ _ q840 q22 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q842 := Oom.fuse_both _ _ _ _ _ _ q841 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) rfl
               have q843 := Oom.fuse_left _ _ _ _ _ _ q51 q69 (Int.ofNat 2) (Int.ofNat 2) rfl
               have q844 := Oom.fuse_left _ _ _ _ _ _ q843 q14 (Int.negSucc 355) (Int.negSucc 355) rfl
               have q845 := Oom.fuse_left _ _ _ _ _ _ q844 q16 (Int.negSucc 9999) (Int.negSucc 9999) rfl
               have q846 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999989)
               have q847 := Oom.fuse_both _ _ _ _ _ _ q845 q18 (Int.ofNat 10) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999989) q846
               have q848 := Oom.fuse_cancel _ _ _ _ _ _ q847 q20 (Int.negSucc 1000000000000000000) (Int.ofNat 1) rfl
               have q849 := Oom.fuse_both _ _ _ _ _ _ q848 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) rfl
               have q850 := Oom.fuse_left _ _ _ _ _ _ q57 q69 (Int.ofNat 2) (Int.ofNat 2) rfl
               have q851 := Oom.fuse_left _ _ _ _ _ _ q850 q14 (Int.negSucc 355) (Int.negSucc 355) rfl
               have q852 := Oom.fuse_both _ _ _ _ _ _ q851 q16 (Int.negSucc 9999) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999990000000000000009999) rfl
               have q853 := Oom.fuse_cancel _ _ _ _ _ _ q852 q18 (Int.negSucc 1000000000000000000999999999999999989) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q854 := Oom.fuse_both _ _ _ _ _ _ q853 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) rfl
               have q855 := Oom.fuse_left _ _ _ _ _ _ q62 q69 (Int.ofNat 2) (Int.ofNat 2) rfl
               have q856 := Oom.fuse_both _ _ _ _ _ _ q855 q14 (Int.negSucc 355) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999990000000000000010000000000000000000355) q63
               have q857 := Oom.fuse_cancel _ _ _ _ _ _ q856 q16 (Int.negSucc 1000000000000000000999999999999999990000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q858 := Oom.fuse_both _ _ _ _ _ _ q857 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
               have q859 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990000000000000010000000000000000000355999999999999999998) (Int.ofNat 1)
               have q860 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999990000000000000010000000000000000000355999999999999999997999999999999999999999999999999999999999999999999999999)
               have q861 := Oom.fuse_right _ _ _ _ _ _ q859 q75 (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                 (Int.negSucc 1000000000000000000999999999999999990000000000000010000000000000000000355999999999999999997999999999999999999999999999999999999999999999999999999) q860
               have q862 := Oom.fuse_cancel _ _ _ _ _ _ q861 q69 (Int.negSucc 1000000000000000000999999999999999990000000000000010000000000000000000355999999999999999997) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q863 := Oom.fuse_both _ _ _ _ _ _ q862 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
               have q864 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990000000000000010000000000000000000355999999999999999998000000000000000000000000000000000000000000000000000000)
                 (Int.ofNat 1000000000000000000999999999999999990000000000000010000000000000000000355999999999999999997999999999999999999999999999999999999999999999999999999999999999999999997)
               have q865 := Oom.fuse_cancel _ _ _ _ _ _ q864 q75 (Int.negSucc 1000000000000000000999999999999999990000000000000010000000000000000000355999999999999999997999999999999999999999999999999999999999999999999999999) (Int.ofNat 1)
                 (@Eq.refl ℤ (Int.ofNat 0))
               have q866 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999990000000000000010000000000000000000355999999999999999997999999999999999999999999999999999999999999999999999999999999999999999996)
               have q867 := Oom.fuse_both _ _ _ _ _ _ q865 Oom.dotU (Int.ofNat 3) (Int.negSucc 999999999999999999) (Int.negSucc 0) q866
               have q868 := Oom.fuse_pos _ _ _ _ _ _ q867 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q91
               have q869 := Oom.fuse_pos _ _ _ _ _ _ q863 rfl rfl rfl true _ q868 q158
               have q870 := Oom.fuse_both _ _ _ _ _ _ q67 q69 (Int.ofNat 2) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999990000000000000010000000000000000000355999999999999999997) rfl
               have q871 := Oom.fuse_cancel _ _ _ _ _ _ q870 q14 (Int.negSucc 1000000000000000000999999999999999990000000000000010000000000000000000355) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q872 := Oom.fuse_both _ _ _ _ _ _ q871 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
               have q873 := Oom.fuse_pos _ _ _ _ _ _ q872 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q869 q174
               have q874 := Oom.fuse_pos _ _ _ _ _ _ q858 rfl rfl rfl true _ q873 q190
               have q875 := Oom.fuse_pos _ _ _ _ _ _ q854 rfl rfl rfl true _ q874 q206
               have q876 := Oom.fuse_pos _ _ _ _ _ _ q849 rfl rfl rfl true _ q875 q222
               have q877 := Oom.fuse_pos _ _ _ _ _ _ q842 rfl rfl rfl true _ q876 q238
               have q878 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin c.dH))
               have q879 := Oom.fuse_right _ _ _ _ _ _ q13 q69 (Int.ofNat 2) (Int.negSucc 1) rfl
               have q880 := Oom.fuse_left _ _ _ _ _ _ q879 (Oom.L c.dH) (Int.ofNat 1) (Int.ofNat 1) rfl
               have q881 := Oom.fuse_cancel _ _ _ _ _ _ q880 q833 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q882 := Oom.fuse_both _ _ _ _ _ _ q881 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
               have q883 := And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q666))
               let q884 := Oom.L c.dJ
               have q885 := Oom.fuse_left _ _ _ _ _ _ q879 q884 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q886 := Oom.fuse_left _ _ _ _ _ _ q885 (Oom.L 10) (Int.ofNat 1) (Int.ofNat 1) rfl
               let q887 := Oom.L q666
               have q888 := Oom.fuse_cancel _ _ _ _ _ _ q886 q887 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q889 := Oom.fuse_both _ _ _ _ _ _ q888 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
               have q890 := Oom.fuse_left _ _ _ _ _ _ q28 q69 (Int.negSucc 1) (Int.negSucc 1) rfl
               have q891 := Oom.fuse_left _ _ _ _ _ _ q890 q884 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q892 := Oom.fuse_cancel _ _ _ _ _ _ q891 (Oom.L 10) (Int.ofNat 1) (Int.negSucc 0) rfl
               have q893 := Oom.fuse_both _ _ _ _ _ _ q892 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q894 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.S ^ 2)) _ (@Eq.refl ℕ 2) (@Eq.refl Bool true)
               have q895 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2)
               have q896 := Oom.fuse_right _ _ _ _ _ _ q895 q69 (Int.ofNat 2) (Int.negSucc 0) rfl
               let q897 := Oom.L c.S
               have q898 := Oom.fuse_left _ _ _ _ _ _ q896 q897 (Int.ofNat 2) (Int.ofNat 1) rfl
               let q899 := Oom.L (c.S ^ 2)
               have q900 := Oom.fuse_cancel _ _ _ _ _ _ q898 q899 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q901 := Oom.fuse_both _ _ _ _ _ _ q900 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q902 := Oom.fuse_right _ _ _ _ _ _ q13 q69 (Int.ofNat 1) (Int.negSucc 0) rfl
               let q903 := Oom.L (2 ^ c.dS)
               have q904 := Oom.fuse_left _ _ _ _ _ _ q902 q903 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q905 := Oom.fuse_cancel _ _ _ _ _ _ q904 q897 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q906 := Oom.fuse_both _ _ _ _ _ _ q905 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q907 := Oom.fuse_cancel _ _ _ _ _ _ q28 q69 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q908 := Oom.fuse_cancel _ _ _ _ _ _ q907 q903 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q909 := Oom.fuse_both _ _ _ _ _ _ q908 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q910 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q903 (Oom.dot (Int.ofNat 1) q69 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dS)))
               have q911 := Oom.fuse_pos _ _ _ _ _ _ q909 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q910
               have q912 := Oom.fuse_neg _ _ _ _ _ _ q906 rfl rfl rfl false false q911
               have q913 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q897 (Oom.dot (Int.ofNat 1) q903 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (S_eq c))) q912
               have q914 := Oom.fuse_cancel _ _ _ _ _ _ q907 q897 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q915 := Oom.fuse_both _ _ _ _ _ _ q914 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q916 := Oom.fuse_pos _ _ _ _ _ _ q915 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q913)
               have q917 := Oom.fuse_neg _ _ _ _ _ _ q901 rfl rfl rfl false false q916
               have q918 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 1)
               have q919 := Oom.fuse_right _ _ _ _ _ _ q918 q75 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 1999999999999999999999999999999999999999999999999999999) rfl
               have q920 := Oom.fuse_cancel _ _ _ _ _ _ q919 q69 (Int.negSucc 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q921 := Oom.fuse_both _ _ _ _ _ _ q920 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q922 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2000000000000000000000000000000000000000000000000000000) (Int.ofNat 2000000000000000000000000000000000000000000000000000000000000000000000001)
               have q923 := Oom.fuse_cancel _ _ _ _ _ _ q922 q75 (Int.negSucc 1999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q924 := @Eq.refl ℤ (Int.negSucc 2000000000000000000000000000000000000000000000000000000000000000000000000)
               have q925 := Oom.fuse_both _ _ _ _ _ _ q923 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q924
               have q926 := Oom.fuse_pos _ _ _ _ _ _ q925 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q91
               have q927 := Oom.fuse_pos _ _ _ _ _ _ q921 rfl rfl rfl true _ q926 q158
               have q928 := Oom.fuse_cancel _ _ _ _ _ _ q879 q899 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q929 := Oom.fuse_both _ _ _ _ _ _ q928 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
               have q930 := Oom.fuse_neg _ _ _ _ _ _ q929 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q927
               have q931 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q899 (Oom.dot (Int.ofNat 2) q897 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                 (Int.negSucc 0) q899 Oom.dotZ))) _ q894 q917 q930
               have q932 := Oom.fuse_cancel _ _ _ _ _ _ q28 q69 (Int.negSucc 1) (Int.ofNat 2) rfl
               have q933 := Oom.fuse_cancel _ _ _ _ _ _ q932 q899 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q934 := Oom.fuse_both _ _ _ _ _ _ q933 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q935 := Oom.fuse_pos _ _ _ _ _ _ q934 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q931)
               have q936 := Oom.fuse_left _ _ _ _ _ _ q879 q899 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q937 := Oom.fuse_cancel _ _ _ _ _ _ q936 q884 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q938 := Oom.fuse_both _ _ _ _ _ _ q937 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q939 := Oom.fuse_neg _ _ _ _ _ _ q938 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q935
               have q940 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q884 (Oom.dot (Int.ofNat 1) q899 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (dJ_eq c))) q939
               have q941 := Oom.fuse_cancel _ _ _ _ _ _ q932 q884 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q942 := Oom.fuse_both _ _ _ _ _ _ q941 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q943 := Oom.fuse_pos _ _ _ _ _ _ q942 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q940)
               have q944 := Oom.fuse_pos _ _ _ _ _ _ q893 rfl rfl rfl true _ q943 (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 10 (@Eq.refl ℕ 10) 4 (@Eq.refl Bool true)))
               have q945 := Oom.fuse_neg _ _ _ _ _ _ q889 rfl rfl rfl false false q944
               have q946 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 5)
               have q947 := Oom.fuse_right _ _ _ _ _ _ q946 q75 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 399999999999999999999999999999999999999999999999999999) rfl
               have q948 := Oom.fuse_cancel _ _ _ _ _ _ q947 q69 (Int.negSucc 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q949 := Oom.fuse_both _ _ _ _ _ _ q948 Oom.dotU (Int.negSucc 4) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 4))
               have q950 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 400000000000000000000000000000000000000000000000000000) (Int.ofNat 400000000000000000000000000000000000000000000000000000000000000000000001)
               have q951 := Oom.fuse_cancel _ _ _ _ _ _ q950 q75 (Int.negSucc 399999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q952 := @Eq.refl ℤ (Int.negSucc 400000000000000000000000000000000000000000000000000000000000000000000000)
               have q953 := Oom.fuse_both _ _ _ _ _ _ q951 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q952
               have q954 := Oom.fuse_pos _ _ _ _ _ _ q953 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q91
               have q955 := Oom.fuse_pos _ _ _ _ _ _ q949 rfl rfl rfl true _ q954 q158
               have q956 := Oom.fuse_cancel _ _ _ _ _ _ q879 q887 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q957 := Oom.fuse_both _ _ _ _ _ _ q956 Oom.dotU (Int.negSucc 0) (Int.ofNat 4) (Int.negSucc 4) rfl
               have q958 := Oom.fuse_neg _ _ _ _ _ _ q957 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q955
               have q959 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q887 (Oom.dot (Int.ofNat 1) (Oom.L 10) (Oom.dot (Int.ofNat 1) q884 Oom.dotZ))))) (Oom.Miss false (Oom.dot
                 (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q887 Oom.dotZ))) _ q883 q945 q958
               have q960 := Oom.fuse_cancel _ _ _ _ _ _ q932 q887 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q961 := Oom.fuse_both _ _ _ _ _ _ q960 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
               have q962 := Oom.fuse_pos _ _ _ _ _ _ q961 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q959)
               have q963 := Oom.fuse_left _ _ _ _ _ _ q879 q887 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q964 := Oom.fuse_cancel _ _ _ _ _ _ q963 (Oom.L c.dH) (Int.negSucc 0) (Int.negSucc 0) rfl
               have q965 := Oom.fuse_both _ _ _ _ _ _ q964 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
               have q966 := Oom.fuse_neg _ _ _ _ _ _ q965 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q962
               have q967 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.dH) (Oom.dot (Int.ofNat 1) q887 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (dH_eq c))) q966
               have q968 := Oom.fuse_cancel _ _ _ _ _ _ q932 (Oom.L c.dH) (Int.ofNat 1) (Int.negSucc 0) rfl
               have q969 := Oom.fuse_both _ _ _ _ _ _ q968 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
               have q970 := Oom.fuse_pos _ _ _ _ _ _ q969 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q967)
               have q971 := Oom.fuse_neg _ _ _ _ _ _ q882 rfl rfl rfl false false q970
               have q972 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q833 (Oom.dot (Int.ofNat 1) (Oom.L c.dH) Oom.dotZ)))) _ q878 q971
               have q973 := Oom.fuse_pos _ _ _ _ _ _ q835 rfl rfl rfl true _ q877 (Oom.FM.Forward.toHolds _ _ q972)
               have q974 := Oom.fuse_left _ _ _ _ _ _ q23 q833 (Int.ofNat 1) (Int.ofNat 1) rfl
               let q975 := Oom.L q825
               have q976 := Oom.fuse_cancel _ _ _ _ _ _ q974 q975 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q977 := Oom.fuse_both _ _ _ _ _ _ q976 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q978 := Oom.fuse_neg _ _ _ _ _ _ q977 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q973
               let q979 := Nat.card (Pin (Signed q3)) + Nat.card G
               have q980 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q979))
               have q981 := Oom.fuse_cancel _ _ _ _ _ _ q44 q16 (Int.negSucc 9999) (Int.ofNat 10000) rfl
               have q982 := Oom.fuse_left _ _ _ _ _ _ q981 q18 (Int.ofNat 10) (Int.ofNat 10) rfl
               have q983 := Oom.fuse_left _ _ _ _ _ _ q982 q20 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q984 := Oom.fuse_left _ _ _ _ _ _ q983 q22 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               let q985 := Oom.L (Nat.card (Pin (Signed q3)))
               have q986 := Oom.fuse_cancel _ _ _ _ _ _ q984 q985 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q987 := Oom.fuse_both _ _ _ _ _ _ q986 Oom.dotU (Int.ofNat 0) (Int.ofNat 5) (Int.ofNat 5) rfl
               have q988 := Oom.fuse_left _ _ _ _ _ _ q44 q18 (Int.ofNat 10) (Int.ofNat 10) rfl
               have q989 := Oom.fuse_both _ _ _ _ _ _ q988 q20 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000) rfl
               have q990 := Oom.fuse_cancel _ _ _ _ _ _ q989 q22 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q991 := Oom.fuse_both _ _ _ _ _ _ q990 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
               have q992 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990000000000000000000) (Int.ofNat 1)
               have q993 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999990000000000000000000000000000000000355)
               have q994 := Oom.fuse_both _ _ _ _ _ _ q992 q14 (Int.negSucc 355) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999990000000000000000000000000000000000355) q993
               have q995 := Oom.fuse_cancel _ _ _ _ _ _ q994 q16 (Int.negSucc 1000000000000000000999999999999999989999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q996 := Oom.fuse_both _ _ _ _ _ _ q995 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
               have q997 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990000000000000000000000000000000000356) (Int.ofNat 5)
               have q998 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999990000000000000000000000000000000000355999999999999999999)
               have q999 := Oom.fuse_right _ _ _ _ _ _ q997 q69 (Int.negSucc 999999999999999999) (Int.negSucc 200000000000000000199999999999999998000000000000000000000000000000000071199999999999999999) q998
               have q1000 := Oom.fuse_cancel _ _ _ _ _ _ q999 q14 (Int.negSucc 1000000000000000000999999999999999990000000000000000000000000000000000355) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q1001 := Oom.fuse_both _ _ _ _ _ _ q1000 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 5))
               have q1002 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 200000000000000000199999999999999998000000000000000000000000000000000071200000000000000000) (Int.ofNat 1)
               have q1003 := @Eq.refl ℤ (Int.negSucc 200000000000000000199999999999999998000000000000000000000000000000000071199999999999999999999999999999999999999999999999999999999999999999999999)
               have q1004 := Oom.fuse_right _ _ _ _ _ _ q1002 q75 (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                 (Int.negSucc 200000000000000000199999999999999998000000000000000000000000000000000071199999999999999999999999999999999999999999999999999999999999999999999999) q1003
               have q1005 := Oom.fuse_cancel _ _ _ _ _ _ q1004 q69 (Int.negSucc 200000000000000000199999999999999998000000000000000000000000000000000071199999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q1006 := Oom.fuse_both _ _ _ _ _ _ q1005 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
               have q1007 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 200000000000000000199999999999999998000000000000000000000000000000000071200000000000000000000000000000000000000000000000000000000000000000000000)
                 (Int.ofNat 200000000000000000199999999999999998000000000000000000000000000000000071199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
               have q1008 := Oom.fuse_cancel _ _ _ _ _ _ q1007 q75 (Int.negSucc 200000000000000000199999999999999998000000000000000000000000000000000071199999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1)
                 (@Eq.refl ℤ (Int.ofNat 0))
               have q1009 := @Eq.refl ℤ (Int.negSucc 200000000000000000199999999999999998000000000000000000000000000000000071199999999999999999999999999999999999999999999999999999999999999999999999999999999999999998)
               have q1010 := Oom.fuse_both _ _ _ _ _ _ q1008 Oom.dotU (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1009
               have q1011 := Oom.fuse_pos _ _ _ _ _ _ q1010 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q91
               have q1012 := Oom.fuse_pos _ _ _ _ _ _ q1006 rfl rfl rfl true _ q1011 q158
               have q1013 := Oom.fuse_pos _ _ _ _ _ _ q1001 rfl rfl rfl true _ q1012 q174
               have q1014 := Oom.fuse_pos _ _ _ _ _ _ q996 rfl rfl rfl true _ q1013 q190
               have q1015 := Oom.fuse_right _ _ _ _ _ _ q58 q16 (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999989999999999999999999) rfl
               have q1016 := Oom.fuse_cancel _ _ _ _ _ _ q1015 q18 (Int.negSucc 1000000000000000000999999999999999989) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q1017 := Oom.fuse_both _ _ _ _ _ _ q1016 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
               have q1018 := Oom.fuse_pos _ _ _ _ _ _ q1017 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1014 q206
               have q1019 := Oom.fuse_both _ _ _ _ _ _ q52 q18 (Int.ofNat 10) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999989) rfl
               have q1020 := Oom.fuse_cancel _ _ _ _ _ _ q1019 q20 (Int.negSucc 1000000000000000000) (Int.ofNat 1) rfl
               have q1021 := Oom.fuse_both _ _ _ _ _ _ q1020 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
               have q1022 := Oom.fuse_pos _ _ _ _ _ _ q1021 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1018 q222
               have q1023 := Oom.fuse_pos _ _ _ _ _ _ q991 rfl rfl rfl true _ q1022 q238
               have q1024 := Oom.eq_le _ _ (@card_pin (Signed q3) Signed.instBus)
               let q1025 := 2 * q3
               let q1026 := max (Nat.clog 2 q1025) (Nat.clog 2 1)
               let q1027 := q1026 + 1
               have q1028 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q1027))
               let q1029 := Nat.clog 2 q3
               let q1030 := Nat.clog 2 2 + q1029
               have q1031 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q1030))
               have q1032 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                 (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003)
               have q1033 := Oom.fuse_cancel _ _ _ _ _ _ q1032 q75 (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q1034 := @Eq.refl ℤ (Int.negSucc 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002)
               have q1035 := Oom.fuse_both _ _ _ _ _ _ q1033 Oom.dotU (Int.negSucc 2) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1034
               have q1036 := Oom.fuse_pos _ _ _ _ _ _ q1035 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q91
               have q1037 := Oom.fuse_both _ _ _ _ _ _ q460 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) rfl
               have q1038 := Oom.fuse_pos _ _ _ _ _ _ q1037 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1036 q158
               have q1039 := Oom.fuse_both _ _ _ _ _ _ q456 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) rfl
               have q1040 := Oom.fuse_pos _ _ _ _ _ _ q1039 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1038 q174
               have q1041 := Oom.fuse_both _ _ _ _ _ _ q452 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) rfl
               have q1042 := Oom.fuse_pos _ _ _ _ _ _ q1041 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1040 q190
               have q1043 := Oom.C.num _ _ (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true) (@Eq.refl Bool true)
               have q1044 := Oom.fuse_left _ _ _ _ _ _ q13 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
               have q1045 := Oom.fuse_cancel _ _ _ _ _ _ q1044 (Oom.L (Nat.clog 2 2)) (Int.negSucc 0) (Int.negSucc 0) rfl
               have q1046 := Oom.fuse_both _ _ _ _ _ _ q1045 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q1047 := Oom.fuse_cancel _ _ _ _ _ _ q28 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
               have q1048 := Oom.fuse_both _ _ _ _ _ _ q1047 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q1049 := Oom.fuse_pos _ _ _ _ _ _ q1048 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 1 rfl 0 (@Eq.refl Bool true)))
               have q1050 := Oom.fuse_neg _ _ _ _ _ _ q1046 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1049
               have q1051 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 2)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
                 (Oom.eq_le _ _ q1043)) q1050
               have q1052 := Oom.fuse_cancel _ _ _ _ _ _ q485 (Oom.L (Nat.clog 2 2)) (Int.ofNat 1) (Int.negSucc 0) rfl
               have q1053 := Oom.fuse_both _ _ _ _ _ _ q1052 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) rfl
               have q1054 := Oom.fuse_pos _ _ _ _ _ _ q1053 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1042 (Oom.FM.Forward.toHolds _ _ q1051)
               have q1055 := Oom.fuse_left _ _ _ _ _ _ q410 (Oom.L (Nat.clog 2 2)) (Int.ofNat 1) (Int.ofNat 1) rfl
               let q1056 := Oom.L q1030
               have q1057 := Oom.fuse_cancel _ _ _ _ _ _ q1055 q1056 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q1058 := Oom.fuse_both _ _ _ _ _ _ q1057 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
               have q1059 := Oom.fuse_neg _ _ _ _ _ _ q1058 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1054
               let q1060 := c.s ^ shield 400
               let q1061 := Nat.clog 2 q1060
               let q1062 := Nat.clog 2 c.E + q1061
               have q1063 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q1062))
               have q1064 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (Oom.eq_le _ _ (E_eq c)))
               let q1065 := Nat.clog 2 c.T + Nat.clog 2 c.P
               have q1066 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q1065))
               have q1067 := Oom.fuse_right _ _ _ _ _ _ q28 q69 (Int.ofNat 4) (Int.ofNat 4) rfl
               have q1068 := Oom.fuse_left _ _ _ _ _ _ q1067 q16 (Int.negSucc 9999) (Int.negSucc 9999) rfl
               let q1069 := Oom.L (Nat.clog 2 c.T)
               have q1070 := Oom.fuse_cancel _ _ _ _ _ _ q1068 q1069 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q1071 := Oom.fuse_both _ _ _ _ _ _ q1070 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q1072 := Oom.fuse_left _ _ _ _ _ _ q450 q69 (Int.ofNat 4) (Int.ofNat 4) rfl
               have q1073 := Oom.fuse_right _ _ _ _ _ _ q1072 q14 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999) rfl
               have q1074 := Oom.fuse_cancel _ _ _ _ _ _ q1073 q16 (Int.negSucc 9999) (Int.ofNat 1) rfl
               have q1075 := Oom.fuse_both _ _ _ _ _ _ q1074 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q1076 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9999999999999999999999999999999999999996) (Int.ofNat 1)
               have q1077 := Oom.fuse_right _ _ _ _ _ _ q1076 q75 (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                 (Int.negSucc 9999999999999999999999999999999999999995999999999999999999999999999999999999999999999999999999) rfl
               have q1078 := Oom.fuse_cancel _ _ _ _ _ _ q1077 q69 (Int.negSucc 9999999999999999999999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q1079 := Oom.fuse_both _ _ _ _ _ _ q1078 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q1080 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9999999999999999999999999999999999999996000000000000000000000000000000000000000000000000000000)
                 (Int.ofNat 9999999999999999999999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000001)
               have q1081 := Oom.fuse_cancel _ _ _ _ _ _ q1080 q75 (Int.negSucc 9999999999999999999999999999999999999995999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q1082 := @Eq.refl ℤ (Int.negSucc 9999999999999999999999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000)
               have q1083 := Oom.fuse_both _ _ _ _ _ _ q1081 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1082
               have q1084 := Oom.fuse_pos _ _ _ _ _ _ q1083 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q91
               have q1085 := Oom.fuse_pos _ _ _ _ _ _ q1079 rfl rfl rfl true _ q1084 q158
               have q1086 := Oom.fuse_both _ _ _ _ _ _ q454 q69 (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999999999999999999995) rfl
               have q1087 := Oom.fuse_cancel _ _ _ _ _ _ q1086 q14 (Int.negSucc 9999999999999999999999) (Int.ofNat 1) rfl
               have q1088 := Oom.fuse_both _ _ _ _ _ _ q1087 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q1089 := Oom.fuse_pos _ _ _ _ _ _ q1088 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1085 q174
               have q1090 := Oom.fuse_pos _ _ _ _ _ _ q1075 rfl rfl rfl true _ q1089 q190
               have q1091 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (Oom.eq_le _ _ (T_eq c)))
               have q1092 := Oom.fuse_right _ _ _ _ _ _ q13 q69 (Int.ofNat 4) (Int.negSucc 3) rfl
               let q1093 := Oom.L (Nat.clog 2 q360)
               have q1094 := Oom.fuse_left _ _ _ _ _ _ q1092 q1093 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q1095 := Oom.fuse_cancel _ _ _ _ _ _ q1094 q1069 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1096 := Oom.fuse_both _ _ _ _ _ _ q1095 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1097 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.C.two c.dT))
               have q1098 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.S ^ 4)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
               have q1099 := Oom.fuse_right _ _ _ _ _ _ q530 q69 (Int.ofNat 4) (Int.negSucc 0) rfl
               have q1100 := Oom.fuse_left _ _ _ _ _ _ q1099 q897 (Int.ofNat 4) (Int.ofNat 1) rfl
               let q1101 := Oom.L (c.S ^ 4)
               have q1102 := Oom.fuse_cancel _ _ _ _ _ _ q1100 q1101 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q1103 := Oom.fuse_both _ _ _ _ _ _ q1102 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1104 := Oom.fuse_neg _ _ _ _ _ _ q1103 rfl rfl rfl false false q916
               have q1105 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 1)
               have q1106 := Oom.fuse_right _ _ _ _ _ _ q1105 q75 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 3999999999999999999999999999999999999999999999999999999) rfl
               have q1107 := Oom.fuse_cancel _ _ _ _ _ _ q1106 q69 (Int.negSucc 3) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q1108 := Oom.fuse_both _ _ _ _ _ _ q1107 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q1109 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4000000000000000000000000000000000000000000000000000000) (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000001)
               have q1110 := Oom.fuse_cancel _ _ _ _ _ _ q1109 q75 (Int.negSucc 3999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q1111 := @Eq.refl ℤ (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000000)
               have q1112 := Oom.fuse_both _ _ _ _ _ _ q1110 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1111
               have q1113 := Oom.fuse_pos _ _ _ _ _ _ q1112 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q91
               have q1114 := Oom.fuse_pos _ _ _ _ _ _ q1108 rfl rfl rfl true _ q1113 q158
               have q1115 := Oom.fuse_cancel _ _ _ _ _ _ q1092 q1101 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q1116 := Oom.fuse_both _ _ _ _ _ _ q1115 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
               have q1117 := Oom.fuse_neg _ _ _ _ _ _ q1116 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1114
               have q1118 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1101 (Oom.dot (Int.ofNat 4) q897 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                 (Int.negSucc 0) q1101 Oom.dotZ))) _ q1098 q1104 q1117
               have q1119 := Oom.fuse_cancel _ _ _ _ _ _ q28 q69 (Int.negSucc 3) (Int.ofNat 4) rfl
               have q1120 := Oom.fuse_cancel _ _ _ _ _ _ q1119 q1101 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q1121 := Oom.fuse_both _ _ _ _ _ _ q1120 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q1122 := Oom.fuse_pos _ _ _ _ _ _ q1121 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1118)
               have q1123 := Oom.fuse_left _ _ _ _ _ _ q1092 q1101 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q1124 := Oom.fuse_cancel _ _ _ _ _ _ q1123 (Oom.L c.dT) (Int.negSucc 0) (Int.negSucc 0) rfl
               have q1125 := Oom.fuse_both _ _ _ _ _ _ q1124 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1126 := Oom.fuse_neg _ _ _ _ _ _ q1125 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1122
               have q1127 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.dT) (Oom.dot (Int.ofNat 1) q1101 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (dT_eq c))) q1126
               have q1128 := Oom.fuse_cancel _ _ _ _ _ _ q1119 (Oom.L c.dT) (Int.ofNat 1) (Int.negSucc 0) rfl
               have q1129 := Oom.fuse_both _ _ _ _ _ _ q1128 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q1130 := Oom.fuse_pos _ _ _ _ _ _ q1129 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1127)
               have q1131 := Oom.fuse_left _ _ _ _ _ _ q1092 (Oom.L c.dT) (Int.ofNat 1) (Int.ofNat 1) rfl
               have q1132 := Oom.fuse_cancel _ _ _ _ _ _ q1131 q1093 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q1133 := Oom.fuse_both _ _ _ _ _ _ q1132 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1134 := Oom.fuse_neg _ _ _ _ _ _ q1133 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1130
               have q1135 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1093 (Oom.dot (Int.ofNat 1) (Oom.L c.dT) Oom.dotZ)))) _ q1097 q1134
               have q1136 := Oom.fuse_cancel _ _ _ _ _ _ q1119 q1093 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q1137 := Oom.fuse_both _ _ _ _ _ _ q1136 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1138 := Oom.fuse_pos _ _ _ _ _ _ q1137 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1135)
               have q1139 := Oom.fuse_neg _ _ _ _ _ _ q1096 rfl rfl rfl false false q1138
               have q1140 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1069 (Oom.dot (Int.ofNat 1) q1093 Oom.dotZ)))) _ q1091 q1139
               have q1141 := Oom.fuse_pos _ _ _ _ _ _ q1071 rfl rfl rfl true _ q1090 (Oom.FM.Forward.toHolds _ _ q1140)
               have q1142 := Oom.fuse_left _ _ _ _ _ _ q410 q1069 (Int.ofNat 1) (Int.ofNat 1) rfl
               let q1143 := Oom.L q1065
               have q1144 := Oom.fuse_cancel _ _ _ _ _ _ q1142 q1143 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q1145 := Oom.fuse_both _ _ _ _ _ _ q1144 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q1146 := Oom.fuse_neg _ _ _ _ _ _ q1145 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1141
               have q1147 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (Oom.eq_le _ _ (P_eq c)))
               let q1148 := Nat.clog 2 q376
               let q1149 := q1148 + Nat.clog 2 c.h
               have q1150 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q1149))
               have q1151 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.C.two c.h))
               have q1152 := Oom.fuse_left _ _ _ _ _ _ q410 q404 (Int.ofNat 1) (Int.ofNat 1) rfl
               let q1153 := Oom.L q1148
               have q1154 := Oom.fuse_cancel _ _ _ _ _ _ q1152 q1153 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q1155 := Oom.fuse_both _ _ _ _ _ _ q1154 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1156 := Oom.fuse_cancel _ _ _ _ _ _ q399 q404 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q1157 := Oom.fuse_both _ _ _ _ _ _ q1156 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q1158 := Oom.fuse_pos _ _ _ _ _ _ q1157 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q482)
               have q1159 := Oom.fuse_neg _ _ _ _ _ _ q1155 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1158
               have q1160 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1153 (Oom.dot (Int.ofNat 1) q404 Oom.dotZ)))) _ q1151 q1159
               have q1161 := Oom.fuse_cancel _ _ _ _ _ _ q399 q1153 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q1162 := Oom.fuse_both _ _ _ _ _ _ q1161 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1163 := Oom.fuse_pos _ _ _ _ _ _ q1162 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1160)
               have q1164 := Oom.fuse_left _ _ _ _ _ _ q410 q1153 (Int.ofNat 1) (Int.ofNat 1) rfl
               let q1165 := Oom.L q1149
               have q1166 := Oom.fuse_cancel _ _ _ _ _ _ q1164 q1165 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1167 := Oom.fuse_both _ _ _ _ _ _ q1166 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1168 := Oom.fuse_neg _ _ _ _ _ _ q1167 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1163
               have q1169 := Oom.fuse_right _ _ _ _ _ _ q28 q69 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q1170 := Oom.fuse_left _ _ _ _ _ _ q1169 q16 (Int.negSucc 9999) (Int.negSucc 9999) rfl
               let q1171 := Oom.L c.M
               have q1172 := Oom.fuse_right _ _ _ _ _ _ q1170 q1171 (Int.ofNat 1) (Int.ofNat 1) rfl
               let q1173 := Oom.L (Nat.clog 2 c.h)
               have q1174 := Oom.fuse_cancel _ _ _ _ _ _ q1172 q1173 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1175 := Oom.fuse_both _ _ _ _ _ _ q1174 Oom.dotU (Int.ofNat 0) (Int.ofNat 14) (Int.ofNat 14) rfl
               have q1176 := Oom.fuse_right _ _ _ _ _ _ q28 q75 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q1177 := Oom.fuse_left _ _ _ _ _ _ q1176 q69 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q1178 := Oom.fuse_left _ _ _ _ _ _ q1177 q16 (Int.negSucc 9999) (Int.negSucc 9999) rfl
               have q1179 := Oom.fuse_cancel _ _ _ _ _ _ q1178 q1171 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1180 := Oom.fuse_both _ _ _ _ _ _ q1179 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) rfl
               have q1181 := Oom.fuse_left _ _ _ _ _ _ q450 q75 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q1182 := Oom.fuse_left _ _ _ _ _ _ q1181 q69 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q1183 := Oom.fuse_right _ _ _ _ _ _ q1182 q14 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999) rfl
               have q1184 := Oom.fuse_cancel _ _ _ _ _ _ q1183 q16 (Int.negSucc 9999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q1185 := Oom.fuse_both _ _ _ _ _ _ q1184 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) rfl
               have q1186 := Oom.fuse_left _ _ _ _ _ _ q454 q75 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q1187 := Oom.fuse_both _ _ _ _ _ _ q1186 q69 (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999999999999999999998) rfl
               have q1188 := Oom.fuse_cancel _ _ _ _ _ _ q1187 q14 (Int.negSucc 9999999999999999999999) (Int.ofNat 1) rfl
               have q1189 := Oom.fuse_both _ _ _ _ _ _ q1188 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) (@Eq.refl ℤ (Int.ofNat 14))
               have q1190 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9999999999999999999999999999999999999999) (Int.ofNat 1)
               have q1191 := Oom.fuse_both _ _ _ _ _ _ q1190 q75 (Int.ofNat 1) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                 (Int.negSucc 9999999999999999999999999999999999999998999999999999999999999999999999999999999999999999999998) rfl
               have q1192 := Oom.fuse_cancel _ _ _ _ _ _ q1191 q69 (Int.negSucc 9999999999999999999999999999999999999998) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q1193 := Oom.fuse_both _ _ _ _ _ _ q1192 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) (@Eq.refl ℤ (Int.ofNat 14))
               have q1194 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9999999999999999999999999999999999999998999999999999999999999999999999999999999999999999999999)
                 (Int.ofNat 9999999999999999999999999999999999999998999999999999999999999999999999999999999999999999999998999999999999999986)
               have q1195 := Oom.fuse_cancel _ _ _ _ _ _ q1194 q75 (Int.negSucc 9999999999999999999999999999999999999998999999999999999999999999999999999999999999999999999998) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q1196 := @Eq.refl ℤ (Int.negSucc 9999999999999999999999999999999999999998999999999999999999999999999999999999999999999999999998999999999999999985)
               have q1197 := Oom.fuse_both _ _ _ _ _ _ q1195 Oom.dotU (Int.ofNat 14) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1196
               have q1198 := Oom.fuse_pos _ _ _ _ _ _ q1197 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q91
               have q1199 := Oom.fuse_pos _ _ _ _ _ _ q1193 rfl rfl rfl true _ q1198 q158
               have q1200 := Oom.fuse_pos _ _ _ _ _ _ q1189 rfl rfl rfl true _ q1199 q174
               have q1201 := Oom.fuse_pos _ _ _ _ _ _ q1185 rfl rfl rfl true _ q1200 q190
               have q1202 := Oom.fuse_right _ _ _ _ _ _ q13 q75 (Int.ofNat 1) (Int.negSucc 0) rfl
               let q1203 := Oom.L (2 ^ c.M)
               have q1204 := Oom.fuse_left _ _ _ _ _ _ q1202 q1203 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q1205 := Oom.fuse_cancel _ _ _ _ _ _ q1204 q1171 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q1206 := Oom.fuse_both _ _ _ _ _ _ q1205 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1207 := Oom.fuse_cancel _ _ _ _ _ _ q28 q75 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q1208 := Oom.fuse_cancel _ _ _ _ _ _ q1207 q1203 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q1209 := Oom.fuse_both _ _ _ _ _ _ q1208 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q1210 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1203 (Oom.dot (Int.ofNat 1) q75 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.M)))
               have q1211 := Oom.fuse_pos _ _ _ _ _ _ q1209 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1210
               have q1212 := Oom.fuse_neg _ _ _ _ _ _ q1206 rfl rfl rfl false false q1211
               have q1213 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1171 (Oom.dot (Int.ofNat 1) q1203 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (M_upper c)) q1212
               have q1214 := Oom.fuse_pos _ _ _ _ _ _ q1180 rfl rfl rfl true _ q1201 (Oom.FM.Forward.toHolds _ _ q1213)
               have q1215 := Oom.fuse_right _ _ _ _ _ _ q902 q1171 (Int.ofNat 1) (Int.negSucc 0) rfl
               let q1216 := Oom.L (Nat.clog 2 q425)
               have q1217 := Oom.fuse_left _ _ _ _ _ _ q1215 q1216 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q1218 := Oom.fuse_cancel _ _ _ _ _ _ q1217 q1173 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1219 := Oom.fuse_both _ _ _ _ _ _ q1218 Oom.dotU (Int.ofNat 0) (Int.ofNat 14) (Int.negSucc 13) (@Eq.refl ℤ (Int.negSucc 13))
               let q1221 := Oom.L (Nat.clog 2 c.p * shield 10000)
               let q1222 := Oom.L (Nat.clog 2 c.p)
               have q1225 := fun (q1220 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1221 (Oom.dot (Int.ofNat 1) (Oom.L (shield 10000)) (Oom.dot (Int.ofNat 1) q1222 Oom.dotZ))))) (q1223 : Oom.Miss false
                 (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1221 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1221 _ _ _
                 (@Oom.Order.step _ _ q1222 _ _ _ rfl) rfl) q1220) q1223
               have q1226 := Oom.fuse_left _ _ _ _ _ _ q1215 q1222 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q1227 := Oom.fuse_left _ _ _ _ _ _ q1226 (Oom.L (shield 10000)) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
               have q1228 := Oom.fuse_cancel _ _ _ _ _ _ q1227 q1221 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1229 := Oom.fuse_both _ _ _ _ _ _ q1228 Oom.dotU (Int.ofNat 0) (Int.ofNat 14) (Int.negSucc 13) (@Eq.refl ℤ (Int.negSucc 13))
               have q1230 := Oom.fuse_left _ _ _ _ _ _ q28 q69 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q1231 := Oom.fuse_left _ _ _ _ _ _ q1230 q1171 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q1232 := Oom.fuse_left _ _ _ _ _ _ q1231 q1222 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q1233 := Oom.fuse_cancel _ _ _ _ _ _ q1232 (Oom.L (shield 10000)) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1234 := Oom.fuse_both _ _ _ _ _ _ q1233 Oom.dotU (Int.negSucc 13) (Int.ofNat 14) (Int.ofNat 0) rfl
               have q1235 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (Oom.eq_le _ _ (p_eq c)))
               have q1236 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.C.two c.dp))
               let q1238 := Oom.L (c.M * c.S)
               have q1240 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (c.M * c.S))
               have q1242 := fun (q1237 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1238 (Oom.dot (Int.ofNat 1) q897 (Oom.dot (Int.ofNat 1) q1171 Oom.dotZ))))) (q1239 : Oom.Miss false (Oom.dot
                 (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1238 Oom.dotZ))) => And.left q1240 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1238 _ _ _ (@Oom.Order.step _ _ q1171 q897 _ _ rfl) rfl) q1237) q1239
               have q1243 := Oom.fuse_cancel _ _ _ _ _ _ q902 q1171 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q1244 := Oom.fuse_left _ _ _ _ _ _ q1243 q897 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q1245 := Oom.fuse_cancel _ _ _ _ _ _ q1244 q1238 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1246 := Oom.fuse_both _ _ _ _ _ _ q1245 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1247 := Oom.fuse_neg _ _ _ _ _ _ q1246 rfl rfl rfl false false q916
               have q1248 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 20)
               have q1249 := Oom.fuse_right _ _ _ _ _ _ q1248 q75 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 49999999999999999999999999999999999999999999999999999) rfl
               have q1250 := Oom.fuse_cancel _ _ _ _ _ _ q1249 q69 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q1251 := Oom.fuse_both _ _ _ _ _ _ q1250 Oom.dotU (Int.negSucc 59) (Int.ofNat 0) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 59))
               have q1252 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 50000000000000000000000000000000000000000000000000000) (Int.ofNat 50000000000000000000000000000000000000000000000000000000000000000000003)
               have q1253 := Oom.fuse_cancel _ _ _ _ _ _ q1252 q75 (Int.negSucc 49999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q1254 := @Eq.refl ℤ (Int.negSucc 50000000000000000000000000000000000000000000000000000000000000000000002)
               have q1255 := Oom.fuse_both _ _ _ _ _ _ q1253 Oom.dotU (Int.negSucc 2) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1254
               have q1256 := Oom.fuse_pos _ _ _ _ _ _ q1255 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q91
               have q1257 := Oom.fuse_pos _ _ _ _ _ _ q1251 rfl rfl rfl true _ q1256 q158
               have q1260 := fun (q1258 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1171 (Oom.dot (Int.negSucc 0) (Oom.L (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (M_lower c)
                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q1171 _ _ rfl) q1258)
               have q1261 := Oom.fuse_left _ _ _ _ _ _ q13 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
               have q1262 := Oom.fuse_cancel _ _ _ _ _ _ q1261 q1171 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q1263 := Oom.fuse_both _ _ _ _ _ _ q1262 Oom.dotU (Int.ofNat 0) (Int.negSucc 58) (Int.ofNat 59) (@Eq.refl ℤ (Int.ofNat 59))
               have q1264 := Oom.fuse_cancel _ _ _ _ _ _ q28 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
               have q1265 := Oom.fuse_both _ _ _ _ _ _ q1264 Oom.dotU (Int.ofNat 59) (Int.negSucc 58) (Int.ofNat 0) rfl
               have q1266 := Oom.Laws.L_num_lo _ _ (shield_eq 1000000000000000000) 59 rfl
               have q1267 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 58) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 1000000000000000000)) Oom.dotZ)) q1266
               have q1268 := Oom.fuse_pos _ _ _ _ _ _ q1265 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1267
               have q1269 := Oom.fuse_neg _ _ _ _ _ _ q1263 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1268
               have q1270 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1260 q1269)
               have q1271 := Oom.fuse_cancel _ _ _ _ _ _ q1230 q1171 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q1272 := Oom.fuse_both _ _ _ _ _ _ q1271 Oom.dotU (Int.negSucc 0) (Int.negSucc 58) (Int.negSucc 59) rfl
               have q1273 := Oom.fuse_pos _ _ _ _ _ _ q1272 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1257 q1270
               have q1274 := Oom.fuse_cancel _ _ _ _ _ _ q1215 q1238 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q1275 := Oom.fuse_both _ _ _ _ _ _ q1274 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q1276 := Oom.fuse_neg _ _ _ _ _ _ q1275 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1273
               have q1277 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1242 q1247 q1276)
               have q1278 := Oom.fuse_cancel _ _ _ _ _ _ q907 q1171 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q1279 := Oom.fuse_cancel _ _ _ _ _ _ q1278 q1238 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q1280 := Oom.fuse_both _ _ _ _ _ _ q1279 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1281 := Oom.fuse_pos _ _ _ _ _ _ q1280 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1277
               have q1282 := Oom.fuse_left _ _ _ _ _ _ q1215 q1238 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q1283 := Oom.fuse_cancel _ _ _ _ _ _ q1282 (Oom.L c.dp) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1284 := Oom.fuse_both _ _ _ _ _ _ q1283 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1285 := Oom.fuse_neg _ _ _ _ _ _ q1284 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1281
               have q1286 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.dp) (Oom.dot (Int.ofNat 1) q1238 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (dp_eq c))) q1285
               have q1287 := Oom.fuse_cancel _ _ _ _ _ _ q1278 (Oom.L c.dp) (Int.ofNat 1) (Int.negSucc 0) rfl
               have q1288 := Oom.fuse_both _ _ _ _ _ _ q1287 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1289 := Oom.fuse_pos _ _ _ _ _ _ q1288 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1286)
               have q1290 := Oom.fuse_left _ _ _ _ _ _ q1215 (Oom.L c.dp) (Int.ofNat 1) (Int.ofNat 1) rfl
               let q1291 := Oom.L (Nat.clog 2 (2 ^ c.dp))
               have q1292 := Oom.fuse_cancel _ _ _ _ _ _ q1290 q1291 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1293 := Oom.fuse_both _ _ _ _ _ _ q1292 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1294 := Oom.fuse_neg _ _ _ _ _ _ q1293 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1289
               have q1295 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1291 (Oom.dot (Int.ofNat 1) (Oom.L c.dp) Oom.dotZ)))) _ q1236 q1294
               have q1296 := Oom.fuse_cancel _ _ _ _ _ _ q1278 q1291 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q1297 := Oom.fuse_both _ _ _ _ _ _ q1296 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1298 := Oom.fuse_pos _ _ _ _ _ _ q1297 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1295)
               have q1299 := Oom.fuse_left _ _ _ _ _ _ q1215 q1291 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q1300 := Oom.fuse_cancel _ _ _ _ _ _ q1299 q1222 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1301 := Oom.fuse_both _ _ _ _ _ _ q1300 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1302 := Oom.fuse_neg _ _ _ _ _ _ q1301 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1298
               have q1303 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1222 (Oom.dot (Int.ofNat 1) q1291 Oom.dotZ)))) _ q1235 q1302
               have q1304 := Oom.fuse_cancel _ _ _ _ _ _ q1278 q1222 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q1305 := Oom.fuse_both _ _ _ _ _ _ q1304 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1306 := Oom.fuse_pos _ _ _ _ _ _ q1305 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1303)
               have q1307 := Oom.fuse_pos _ _ _ _ _ _ q1234 rfl rfl rfl true _ q1306 (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 10000 (shield_eq 10000) 14 (@Eq.refl Bool true)))
               have q1308 := Oom.fuse_neg _ _ _ _ _ _ q1229 rfl rfl rfl false false q1307
               have q1309 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 500000000000000000000000000000000000000000000000000000) (Int.ofNat 500000000000000000000000000000000000000000000000000000000000000000000037)
               have q1310 := Oom.fuse_cancel _ _ _ _ _ _ q1309 q75 (Int.negSucc 499999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q1311 := @Eq.refl ℤ (Int.negSucc 500000000000000000000000000000000000000000000000000000000000000000000036)
               have q1312 := Oom.fuse_both _ _ _ _ _ _ q1310 Oom.dotU (Int.negSucc 36) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1311
               have q1313 := Oom.fuse_pos _ _ _ _ _ _ q1312 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q91
               have q1314 := Oom.fuse_right _ _ _ _ _ _ q273 q75 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 499999999999999999999999999999999999999999999999999999) rfl
               have q1315 := Oom.fuse_cancel _ _ _ _ _ _ q1314 q69 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q1316 := Oom.fuse_both _ _ _ _ _ _ q1315 Oom.dotU (Int.negSucc 73) (Int.ofNat 0) (Int.negSucc 36) (@Eq.refl ℤ (Int.negSucc 73))
               have q1317 := Oom.fuse_pos _ _ _ _ _ _ q1316 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1313 q158
               have q1318 := Oom.fuse_both _ _ _ _ _ _ q1271 Oom.dotU (Int.negSucc 14) (Int.negSucc 58) (Int.negSucc 73) rfl
               have q1319 := Oom.fuse_pos _ _ _ _ _ _ q1318 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1317 q1270
               have q1320 := Oom.fuse_cancel _ _ _ _ _ _ q1215 q1221 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q1321 := Oom.fuse_both _ _ _ _ _ _ q1320 Oom.dotU (Int.negSucc 0) (Int.ofNat 14) (Int.negSucc 14) (@Eq.refl ℤ (Int.negSucc 14))
               have q1322 := Oom.fuse_neg _ _ _ _ _ _ q1321 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1319
               have q1323 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1225 q1308 q1322)
               have q1324 := Oom.fuse_cancel _ _ _ _ _ _ q1278 q1221 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q1325 := Oom.fuse_both _ _ _ _ _ _ q1324 Oom.dotU (Int.negSucc 13) (Int.ofNat 14) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1326 := Oom.fuse_pos _ _ _ _ _ _ q1325 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1323
               have q1327 := Oom.fuse_left _ _ _ _ _ _ q1215 q1221 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q1328 := Oom.fuse_cancel _ _ _ _ _ _ q1327 q1216 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1329 := Oom.fuse_both _ _ _ _ _ _ q1328 Oom.dotU (Int.ofNat 0) (Int.ofNat 14) (Int.negSucc 13) (@Eq.refl ℤ (Int.negSucc 13))
               have q1330 := Oom.fuse_neg _ _ _ _ _ _ q1329 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1326
               have q1331 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1216 (Oom.dot (Int.ofNat 1) q1221 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.C.pow _ _)) q1330
               have q1332 := Oom.fuse_cancel _ _ _ _ _ _ q1278 q1216 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q1333 := Oom.fuse_both _ _ _ _ _ _ q1332 Oom.dotU (Int.negSucc 13) (Int.ofNat 14) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1334 := Oom.fuse_pos _ _ _ _ _ _ q1333 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1331)
               have q1335 := Oom.fuse_neg _ _ _ _ _ _ q1219 rfl rfl rfl false false q1334
               have q1336 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1173 (Oom.dot (Int.ofNat 1) q1216 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.Push.cLog _ q425 (Oom.eq_le _ _
                 (h_eq c)))) q1335
               have q1337 := Oom.fuse_pos _ _ _ _ _ _ q1175 rfl rfl rfl true _ q1214 (Oom.FM.Forward.toHolds _ _ q1336)
               have q1338 := Oom.fuse_left _ _ _ _ _ _ q410 q1173 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q1339 := Oom.fuse_cancel _ _ _ _ _ _ q1338 q1165 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q1340 := Oom.fuse_both _ _ _ _ _ _ q1339 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1341 := Oom.fuse_neg _ _ _ _ _ _ q1340 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1337
               have q1342 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1165 (Oom.dot (Int.ofNat 1) q1153 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                 (Int.negSucc 0) q1165 (Oom.dot (Int.ofNat 1) q1173 Oom.dotZ)))) _ q1150 q1168 q1341
               have q1343 := Oom.fuse_cancel _ _ _ _ _ _ q399 q1165 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q1344 := Oom.fuse_both _ _ _ _ _ _ q1343 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
               have q1345 := Oom.fuse_pos _ _ _ _ _ _ q1344 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1342)
               have q1346 := Oom.fuse_left _ _ _ _ _ _ q410 q1165 (Int.ofNat 1) (Int.ofNat 1) rfl
               let q1347 := Oom.L (Nat.clog 2 q377)
               have q1348 := Oom.fuse_cancel _ _ _ _ _ _ q1346 q1347 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q1349 := Oom.fuse_both _ _ _ _ _ _ q1348 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q1350 := Oom.fuse_neg _ _ _ _ _ _ q1349 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1345
               have q1351 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1347 (Oom.dot (Int.ofNat 1) q1165 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.C.mul q376 _)) q1350
               have q1352 := Oom.fuse_cancel _ _ _ _ _ _ q399 q1347 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q1353 := Oom.fuse_both _ _ _ _ _ _ q1352 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
               have q1354 := Oom.fuse_pos _ _ _ _ _ _ q1353 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1351)
               have q1355 := Oom.fuse_left _ _ _ _ _ _ q410 q1347 (Int.ofNat 1) (Int.ofNat 1) rfl
               let q1356 := Oom.L (Nat.clog 2 q378)
               have q1357 := Oom.fuse_cancel _ _ _ _ _ _ q1355 q1356 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q1358 := Oom.fuse_both _ _ _ _ _ _ q1357 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q1359 := Oom.fuse_neg _ _ _ _ _ _ q1358 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1354
               have q1360 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1356 (Oom.dot (Int.ofNat 1) q1347 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.C.div q377 _)) q1359
               have q1361 := Oom.fuse_cancel _ _ _ _ _ _ q399 q1356 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q1362 := Oom.fuse_both _ _ _ _ _ _ q1361 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
               have q1363 := Oom.fuse_pos _ _ _ _ _ _ q1362 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1360)
               have q1364 := Oom.fuse_left _ _ _ _ _ _ q410 q1356 (Int.ofNat 1) (Int.ofNat 1) rfl
               let q1365 := Oom.L (Nat.clog 2 c.P)
               have q1366 := Oom.fuse_cancel _ _ _ _ _ _ q1364 q1365 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q1367 := Oom.fuse_both _ _ _ _ _ _ q1366 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q1368 := Oom.fuse_neg _ _ _ _ _ _ q1367 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1363
               have q1369 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1365 (Oom.dot (Int.ofNat 1) q1356 Oom.dotZ)))) _ q1147 q1368
               have q1370 := Oom.fuse_cancel _ _ _ _ _ _ q399 q1365 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q1371 := Oom.fuse_both _ _ _ _ _ _ q1370 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
               have q1372 := Oom.fuse_pos _ _ _ _ _ _ q1371 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1369)
               have q1373 := Oom.fuse_left _ _ _ _ _ _ q410 q1365 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q1374 := Oom.fuse_cancel _ _ _ _ _ _ q1373 q1143 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q1375 := Oom.fuse_both _ _ _ _ _ _ q1374 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q1376 := Oom.fuse_neg _ _ _ _ _ _ q1375 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1372
               have q1377 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1143 (Oom.dot (Int.ofNat 1) q1069 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                 (Int.negSucc 0) q1143 (Oom.dot (Int.ofNat 1) q1365 Oom.dotZ)))) _ q1066 q1146 q1376
               have q1378 := Oom.fuse_cancel _ _ _ _ _ _ q399 q1143 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q1379 := Oom.fuse_both _ _ _ _ _ _ q1378 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
               have q1380 := Oom.fuse_pos _ _ _ _ _ _ q1379 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1377)
               have q1381 := Oom.fuse_left _ _ _ _ _ _ q410 q1143 (Int.ofNat 1) (Int.ofNat 1) rfl
               let q1382 := Oom.L (Nat.clog 2 (c.T * c.P))
               have q1383 := Oom.fuse_cancel _ _ _ _ _ _ q1381 q1382 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q1384 := Oom.fuse_both _ _ _ _ _ _ q1383 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
               have q1385 := Oom.fuse_neg _ _ _ _ _ _ q1384 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1380
               have q1386 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1382 (Oom.dot (Int.ofNat 1) q1143 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.C.mul _ _)) q1385
               have q1387 := Oom.fuse_cancel _ _ _ _ _ _ q399 q1382 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q1388 := Oom.fuse_both _ _ _ _ _ _ q1387 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1389 := Oom.fuse_pos _ _ _ _ _ _ q1388 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1386)
               have q1390 := Oom.fuse_left _ _ _ _ _ _ q410 q1382 (Int.ofNat 1) (Int.ofNat 1) rfl
               let q1391 := Oom.L (Nat.clog 2 c.E)
               have q1392 := Oom.fuse_cancel _ _ _ _ _ _ q1390 q1391 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1393 := Oom.fuse_both _ _ _ _ _ _ q1392 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
               have q1394 := Oom.fuse_neg _ _ _ _ _ _ q1393 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1389
               have q1395 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1391 (Oom.dot (Int.ofNat 1) q1382 Oom.dotZ)))) _ q1064 q1394
               have q1396 := Oom.fuse_cancel _ _ _ _ _ _ q399 q1391 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q1397 := Oom.fuse_both _ _ _ _ _ _ q1396 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
               have q1398 := Oom.fuse_pos _ _ _ _ _ _ q1397 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1395)
               have q1399 := Oom.fuse_left _ _ _ _ _ _ q410 q1391 (Int.ofNat 1) (Int.ofNat 1) rfl
               let q1400 := Oom.L q1062
               have q1401 := Oom.fuse_cancel _ _ _ _ _ _ q1399 q1400 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q1402 := Oom.fuse_both _ _ _ _ _ _ q1401 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
               have q1403 := Oom.fuse_neg _ _ _ _ _ _ q1402 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1398
               have q1404 := Oom.fuse_left _ _ _ _ _ _ q450 q69 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q1405 := Oom.fuse_right _ _ _ _ _ _ q1404 q14 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999) rfl
               have q1406 := Oom.fuse_cancel _ _ _ _ _ _ q1405 q16 (Int.negSucc 9999) (Int.ofNat 1) rfl
               have q1407 := Oom.fuse_both _ _ _ _ _ _ q1406 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) (@Eq.refl ℤ (Int.ofNat 7))
               have q1408 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9999999999999999999999999999999999999999000000000000000000000000000000000000000000000000000000)
                 (Int.ofNat 9999999999999999999999999999999999999998999999999999999999999999999999999999999999999999999999999999999999999993)
               have q1409 := Oom.fuse_cancel _ _ _ _ _ _ q1408 q75 (Int.negSucc 9999999999999999999999999999999999999998999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q1410 := @Eq.refl ℤ (Int.negSucc 9999999999999999999999999999999999999998999999999999999999999999999999999999999999999999999999999999999999999992)
               have q1411 := Oom.fuse_both _ _ _ _ _ _ q1409 Oom.dotU (Int.ofNat 7) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1410
               have q1412 := Oom.fuse_pos _ _ _ _ _ _ q1411 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q91
               have q1413 := Oom.fuse_right _ _ _ _ _ _ q1190 q75 (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                 (Int.negSucc 9999999999999999999999999999999999999998999999999999999999999999999999999999999999999999999999) rfl
               have q1414 := Oom.fuse_cancel _ _ _ _ _ _ q1413 q69 (Int.negSucc 9999999999999999999999999999999999999998) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q1415 := Oom.fuse_both _ _ _ _ _ _ q1414 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) (@Eq.refl ℤ (Int.ofNat 7))
               have q1416 := Oom.fuse_pos _ _ _ _ _ _ q1415 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1412 q158
               have q1417 := Oom.fuse_both _ _ _ _ _ _ q454 q69 (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999999999999999999998) rfl
               have q1418 := Oom.fuse_cancel _ _ _ _ _ _ q1417 q14 (Int.negSucc 9999999999999999999999) (Int.ofNat 1) rfl
               have q1419 := Oom.fuse_both _ _ _ _ _ _ q1418 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) (@Eq.refl ℤ (Int.ofNat 7))
               have q1420 := Oom.fuse_pos _ _ _ _ _ _ q1419 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1416 q174
               have q1421 := Oom.fuse_pos _ _ _ _ _ _ q1407 rfl rfl rfl true _ q1420 q190
               let q1423 := Oom.L (Nat.clog 2 c.s * shield 400)
               let q1424 := Oom.L (Nat.clog 2 c.s)
               have q1427 := fun (q1422 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1423 (Oom.dot (Int.ofNat 1) (Oom.L (shield 400)) (Oom.dot (Int.ofNat 1) q1424 Oom.dotZ))))) (q1425 : Oom.Miss false (Oom.dot
                 (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1423 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1423 _ _ _
                 (@Oom.Order.step _ _ q1424 _ _ _ rfl) rfl) q1422) q1425
               have q1428 := Oom.fuse_left _ _ _ _ _ _ q902 q1424 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q1429 := Oom.fuse_left _ _ _ _ _ _ q1428 (Oom.L (shield 400)) (Int.ofNat 1) (Int.ofNat 1) rfl
               have q1430 := Oom.fuse_cancel _ _ _ _ _ _ q1429 q1423 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1431 := Oom.fuse_both _ _ _ _ _ _ q1430 Oom.dotU (Int.ofNat 0) (Int.ofNat 9) (Int.negSucc 8) (@Eq.refl ℤ (Int.negSucc 8))
               have q1432 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (Oom.eq_le _ _ (s_eq c)))
               have q1433 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.C.two c.S))
               have q1434 := Oom.fuse_left _ _ _ _ _ _ q902 q897 (Int.ofNat 1) (Int.ofNat 1) rfl
               let q1435 := Oom.L (Nat.clog 2 q537)
               have q1436 := Oom.fuse_cancel _ _ _ _ _ _ q1434 q1435 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q1437 := Oom.fuse_both _ _ _ _ _ _ q1436 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1438 := Oom.fuse_neg _ _ _ _ _ _ q1437 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q916
               have q1439 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1435 (Oom.dot (Int.ofNat 1) q897 Oom.dotZ)))) _ q1433 q1438
               have q1440 := Oom.fuse_cancel _ _ _ _ _ _ q907 q1435 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q1441 := Oom.fuse_both _ _ _ _ _ _ q1440 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1442 := Oom.fuse_pos _ _ _ _ _ _ q1441 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1439)
               have q1443 := Oom.fuse_left _ _ _ _ _ _ q902 q1435 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q1444 := Oom.fuse_cancel _ _ _ _ _ _ q1443 q1424 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1445 := Oom.fuse_both _ _ _ _ _ _ q1444 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1446 := Oom.fuse_neg _ _ _ _ _ _ q1445 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1442
               have q1447 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1424 (Oom.dot (Int.ofNat 1) q1435 Oom.dotZ)))) _ q1432 q1446
               have q1448 := Oom.fuse_cancel _ _ _ _ _ _ q907 q1424 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q1449 := Oom.fuse_both _ _ _ _ _ _ q1448 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q1450 := Oom.fuse_pos _ _ _ _ _ _ q1449 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1447)
               have q1451 := Oom.fuse_left _ _ _ _ _ _ q1230 q1424 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q1452 := Oom.fuse_cancel _ _ _ _ _ _ q1451 (Oom.L (shield 400)) (Int.ofNat 1) (Int.negSucc 0) rfl
               have q1453 := Oom.fuse_both _ _ _ _ _ _ q1452 Oom.dotU (Int.negSucc 8) (Int.ofNat 9) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1454 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (shield 400)) Oom.dotZ)) (Oom.Laws.L_num_up _ _ (shield_eq 400) 9 rfl)
               have q1455 := Oom.fuse_pos _ _ _ _ _ _ q1453 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1450 q1454
               have q1456 := Oom.fuse_neg _ _ _ _ _ _ q1431 rfl rfl rfl false false q1455
               have q1457 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 10)
               have q1458 := Oom.fuse_right _ _ _ _ _ _ q1457 q75 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 99999999999999999999999999999999999999999999999999999) rfl
               have q1459 := Oom.fuse_cancel _ _ _ _ _ _ q1458 q69 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q1460 := Oom.fuse_both _ _ _ _ _ _ q1459 Oom.dotU (Int.negSucc 9) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 9))
               have q1461 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 100000000000000000000000000000000000000000000000000000) (Int.ofNat 100000000000000000000000000000000000000000000000000000000000000000000001)
               have q1462 := Oom.fuse_cancel _ _ _ _ _ _ q1461 q75 (Int.negSucc 99999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q1463 := @Eq.refl ℤ (Int.negSucc 100000000000000000000000000000000000000000000000000000000000000000000000)
               have q1464 := Oom.fuse_both _ _ _ _ _ _ q1462 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1463
               have q1465 := Oom.fuse_pos _ _ _ _ _ _ q1464 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q91
               have q1466 := Oom.fuse_pos _ _ _ _ _ _ q1460 rfl rfl rfl true _ q1465 q158
               have q1467 := Oom.fuse_cancel _ _ _ _ _ _ q902 q1423 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q1468 := Oom.fuse_both _ _ _ _ _ _ q1467 Oom.dotU (Int.negSucc 0) (Int.ofNat 9) (Int.negSucc 9) rfl
               have q1469 := Oom.fuse_neg _ _ _ _ _ _ q1468 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1466
               have q1470 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1427 q1456 q1469)
               have q1471 := Oom.fuse_cancel _ _ _ _ _ _ q907 q1423 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q1472 := Oom.fuse_both _ _ _ _ _ _ q1471 Oom.dotU (Int.negSucc 8) (Int.ofNat 9) (Int.ofNat 0) rfl
               have q1473 := Oom.fuse_pos _ _ _ _ _ _ q1472 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1470
               have q1474 := Oom.fuse_left _ _ _ _ _ _ q902 q1423 (Int.ofNat 1) (Int.ofNat 1) rfl
               let q1475 := Oom.L q1061
               have q1476 := Oom.fuse_cancel _ _ _ _ _ _ q1474 q1475 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q1477 := Oom.fuse_both _ _ _ _ _ _ q1476 Oom.dotU (Int.ofNat 0) (Int.ofNat 9) (Int.negSucc 8) (@Eq.refl ℤ (Int.negSucc 8))
               have q1478 := Oom.fuse_neg _ _ _ _ _ _ q1477 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1473
               have q1479 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1475 (Oom.dot (Int.ofNat 1) q1423 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q1061 _ (@Oom.C.pow _ _)) q1478
               have q1480 := Oom.fuse_cancel _ _ _ _ _ _ q1170 q1475 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q1481 := Oom.fuse_both _ _ _ _ _ _ q1480 Oom.dotU (Int.negSucc 1) (Int.ofNat 9) (Int.ofNat 7) (@Eq.refl ℤ (Int.ofNat 7))
               have q1482 := Oom.fuse_pos _ _ _ _ _ _ q1481 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1421 (Oom.FM.Forward.toHolds _ _ q1479)
               have q1483 := Oom.fuse_left _ _ _ _ _ _ q410 q1475 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q1484 := Oom.fuse_cancel _ _ _ _ _ _ q1483 q1400 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q1485 := Oom.fuse_both _ _ _ _ _ _ q1484 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
               have q1486 := Oom.fuse_neg _ _ _ _ _ _ q1485 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1482
               have q1487 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1400 (Oom.dot (Int.ofNat 1) q1391 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                 (Int.negSucc 0) q1400 (Oom.dot (Int.ofNat 1) q1475 Oom.dotZ)))) _ q1063 q1403 q1486
               have q1488 := Oom.fuse_cancel _ _ _ _ _ _ q399 q1400 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q1489 := Oom.fuse_both _ _ _ _ _ _ q1488 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
               have q1490 := Oom.fuse_pos _ _ _ _ _ _ q1489 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1487)
               have q1491 := Oom.fuse_left _ _ _ _ _ _ q410 q1400 (Int.ofNat 1) (Int.ofNat 1) rfl
               let q1492 := c.E * q1060
               let q1493 := Oom.L (Nat.clog 2 q1492)
               have q1494 := Oom.fuse_cancel _ _ _ _ _ _ q1491 q1493 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q1495 := Oom.fuse_both _ _ _ _ _ _ q1494 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
               have q1496 := Oom.fuse_neg _ _ _ _ _ _ q1495 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1490
               have q1497 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1493 (Oom.dot (Int.ofNat 1) q1400 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.C.mul _ _)) q1496
               have q1498 := Oom.fuse_cancel _ _ _ _ _ _ q399 q1493 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q1499 := Oom.fuse_both _ _ _ _ _ _ q1498 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
               have q1500 := Oom.fuse_pos _ _ _ _ _ _ q1499 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1497)
               have q1501 := Oom.fuse_left _ _ _ _ _ _ q410 q1493 (Int.ofNat 1) (Int.ofNat 1) rfl
               let q1502 := Oom.L q1029
               have q1503 := Oom.fuse_cancel _ _ _ _ _ _ q1501 q1502 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q1504 := Oom.fuse_both _ _ _ _ _ _ q1503 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
               have q1505 := Oom.fuse_neg _ _ _ _ _ _ q1504 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1500
               have q1506 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1502 (Oom.dot (Int.ofNat 1) q1493 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q1029 _ (@Oom.Push.cLog q3 _
                 (@Oom.eq_le q3 _ rfl))) q1505
               have q1507 := Oom.fuse_cancel _ _ _ _ _ _ q399 q1502 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q1508 := Oom.fuse_both _ _ _ _ _ _ q1507 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
               have q1509 := Oom.fuse_pos _ _ _ _ _ _ q1508 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1506)
               have q1510 := Oom.fuse_left _ _ _ _ _ _ q410 q1502 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q1511 := Oom.fuse_cancel _ _ _ _ _ _ q1510 q1056 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q1512 := Oom.fuse_both _ _ _ _ _ _ q1511 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
               have q1513 := Oom.fuse_neg _ _ _ _ _ _ q1512 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1509
               have q1514 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1056 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 2)) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU
                 (Oom.dot (Int.negSucc 0) q1056 (Oom.dot (Int.ofNat 1) q1502 Oom.dotZ)))) _ q1031 q1059 q1513
               have q1515 := Oom.fuse_cancel _ _ _ _ _ _ q399 q1056 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q1516 := Oom.fuse_both _ _ _ _ _ _ q1515 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
               have q1517 := Oom.fuse_pos _ _ _ _ _ _ q1516 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1514)
               have q1518 := Oom.fuse_left _ _ _ _ _ _ q410 q1056 (Int.ofNat 1) (Int.ofNat 1) rfl
               let q1519 := Oom.L (Nat.clog 2 q1025)
               have q1520 := Oom.fuse_cancel _ _ _ _ _ _ q1518 q1519 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q1521 := Oom.fuse_both _ _ _ _ _ _ q1520 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
               have q1522 := Oom.fuse_neg _ _ _ _ _ _ q1521 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1517
               have q1523 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1519 (Oom.dot (Int.ofNat 1) q1056 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.C.mul _ q3)) q1522
               have q1524 := Oom.fuse_cancel _ _ _ _ _ _ q399 q1519 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q1525 := Oom.fuse_both _ _ _ _ _ _ q1524 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
               have q1526 := Oom.fuse_pos _ _ _ _ _ _ q1525 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1523)
               have q1527 := Oom.fuse_left _ _ _ _ _ _ q410 q1519 (Int.ofNat 1) (Int.ofNat 1) rfl
               let q1528 := Oom.L q1026
               have q1529 := Oom.fuse_cancel _ _ _ _ _ _ q1527 q1528 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q1530 := Oom.fuse_both _ _ _ _ _ _ q1529 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
               have q1531 := Oom.fuse_neg _ _ _ _ _ _ q1530 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1526
               have q1532 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 5)
               have q1533 := Oom.fuse_left _ _ _ _ _ _ q1532 q16 (Int.negSucc 9999) (Int.negSucc 1999) rfl
               have q1534 := Oom.fuse_cancel _ _ _ _ _ _ q1533 (Oom.L (Nat.clog 2 1)) (Int.ofNat 1) (Int.negSucc 0) rfl
               have q1535 := Oom.fuse_both _ _ _ _ _ _ q1534 Oom.dotU (Int.negSucc 3) (Int.negSucc 0) (Int.negSucc 0) rfl
               have q1536 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2000) (Int.ofNat 1)
               have q1537 := Oom.fuse_right _ _ _ _ _ _ q1536 q14 (Int.negSucc 999999999999999999) (Int.negSucc 1999999999999999999999) rfl
               have q1538 := Oom.fuse_cancel _ _ _ _ _ _ q1537 q16 (Int.negSucc 1999) (Int.ofNat 1) rfl
               have q1539 := Oom.fuse_both _ _ _ _ _ _ q1538 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q1540 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2000000000000000000000) (Int.ofNat 1)
               have q1541 := Oom.fuse_right _ _ _ _ _ _ q1540 q69 (Int.negSucc 999999999999999999) (Int.negSucc 1999999999999999999999999999999999999999) rfl
               have q1542 := Oom.fuse_cancel _ _ _ _ _ _ q1541 q14 (Int.negSucc 1999999999999999999999) (Int.ofNat 1) rfl
               have q1543 := Oom.fuse_both _ _ _ _ _ _ q1542 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q1544 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2000000000000000000000000000000000000000) (Int.ofNat 1)
               have q1545 := Oom.fuse_right _ _ _ _ _ _ q1544 q75 (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                 (Int.negSucc 1999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
               have q1546 := Oom.fuse_cancel _ _ _ _ _ _ q1545 q69 (Int.negSucc 1999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q1547 := Oom.fuse_both _ _ _ _ _ _ q1546 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q1548 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                 (Int.ofNat 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
               have q1549 := Oom.fuse_cancel _ _ _ _ _ _ q1548 q75 (Int.negSucc 1999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q1550 := @Eq.refl ℤ (Int.negSucc 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
               have q1551 := Oom.fuse_both _ _ _ _ _ _ q1549 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1550
               have q1552 := Oom.fuse_pos _ _ _ _ _ _ q1551 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q91
               have q1553 := Oom.fuse_pos _ _ _ _ _ _ q1547 rfl rfl rfl true _ q1552 q158
               have q1554 := Oom.fuse_pos _ _ _ _ _ _ q1543 rfl rfl rfl true _ q1553 q174
               have q1555 := Oom.fuse_pos _ _ _ _ _ _ q1539 rfl rfl rfl true _ q1554 q190
               have q1556 := Oom.C.num _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true) (@Eq.refl Bool true)
               have q1557 := Oom.fuse_left _ _ _ _ _ _ q13 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
               have q1558 := Oom.fuse_cancel _ _ _ _ _ _ q1557 (Oom.L (Nat.clog 2 1)) (Int.negSucc 0) (Int.negSucc 0) rfl
               have q1559 := Oom.fuse_both _ _ _ _ _ _ q1558 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
               have q1560 := Oom.fuse_cancel _ _ _ _ _ _ q28 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
               have q1561 := Oom.fuse_both _ _ _ _ _ _ q1560 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
               have q1562 := Oom.fuse_pos _ _ _ _ _ _ q1561 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
               have q1563 := Oom.fuse_neg _ _ _ _ _ _ q1559 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1562
               have q1564 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 1)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
                 (Oom.eq_le _ _ q1556)) q1563
               have q1565 := Oom.fuse_pos _ _ _ _ _ _ q1535 rfl rfl rfl true _ q1555 (Oom.FM.Forward.toHolds _ _ q1564)
               have q1566 := Oom.fuse_left _ _ _ _ _ _ q410 (Oom.L (Nat.clog 2 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
               have q1567 := Oom.fuse_cancel _ _ _ _ _ _ q1566 q1528 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q1568 := Oom.fuse_both _ _ _ _ _ _ q1567 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
               have q1569 := Oom.fuse_neg _ _ _ _ _ _ q1568 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1565
               have q1570 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1528 (Oom.dot (Int.ofNat 1) q1519 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                 (Int.negSucc 0) q1528 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) Oom.dotZ)))) _ (@Oom.Laws.L_max_up _ _ q1026 rfl) q1531 q1569
               have q1571 := Oom.fuse_cancel _ _ _ _ _ _ q399 q1528 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q1572 := Oom.fuse_both _ _ _ _ _ _ q1571 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
               have q1573 := Oom.fuse_pos _ _ _ _ _ _ q1572 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1570)
               have q1574 := Oom.fuse_left _ _ _ _ _ _ q410 q1528 (Int.ofNat 1) (Int.ofNat 1) rfl
               let q1575 := Oom.L q1027
               have q1576 := Oom.fuse_cancel _ _ _ _ _ _ q1574 q1575 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q1577 := Oom.fuse_both _ _ _ _ _ _ q1576 Oom.dotU (Int.ofNat 1) (Int.ofNat 5) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
               have q1578 := Oom.fuse_neg _ _ _ _ _ _ q1577 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1573
               have q1579 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 4)
               have q1580 := Oom.fuse_left _ _ _ _ _ _ q1579 q16 (Int.negSucc 9999) (Int.negSucc 2499) rfl
               have q1581 := Oom.fuse_cancel _ _ _ _ _ _ q1580 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
               have q1582 := Oom.fuse_both _ _ _ _ _ _ q1581 Oom.dotU (Int.negSucc 3) (Int.ofNat 0) (Int.negSucc 0) rfl
               have q1583 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2500) (Int.ofNat 1)
               have q1584 := Oom.fuse_right _ _ _ _ _ _ q1583 q14 (Int.negSucc 999999999999999999) (Int.negSucc 2499999999999999999999) rfl
               have q1585 := Oom.fuse_cancel _ _ _ _ _ _ q1584 q16 (Int.negSucc 2499) (Int.ofNat 1) rfl
               have q1586 := Oom.fuse_both _ _ _ _ _ _ q1585 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q1587 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2500000000000000000000) (Int.ofNat 1)
               have q1588 := Oom.fuse_right _ _ _ _ _ _ q1587 q69 (Int.negSucc 999999999999999999) (Int.negSucc 2499999999999999999999999999999999999999) rfl
               have q1589 := Oom.fuse_cancel _ _ _ _ _ _ q1588 q14 (Int.negSucc 2499999999999999999999) (Int.ofNat 1) rfl
               have q1590 := Oom.fuse_both _ _ _ _ _ _ q1589 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q1591 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2500000000000000000000000000000000000000) (Int.ofNat 1)
               have q1592 := Oom.fuse_right _ _ _ _ _ _ q1591 q75 (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                 (Int.negSucc 2499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
               have q1593 := Oom.fuse_cancel _ _ _ _ _ _ q1592 q69 (Int.negSucc 2499999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q1594 := Oom.fuse_both _ _ _ _ _ _ q1593 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q1595 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                 (Int.ofNat 2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
               have q1596 := Oom.fuse_cancel _ _ _ _ _ _ q1595 q75 (Int.negSucc 2499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q1597 := @Eq.refl ℤ (Int.negSucc 2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
               have q1598 := Oom.fuse_both _ _ _ _ _ _ q1596 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1597
               have q1599 := Oom.fuse_pos _ _ _ _ _ _ q1598 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q91
               have q1600 := Oom.fuse_pos _ _ _ _ _ _ q1594 rfl rfl rfl true _ q1599 q158
               have q1601 := Oom.fuse_pos _ _ _ _ _ _ q1590 rfl rfl rfl true _ q1600 q174
               have q1602 := Oom.fuse_pos _ _ _ _ _ _ q1586 rfl rfl rfl true _ q1601 q190
               have q1603 := Oom.fuse_pos _ _ _ _ _ _ q1582 rfl rfl rfl true _ q1602 (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 1 (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true)))
               have q1604 := Oom.fuse_left _ _ _ _ _ _ q410 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
               have q1605 := Oom.fuse_cancel _ _ _ _ _ _ q1604 q1575 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q1606 := Oom.fuse_both _ _ _ _ _ _ q1605 Oom.dotU (Int.ofNat 1) (Int.ofNat 5) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
               have q1607 := Oom.fuse_neg _ _ _ _ _ _ q1606 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1603
               have q1608 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1575 (Oom.dot (Int.ofNat 1) q1528 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                 (Int.negSucc 0) q1575 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ q1028 q1578 q1607
               have q1609 := Oom.fuse_cancel _ _ _ _ _ _ q399 q1575 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q1610 := Oom.fuse_both _ _ _ _ _ _ q1609 Oom.dotU (Int.negSucc 4) (Int.ofNat 5) (Int.ofNat 0) rfl
               have q1611 := Oom.fuse_pos _ _ _ _ _ _ q1610 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1608)
               have q1612 := Oom.fuse_left _ _ _ _ _ _ q410 q1575 (Int.ofNat 1) (Int.ofNat 1) rfl
               let q1613 := Oom.L (Nat.clog 2 (q1025 + 1))
               have q1614 := Oom.fuse_cancel _ _ _ _ _ _ q1612 q1613 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q1615 := Oom.fuse_both _ _ _ _ _ _ q1614 Oom.dotU (Int.ofNat 0) (Int.ofNat 5) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
               have q1616 := Oom.fuse_neg _ _ _ _ _ _ q1615 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1611
               have q1617 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1613 (Oom.dot (Int.ofNat 1) q1575 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.C.add _ _)) q1616
               have q1618 := Oom.fuse_cancel _ _ _ _ _ _ q399 q1613 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q1619 := Oom.fuse_both _ _ _ _ _ _ q1618 Oom.dotU (Int.negSucc 4) (Int.ofNat 5) (Int.ofNat 0) rfl
               have q1620 := Oom.fuse_pos _ _ _ _ _ _ q1619 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1617)
               have q1621 := Oom.fuse_left _ _ _ _ _ _ q410 q1613 (Int.ofNat 1) (Int.ofNat 1) rfl
               let q1622 := Oom.L (width (Signed q3))
               have q1623 := Oom.fuse_cancel _ _ _ _ _ _ q1621 q1622 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q1624 := Oom.fuse_both _ _ _ _ _ _ q1623 Oom.dotU (Int.ofNat 0) (Int.ofNat 5) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
               have q1625 := Oom.fuse_neg _ _ _ _ _ _ q1624 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1620
               have q1626 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1622 (Oom.dot (Int.ofNat 1) q1613 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _
                 (@Signed.width_eq q3))) q1625
               have q1627 := Oom.fuse_cancel _ _ _ _ _ _ q399 q1622 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q1628 := Oom.fuse_both _ _ _ _ _ _ q1627 Oom.dotU (Int.negSucc 4) (Int.ofNat 5) (Int.ofNat 0) rfl
               have q1629 := Oom.fuse_pos _ _ _ _ _ _ q1628 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1626)
               have q1630 := Oom.fuse_left _ _ _ _ _ _ q410 q1622 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q1631 := Oom.fuse_cancel _ _ _ _ _ _ q1630 q985 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q1632 := Oom.fuse_both _ _ _ _ _ _ q1631 Oom.dotU (Int.ofNat 0) (Int.ofNat 5) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
               have q1633 := Oom.fuse_neg _ _ _ _ _ _ q1632 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1629
               have q1634 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q985 (Oom.dot (Int.ofNat 1) q1622 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q1024) q1633
               have q1635 := Oom.fuse_pos _ _ _ _ _ _ q987 rfl rfl rfl true _ q1023 (Oom.FM.Forward.toHolds _ _ q1634)
               have q1636 := Oom.fuse_left _ _ _ _ _ _ q23 q985 (Int.ofNat 1) (Int.ofNat 1) rfl
               let q1637 := Oom.L q979
               have q1638 := Oom.fuse_cancel _ _ _ _ _ _ q1636 q1637 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1639 := Oom.fuse_both _ _ _ _ _ _ q1638 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1640 := Oom.fuse_neg _ _ _ _ _ _ q1639 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1635
               have q1641 := Oom.fuse_cancel _ _ _ _ _ _ q812 (Oom.L (Nat.card G)) (Int.negSucc 0) (Int.negSucc 0) rfl
               have q1642 := Oom.fuse_both _ _ _ _ _ _ q1641 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1643 := Oom.fuse_neg _ _ _ _ _ _ q1642 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q811
               have q1644 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card G)) q816))) _ (Oom.Laws.L_leRow _ _ g) q1643
               have q1645 := Oom.fuse_cancel _ _ _ _ _ _ q33 (Oom.L (Nat.card G)) (Int.ofNat 1) (Int.negSucc 0) rfl
               have q1646 := Oom.fuse_both _ _ _ _ _ _ q1645 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1647 := Oom.fuse_pos _ _ _ _ _ _ q1646 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1644)
               have q1648 := Oom.fuse_left _ _ _ _ _ _ q23 (Oom.L (Nat.card G)) (Int.ofNat 1) (Int.ofNat 1) rfl
               have q1649 := Oom.fuse_cancel _ _ _ _ _ _ q1648 q1637 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1650 := Oom.fuse_both _ _ _ _ _ _ q1649 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1651 := Oom.fuse_neg _ _ _ _ _ _ q1650 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1647
               have q1652 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1637 (Oom.dot (Int.ofNat 1) q985 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                 (Int.negSucc 0) q1637 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card G)) Oom.dotZ)))) _ q980 q1640 q1651
               have q1653 := Oom.fuse_cancel _ _ _ _ _ _ q33 q1637 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q1654 := Oom.fuse_both _ _ _ _ _ _ q1653 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1655 := Oom.fuse_pos _ _ _ _ _ _ q1654 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1652)
               have q1656 := Oom.fuse_left _ _ _ _ _ _ q23 q1637 (Int.ofNat 1) (Int.ofNat 1) rfl
               let q1657 := Oom.L q824
               have q1658 := Oom.fuse_cancel _ _ _ _ _ _ q1656 q1657 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1659 := Oom.fuse_both _ _ _ _ _ _ q1658 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q1660 := Oom.fuse_neg _ _ _ _ _ _ q1659 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1655
               have q1661 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1657 (Oom.dot (Int.ofNat 1) q1637 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q824 _ (@Oom.eq_le q824 _ (@Nat.card_sum _ G
                 (@Signed.instFinitePin q3) (@Finite.of_fintype G qi2)))) q1660
               have q1662 := Oom.fuse_cancel _ _ _ _ _ _ q33 q1657 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q1663 := Oom.fuse_both _ _ _ _ _ _ q1662 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1664 := Oom.fuse_pos _ _ _ _ _ _ q1663 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1661)
               have q1665 := Oom.fuse_left _ _ _ _ _ _ q23 q1657 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q1666 := Oom.fuse_cancel _ _ _ _ _ _ q1665 q975 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1667 := Oom.fuse_both _ _ _ _ _ _ q1666 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q1668 := Oom.fuse_neg _ _ _ _ _ _ q1667 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1664
               have q1669 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q975 (Oom.dot (Int.ofNat 1) q833 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                 (Int.negSucc 0) q975 (Oom.dot (Int.ofNat 1) q1657 Oom.dotZ)))) _ q826 q978 q1668
               have q1670 := Oom.fuse_cancel _ _ _ _ _ _ q33 q975 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q1671 := Oom.fuse_both _ _ _ _ _ _ q1670 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1672 := Oom.fuse_pos _ _ _ _ _ _ q1671 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1669)
               have q1673 := Oom.fuse_left _ _ _ _ _ _ q23 q975 (Int.ofNat 1) (Int.ofNat 1) rfl
               let q1674 := Oom.L q270
               have q1675 := Oom.fuse_cancel _ _ _ _ _ _ q1673 q1674 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1676 := Oom.fuse_both _ _ _ _ _ _ q1675 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
               have q1677 := Oom.fuse_neg _ _ _ _ _ _ q1676 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1672
               have q1678 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1674 (Oom.dot (Int.ofNat 1) q975 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q270 _ (@Oom.eq_le q270 _ (@Nat.card_sum _ _
                 (@Finite.of_fintype (Fin c.dH) (Fin.fintype c.dH)) q37))) q1677
               have q1679 := Oom.fuse_cancel _ _ _ _ _ _ q33 q1674 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q1680 := Oom.fuse_both _ _ _ _ _ _ q1679 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1681 := Oom.fuse_pos _ _ _ _ _ _ q1680 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1678)
               have q1682 := Oom.fuse_left _ _ _ _ _ _ q23 q1674 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q1683 := Oom.fuse_cancel _ _ _ _ _ _ q1682 q820 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1684 := Oom.fuse_both _ _ _ _ _ _ q1683 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
               have q1685 := Oom.fuse_neg _ _ _ _ _ _ q1684 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1681
               have q1686 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q820 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card R)) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU
                 (Oom.dot (Int.negSucc 0) q820 (Oom.dot (Int.ofNat 1) q1674 Oom.dotZ)))) _ q272 q823 q1685
               have q1687 := Oom.fuse_cancel _ _ _ _ _ _ q33 q820 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q1688 := Oom.fuse_both _ _ _ _ _ _ q1687 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1689 := Oom.fuse_pos _ _ _ _ _ _ q1688 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1686)
               have q1690 := Oom.fuse_left _ _ _ _ _ _ q23 q820 (Int.ofNat 1) (Int.ofNat 1) rfl
               let q1691 := Oom.L q266
               have q1692 := Oom.fuse_cancel _ _ _ _ _ _ q1690 q1691 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1693 := Oom.fuse_both _ _ _ _ _ _ q1692 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
               have q1694 := Oom.fuse_neg _ _ _ _ _ _ q1693 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1689
               have q1695 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1691 (Oom.dot (Int.ofNat 1) q820 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q266 _ (@Oom.eq_le q266 _
                 (@Nat.card_sum R _ qi1 q38))) q1694
               have q1696 := Oom.fuse_cancel _ _ _ _ _ _ q33 q1691 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q1697 := Oom.fuse_both _ _ _ _ _ _ q1696 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1698 := Oom.fuse_pos _ _ _ _ _ _ q1697 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1695)
               have q1699 := Oom.fuse_left _ _ _ _ _ _ q23 q1691 (Int.ofNat 1) (Int.ofNat 1) rfl
               let q1700 := Oom.L q268
               have q1701 := Oom.fuse_cancel _ _ _ _ _ _ q1699 q1700 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1702 := Oom.fuse_both _ _ _ _ _ _ q1701 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
               have q1703 := Oom.fuse_neg _ _ _ _ _ _ q1702 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1698
               have q1704 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 3)
               have q1705 := Oom.fuse_cancel _ _ _ _ _ _ q1704 q14 (Int.negSucc 355) (Int.ofNat 356) rfl
               have q1706 := Oom.fuse_cancel _ _ _ _ _ _ q1705 q16 (Int.negSucc 9999) (Int.ofNat 10000) rfl
               have q1707 := Oom.fuse_cancel _ _ _ _ _ _ q1706 q18 (Int.ofNat 10) (Int.negSucc 9) rfl
               have q1708 := Oom.fuse_cancel _ _ _ _ _ _ q1707 q20 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q1709 := Oom.fuse_cancel _ _ _ _ _ _ q1708 q22 (Int.negSucc 0) (Int.ofNat 1) rfl
               let q1710 := Oom.L q267
               have q1711 := Oom.fuse_cancel _ _ _ _ _ _ q1709 q1710 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q1712 := Oom.fuse_both _ _ _ _ _ _ q1711 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 0) rfl
               have q1713 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin q4))
               have q1714 := Oom.fuse_cancel _ _ _ _ _ _ q812 q1710 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q1715 := Oom.fuse_both _ _ _ _ _ _ q1714 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1716 := Oom.fuse_neg _ _ _ _ _ _ q1715 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q811
               have q1717 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1710 q816))) _ q1713 q1716
               have q1718 := Oom.fuse_pos _ _ _ _ _ _ q1712 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q1717)
               have q1719 := Oom.fuse_left _ _ _ _ _ _ q23 q1710 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q1720 := Oom.fuse_cancel _ _ _ _ _ _ q1719 q1700 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1721 := Oom.fuse_both _ _ _ _ _ _ q1720 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
               have q1722 := Oom.fuse_neg _ _ _ _ _ _ q1721 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1718
               have q1723 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1700 (Oom.dot (Int.ofNat 1) q1691 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                 (Int.negSucc 0) q1700 (Oom.dot (Int.ofNat 1) q1710 Oom.dotZ)))) _ q269 q1703 q1722
               have q1724 := Oom.fuse_cancel _ _ _ _ _ _ q33 q1700 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q1725 := Oom.fuse_both _ _ _ _ _ _ q1724 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1726 := Oom.fuse_pos _ _ _ _ _ _ q1725 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1723)
               have q1727 := Oom.fuse_left _ _ _ _ _ _ q23 q1700 (Int.ofNat 1) (Int.ofNat 1) rfl
               let q1728 := Oom.L q41
               have q1729 := Oom.fuse_cancel _ _ _ _ _ _ q1727 q1728 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1730 := Oom.fuse_both _ _ _ _ _ _ q1729 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
               have q1731 := Oom.fuse_neg _ _ _ _ _ _ q1730 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1726
               have q1732 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1728 (Oom.dot (Int.ofNat 1) q1700 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q41 _ (@Oom.eq_le q41 _ (@Nat.card_sum _ _
                 (@Finite.instSum _ _ qi1 q38) (@Finite.of_fintype (Fin q4) (Fin.fintype q4))))) q1731
               have q1733 := Oom.fuse_cancel _ _ _ _ _ _ q33 q1728 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q1734 := Oom.fuse_both _ _ _ _ _ _ q1733 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1735 := Oom.fuse_pos _ _ _ _ _ _ q1734 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1732)
               have q1736 := Oom.fuse_left _ _ _ _ _ _ q23 q1728 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q1737 := Oom.fuse_cancel _ _ _ _ _ _ q1736 q262 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1738 := Oom.fuse_both _ _ _ _ _ _ q1737 Oom.dotU (Int.ofNat 1) (Int.ofNat 5) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
               have q1739 := Oom.fuse_neg _ _ _ _ _ _ q1738 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1735
               have q1740 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q262 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card (Pin SignType))) Oom.dotZ)))) (Oom.Miss false (Oom.dot
                 (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q262 (Oom.dot (Int.ofNat 1) q1728 Oom.dotZ)))) _ q43 q265 q1739
               have q1741 := Oom.fuse_cancel _ _ _ _ _ _ q33 q262 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q1742 := Oom.fuse_both _ _ _ _ _ _ q1741 Oom.dotU (Int.negSucc 4) (Int.ofNat 5) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1743 := Oom.fuse_pos _ _ _ _ _ _ q1742 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1740)
               have q1744 := Oom.fuse_left _ _ _ _ _ _ q23 q262 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q1745 := Oom.fuse_cancel _ _ _ _ _ _ q1744 q9 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1746 := Oom.fuse_both _ _ _ _ _ _ q1745 Oom.dotU (Int.ofNat 0) (Int.ofNat 5) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
               have q1747 := Oom.fuse_neg _ _ _ _ _ _ q1746 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1743
               have q1748 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q9 (Oom.dot (Int.ofNat 1) q262 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q40) q1747
               have q1749 := Oom.fuse_pos _ _ _ _ _ _ q36 rfl rfl rfl true _ (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q28 _ _ _ rfl) _ _ _ _ rfl) rfl rfl rfl _ _ Oom.miss_zero
                 (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 3 rfl 2 rfl))) (Oom.FM.Forward.toHolds _ _ q1748)
               have q1750 := Oom.fuse_neg _ _ _ _ _ _ q27 rfl rfl rfl false false q1749
               have q1751 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001) (Int.ofNat 2)
               have q1752 := Oom.fuse_left _ _ _ _ _ _ q1751 q14 (Int.negSucc 355) (Int.negSucc 177) rfl
               have q1753 := Oom.fuse_left _ _ _ _ _ _ q1752 q16 (Int.negSucc 9999) (Int.negSucc 4999) rfl
               have q1754 := Oom.fuse_both _ _ _ _ _ _ q1753 q18 (Int.ofNat 10) (Int.negSucc 999999999999999999) (Int.negSucc 500000000000000000499999999999999994) rfl
               have q1755 := Oom.fuse_cancel _ _ _ _ _ _ q1754 q20 (Int.negSucc 1000000000000000000) (Int.ofNat 1) rfl
               have q1756 := Oom.fuse_both _ _ _ _ _ _ q1755 Oom.dotU (Int.negSucc 7) (Int.ofNat 0) (Int.negSucc 3) rfl
               have q1757 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 500000000000000000499999999999999995) (Int.ofNat 2)
               have q1758 := Oom.fuse_left _ _ _ _ _ _ q1757 q14 (Int.negSucc 177) (Int.negSucc 88) rfl
               have q1759 := Oom.fuse_both _ _ _ _ _ _ q1758 q16 (Int.negSucc 4999) (Int.negSucc 999999999999999999) (Int.negSucc 250000000000000000249999999999999997500000000000002499) rfl
               have q1760 := Oom.fuse_cancel _ _ _ _ _ _ q1759 q18 (Int.negSucc 500000000000000000499999999999999994) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q1761 := Oom.fuse_both _ _ _ _ _ _ q1760 Oom.dotU (Int.negSucc 3) (Int.ofNat 0) (Int.negSucc 1) rfl
               have q1762 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 250000000000000000249999999999999997500000000000002500) (Int.ofNat 1)
               have q1763 := @Eq.refl ℤ (Int.negSucc 250000000000000000249999999999999997500000000000002500000000000000000088)
               have q1764 := Oom.fuse_both _ _ _ _ _ _ q1762 q14 (Int.negSucc 88) (Int.negSucc 999999999999999999) (Int.negSucc 250000000000000000249999999999999997500000000000002500000000000000000088) q1763
               have q1765 := Oom.fuse_cancel _ _ _ _ _ _ q1764 q16 (Int.negSucc 250000000000000000249999999999999997500000000000002499) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q1766 := Oom.fuse_both _ _ _ _ _ _ q1765 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
               have q1767 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 250000000000000000249999999999999997500000000000002500000000000000000089) (Int.ofNat 2)
               have q1768 := @Eq.refl ℤ (Int.negSucc 250000000000000000249999999999999997500000000000002500000000000000000088999999999999999999)
               have q1769 := Oom.fuse_right _ _ _ _ _ _ q1767 q69 (Int.negSucc 999999999999999999) (Int.negSucc 125000000000000000124999999999999998750000000000001250000000000000000044499999999999999999) q1768
               have q1770 := Oom.fuse_cancel _ _ _ _ _ _ q1769 q14 (Int.negSucc 250000000000000000249999999999999997500000000000002500000000000000000088) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q1771 := Oom.fuse_both _ _ _ _ _ _ q1770 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 1))
               have q1772 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 125000000000000000124999999999999998750000000000001250000000000000000044500000000000000000) (Int.ofNat 1)
               have q1773 := @Eq.refl ℤ (Int.negSucc 125000000000000000124999999999999998750000000000001250000000000000000044499999999999999999999999999999999999999999999999999999999999999999999999)
               have q1774 := Oom.fuse_right _ _ _ _ _ _ q1772 q75 (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                 (Int.negSucc 125000000000000000124999999999999998750000000000001250000000000000000044499999999999999999999999999999999999999999999999999999999999999999999999) q1773
               have q1775 := Oom.fuse_cancel _ _ _ _ _ _ q1774 q69 (Int.negSucc 125000000000000000124999999999999998750000000000001250000000000000000044499999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q1776 := Oom.fuse_both _ _ _ _ _ _ q1775 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q1777 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 125000000000000000124999999999999998750000000000001250000000000000000044500000000000000000000000000000000000000000000000000000000000000000000000)
                 (Int.ofNat 125000000000000000124999999999999998750000000000001250000000000000000044500000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
               have q1778 := Oom.fuse_cancel _ _ _ _ _ _ q1777 q75 (Int.negSucc 125000000000000000124999999999999998750000000000001250000000000000000044499999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1)
                 (@Eq.refl ℤ (Int.ofNat 0))
               have q1779 := @Eq.refl ℤ (Int.negSucc 125000000000000000124999999999999998750000000000001250000000000000000044500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
               have q1780 := Oom.fuse_both _ _ _ _ _ _ q1778 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1779
               have q1781 := Oom.fuse_pos _ _ _ _ _ _ q1780 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q91
               have q1782 := Oom.fuse_pos _ _ _ _ _ _ q1776 rfl rfl rfl true _ q1781 q158
               have q1783 := Oom.fuse_pos _ _ _ _ _ _ q1771 rfl rfl rfl true _ q1782 q174
               have q1784 := Oom.fuse_pos _ _ _ _ _ _ q1766 rfl rfl rfl true _ q1783 q190
               have q1785 := Oom.fuse_pos _ _ _ _ _ _ q1761 rfl rfl rfl true _ q1784 q206
               have q1786 := Oom.fuse_pos _ _ _ _ _ _ q1756 rfl rfl rfl true _ q1785 q222
               have q1787 := Oom.fuse_both _ _ _ _ _ _ q240 Oom.dotU (Int.negSucc 7) (Int.ofNat 0) (Int.negSucc 7) rfl
               have q1788 := Oom.fuse_pos _ _ _ _ _ _ q1787 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1786 q238
               have q1789 := Oom.fuse_cancel _ _ _ _ _ _ q23 q8 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q1790 := Oom.fuse_both _ _ _ _ _ _ q1789 Oom.dotU (Int.negSucc 0) (Int.ofNat 7) (Int.negSucc 7) (@Eq.refl ℤ (Int.negSucc 7))
               have q1791 := Oom.fuse_neg _ _ _ _ _ _ q1790 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1788
               have q1792 := Oom.fuse_both _ _ _ _ _ _ q28 q14 (Int.ofNat 356) (Int.negSucc 395) (Int.negSucc 39) rfl
               have q1793 := Oom.fuse_cancel _ _ _ _ _ _ q1792 q16 (Int.ofNat 10000) (Int.negSucc 9999) rfl
               have q1794 := Oom.fuse_cancel _ _ _ _ _ _ q1793 q18 (Int.negSucc 9) (Int.ofNat 10) rfl
               have q1795 := Oom.fuse_cancel _ _ _ _ _ _ q1794 q20 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1796 := Oom.fuse_cancel _ _ _ _ _ _ q1795 q22 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q1797 := Oom.fuse_cancel _ _ _ _ _ _ q1796 q8 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q1798 := Oom.fuse_both _ _ _ _ _ _ q1797 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) rfl
               have q1799 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 40) (Int.ofNat 1)
               have q1800 := Oom.fuse_right _ _ _ _ _ _ q1799 q69 (Int.negSucc 999999999999999999) (Int.negSucc 39999999999999999999) rfl
               have q1801 := Oom.fuse_cancel _ _ _ _ _ _ q1800 q14 (Int.negSucc 39) (Int.ofNat 1) rfl
               have q1802 := Oom.fuse_both _ _ _ _ _ _ q1801 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) (@Eq.refl ℤ (Int.ofNat 7))
               have q1803 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 40000000000000000000) (Int.ofNat 1)
               have q1804 := Oom.fuse_right _ _ _ _ _ _ q1803 q75 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 39999999999999999999999999999999999999999999999999999999999999999999999999) rfl
               have q1805 := Oom.fuse_cancel _ _ _ _ _ _ q1804 q69 (Int.negSucc 39999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q1806 := Oom.fuse_both _ _ _ _ _ _ q1805 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) (@Eq.refl ℤ (Int.ofNat 7))
               have q1807 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 40000000000000000000000000000000000000000000000000000000000000000000000000)
                 (Int.ofNat 39999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993)
               have q1808 := Oom.fuse_cancel _ _ _ _ _ _ q1807 q75 (Int.negSucc 39999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q1809 := @Eq.refl ℤ (Int.negSucc 39999999999999999999999999999999999999999999999999999999999999999999999999999999999999999992)
               have q1810 := Oom.fuse_both _ _ _ _ _ _ q1808 Oom.dotU (Int.ofNat 7) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1809
               have q1811 := Oom.fuse_pos _ _ _ _ _ _ q1810 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q91
               have q1812 := Oom.fuse_pos _ _ _ _ _ _ q1806 rfl rfl rfl true _ q1811 q158
               have q1813 := Oom.fuse_pos _ _ _ _ _ _ q1802 rfl rfl rfl true _ q1812 q174
               let q1815 := Oom.L q2
               have q1818 := Oom.fuse_right _ _ _ _ _ _ q13 q14 (Int.negSucc 395) (Int.ofNat 396) rfl
               have q1819 := Oom.fuse_right _ _ _ _ _ _ q1818 q16 (Int.negSucc 9999) (Int.ofNat 10000) rfl
               have q1820 := Oom.fuse_right _ _ _ _ _ _ q1819 q18 (Int.ofNat 10) (Int.negSucc 9) rfl
               have q1821 := Oom.fuse_right _ _ _ _ _ _ q1820 q20 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
               have q1822 := Oom.fuse_right _ _ _ _ _ _ q1821 q22 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q1823 := Oom.fuse_left _ _ _ _ _ _ q1822 q1815 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q1824 := Oom.fuse_cancel _ _ _ _ _ _ q1823 q8 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q1825 := Oom.fuse_both _ _ _ _ _ _ q1824 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q1826 := Oom.fuse_cancel _ _ _ _ _ _ q28 q14 (Int.ofNat 396) (Int.negSucc 395) rfl
               have q1827 := Oom.fuse_cancel _ _ _ _ _ _ q1826 q16 (Int.ofNat 10000) (Int.negSucc 9999) rfl
               have q1828 := Oom.fuse_cancel _ _ _ _ _ _ q1827 q18 (Int.negSucc 9) (Int.ofNat 10) rfl
               have q1829 := Oom.fuse_cancel _ _ _ _ _ _ q1828 q20 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1830 := Oom.fuse_cancel _ _ _ _ _ _ q1829 q22 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q1831 := Oom.fuse_cancel _ _ _ _ _ _ q1830 q1815 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q1832 := Oom.fuse_both _ _ _ _ _ _ q1831 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               let q1834 := Oom.L (q3 / c.H)
               have q1836 := fun (q1833 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1815 (Oom.dot (Int.negSucc 0) q1834 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ q2 (@Eq.refl ℕ (q3 / c.H)))
                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q1834 q1815 _ _ rfl) q1833)
               let q1838 := Oom.L q3
               have q1840 := Oom.binary_num _ _ (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true)
               have q1841 := Oom.binary_eq _ _ (T_eq c) (Binary.pow c.dT q1840)
               have q1842 := Oom.binary_eq _ _ (p_eq c) (Binary.pow c.dp q1840)
               have q1843 := Oom.binary_eq _ _ (h_eq c) (Binary.pow (shield 10000) q1842)
               have q1844 := Oom.binary_eq _ _ (s_eq c) (Binary.pow c.S q1840)
               have q1845 := Binary.div (Binary.mul (Binary.pow c.h q1840) q1843) (Binary.pow 4 q1844)
               have q1846 := Binary.mul q1841 (Oom.binary_eq _ _ (P_eq c) q1845)
               have q1847 := Binary.mul (Oom.binary_eq _ _ (E_eq c) q1846) (Binary.pow (shield 400) q1844)
               have q1848 := Oom.binary_eq _ _ (H_eq c) (Binary.pow c.dH q1840)
               have q1850 := fun (q1837 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1834 (Oom.dot (Int.ofNat 1) q309 (Oom.dot (Int.negSucc 0) q1838 Oom.dotZ))))) (q1839 : Oom.Miss false (Oom.dot
                 (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q309 Oom.dotZ))) => Oom.Laws.L_div_exact _ _ _ rfl (Oom.binary_eq q3 _ rfl q1847) q1848 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1834 _ _ _
                 (@Oom.Order.step _ _ q1838 q309 _ _ rfl) rfl) q1837) q1839
               have q1851 := Oom.fuse_left _ _ _ _ _ _ q1822 q1838 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q1852 := Oom.fuse_left _ _ _ _ _ _ q1851 q309 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
               have q1853 := Oom.fuse_cancel _ _ _ _ _ _ q1852 q1834 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q1854 := Oom.fuse_both _ _ _ _ _ _ q1853 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1855 := Oom.fuse_left _ _ _ _ _ _ q28 q14 (Int.ofNat 396) (Int.ofNat 396) rfl
               have q1856 := Oom.fuse_left _ _ _ _ _ _ q1855 q16 (Int.ofNat 10000) (Int.ofNat 10000) rfl
               have q1857 := Oom.fuse_cancel _ _ _ _ _ _ q1856 q18 (Int.negSucc 9) (Int.ofNat 10) rfl
               have q1858 := Oom.fuse_left _ _ _ _ _ _ q1857 q20 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
               have q1859 := Oom.fuse_left _ _ _ _ _ _ q1858 q22 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q1860 := Oom.fuse_left _ _ _ _ _ _ q1859 q1838 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q1861 := Oom.fuse_cancel _ _ _ _ _ _ q1860 q309 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q1862 := Oom.fuse_both _ _ _ _ _ _ q1861 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q1863 := Oom.fuse_cancel _ _ _ _ _ _ q1827 q20 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q1864 := Oom.fuse_cancel _ _ _ _ _ _ q1863 q22 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1865 := Oom.fuse_cancel _ _ _ _ _ _ q1864 q1838 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q1866 := Oom.fuse_both _ _ _ _ _ _ q1865 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               let q1868 := Oom.L q1492
               have q1870 := fun (q1867 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1838 (Oom.dot (Int.negSucc 0) q1868 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ q3 (@Eq.refl ℕ q1492))
                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q1868 q1838 _ _ rfl) q1867)
               have q1871 := Oom.fuse_right _ _ _ _ _ _ q1819 q20 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q1872 := Oom.fuse_right _ _ _ _ _ _ q1871 q22 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
               have q1873 := Oom.fuse_left _ _ _ _ _ _ q1872 q1868 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q1874 := Oom.fuse_cancel _ _ _ _ _ _ q1873 q1838 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q1875 := Oom.fuse_both _ _ _ _ _ _ q1874 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               let q1877 := Oom.L q1060
               have q1881 := fun (q1876 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1868 (Oom.dot (Int.negSucc 0) q1877 (Oom.dot (Int.negSucc 0) q310 Oom.dotZ))))) (q1878 : Oom.Miss false (Oom.dot
                 (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q310 Oom.dotZ))) (q1879 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1877 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl
                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1868 _ _ _ (@Oom.Order.step _ _ q310 q1877 _ _ rfl) rfl) q1876) q1878 q1879
               have q1882 := Oom.fuse_left _ _ _ _ _ _ q1872 q310 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q1883 := Oom.fuse_left _ _ _ _ _ _ q1882 q1877 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q1884 := Oom.fuse_cancel _ _ _ _ _ _ q1883 q1868 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q1885 := Oom.fuse_both _ _ _ _ _ _ q1884 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1886 := Oom.fuse_both _ _ _ _ _ _ q28 q14 (Int.ofNat 396) (Int.negSucc 399) (Int.negSucc 3) rfl
               have q1887 := Oom.fuse_left _ _ _ _ _ _ q1886 q16 (Int.ofNat 10000) (Int.ofNat 10000) rfl
               have q1888 := Oom.fuse_left _ _ _ _ _ _ q1887 q20 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q1889 := Oom.fuse_left _ _ _ _ _ _ q1888 q22 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
               have q1890 := Oom.fuse_left _ _ _ _ _ _ q1889 q310 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q1891 := Oom.fuse_cancel _ _ _ _ _ _ q1890 q1877 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q1892 := Oom.fuse_both _ _ _ _ _ _ q1891 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q1893 := Oom.fuse_cancel _ _ _ _ _ _ q28 q14 (Int.negSucc 3) (Int.ofNat 4) rfl
               have q1894 := Oom.fuse_cancel _ _ _ _ _ _ q1893 q16 (Int.ofNat 10000) (Int.negSucc 9999) rfl
               have q1895 := Oom.fuse_cancel _ _ _ _ _ _ q1894 q20 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q1896 := Oom.fuse_cancel _ _ _ _ _ _ q1895 q22 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1897 := Oom.fuse_cancel _ _ _ _ _ _ q1896 q310 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q1898 := Oom.fuse_both _ _ _ _ _ _ q1897 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q1901 := fun (q1899 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q310 q345))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (E_eq c))) (@Oom.Order.restore _ _ _ _
                 (@Oom.Order.step _ _ q337 q310 _ q345 rfl) q1899)
               have q1902 := Oom.fuse_right _ _ _ _ _ _ q13 q14 (Int.ofNat 4) (Int.negSucc 3) rfl
               have q1903 := Oom.fuse_right _ _ _ _ _ _ q1902 q16 (Int.negSucc 9999) (Int.ofNat 10000) rfl
               have q1904 := Oom.fuse_right _ _ _ _ _ _ q1903 q20 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q1905 := Oom.fuse_right _ _ _ _ _ _ q1904 q22 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
               have q1906 := Oom.fuse_left _ _ _ _ _ _ q1905 q337 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q1907 := Oom.fuse_cancel _ _ _ _ _ _ q1906 q310 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q1908 := Oom.fuse_both _ _ _ _ _ _ q1907 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q1913 := fun (q1909 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q337 (Oom.dot (Int.negSucc 0) q342 (Oom.dot (Int.negSucc 0) q343 Oom.dotZ))))) (q1910 : Oom.Miss false (Oom.dot
                 (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q343 Oom.dotZ))) (q1911 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q342 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl
                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q337 _ _ _ (@Oom.Order.step _ _ q343 q342 _ _ rfl) rfl) q1909) q1910 q1911
               have q1914 := Oom.fuse_left _ _ _ _ _ _ q1904 q343 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q1915 := Oom.fuse_right _ _ _ _ _ _ q1914 q22 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
               have q1916 := Oom.fuse_left _ _ _ _ _ _ q1915 q342 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q1917 := Oom.fuse_cancel _ _ _ _ _ _ q1916 q337 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q1918 := Oom.fuse_both _ _ _ _ _ _ q1917 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q1919 := Oom.fuse_left _ _ _ _ _ _ q1894 q20 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q1920 := Oom.fuse_left _ _ _ _ _ _ q1919 q343 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q1921 := Oom.fuse_cancel _ _ _ _ _ _ q1920 q22 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1922 := Oom.fuse_cancel _ _ _ _ _ _ q1921 q342 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q1923 := Oom.fuse_both _ _ _ _ _ _ q1922 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q1926 := fun (q1924 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q343 (Oom.dot (Int.negSucc 0) q361 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (T_eq c)))
                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q361 q343 _ _ rfl) q1924)
               have q1927 := Oom.fuse_right _ _ _ _ _ _ q13 q20 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q1928 := Oom.fuse_left _ _ _ _ _ _ q1927 q361 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q1929 := Oom.fuse_cancel _ _ _ _ _ _ q1928 q343 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q1930 := Oom.fuse_both _ _ _ _ _ _ q1929 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1931 := Oom.fuse_cancel _ _ _ _ _ _ q28 q20 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q1932 := Oom.fuse_cancel _ _ _ _ _ _ q1931 q361 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q1933 := Oom.fuse_both _ _ _ _ _ _ q1932 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q1934 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q361 (Oom.dot (Int.negSucc 0) q20 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ q360))
               have q1935 := Oom.fuse_pos _ _ _ _ _ _ q1933 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1934
               have q1936 := Oom.fuse_neg _ _ _ _ _ _ q1930 rfl rfl rfl false false q1935
               have q1937 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1926 q1936)
               have q1938 := Oom.fuse_cancel _ _ _ _ _ _ q1931 q343 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q1939 := Oom.fuse_both _ _ _ _ _ _ q1938 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q1940 := Oom.fuse_pos _ _ _ _ _ _ q1939 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1937
               have q1943 := fun (q1941 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q342 q387))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (P_eq c))) (@Oom.Order.restore _ _ _ _
                 (@Oom.Order.step _ _ q379 q342 _ q387 rfl) q1941)
               have q1944 := Oom.fuse_right _ _ _ _ _ _ q1903 q22 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q1945 := Oom.fuse_left _ _ _ _ _ _ q1944 q379 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q1946 := Oom.fuse_cancel _ _ _ _ _ _ q1945 q342 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q1947 := Oom.fuse_both _ _ _ _ _ _ q1946 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               let q1950 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q384 Oom.dotZ)
               have q1952 := fun (q1948 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q379 (Oom.dot (Int.ofNat 1) q384 q407)))) (q1949 : Oom.Miss false q1950) => Oom.Laws.L_div_exact _ _ _ rfl (Binary.mul
                 (Binary.pow c.h q1840) q1843) (Binary.pow 4 q1844) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q379 _ _ _ (@Oom.Order.step _ _ q385 q384 _ q407 rfl) rfl) q1948) q1949
               have q1953 := Oom.fuse_left _ _ _ _ _ _ q1944 q385 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q1954 := Oom.fuse_left _ _ _ _ _ _ q1953 q384 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
               have q1955 := Oom.fuse_cancel _ _ _ _ _ _ q1954 q379 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q1956 := Oom.fuse_both _ _ _ _ _ _ q1955 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1957 := Oom.fuse_left _ _ _ _ _ _ q1893 q16 (Int.ofNat 10000) (Int.ofNat 10000) rfl
               have q1958 := Oom.fuse_left _ _ _ _ _ _ q1957 q22 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q1959 := Oom.fuse_left _ _ _ _ _ _ q1958 q385 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q1960 := Oom.fuse_cancel _ _ _ _ _ _ q1959 q384 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1961 := Oom.fuse_both _ _ _ _ _ _ q1960 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q1962 := Oom.fuse_cancel _ _ _ _ _ _ q28 q16 (Int.ofNat 10000) (Int.negSucc 9999) rfl
               have q1963 := Oom.fuse_cancel _ _ _ _ _ _ q1962 q22 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q1964 := Oom.fuse_cancel _ _ _ _ _ _ q1963 q385 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q1965 := Oom.fuse_both _ _ _ _ _ _ q1964 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               let q1967 := Oom.dot (Int.negSucc 0) q405 Oom.dotZ
               have q1971 := fun (q1966 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q385 (Oom.dot (Int.negSucc 0) q404 q1967)))) (q1968 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q1967))
                 (q1969 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q404 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q385 _ _ _
                 (@Oom.Order.step _ _ q405 q404 _ q1967 rfl) rfl) q1966) q1968 q1969
               have q1972 := Oom.fuse_right _ _ _ _ _ _ q13 q16 (Int.negSucc 9999) (Int.ofNat 10000) rfl
               have q1973 := Oom.fuse_right _ _ _ _ _ _ q1972 q22 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q1974 := Oom.fuse_left _ _ _ _ _ _ q1973 q405 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q1975 := Oom.fuse_left _ _ _ _ _ _ q1974 q404 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q1976 := Oom.fuse_cancel _ _ _ _ _ _ q1975 q385 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q1977 := Oom.fuse_both _ _ _ _ _ _ q1976 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q1978 := Oom.fuse_left _ _ _ _ _ _ q1962 q22 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q1979 := Oom.fuse_left _ _ _ _ _ _ q1978 q405 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q1980 := Oom.fuse_cancel _ _ _ _ _ _ q1979 q404 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q1981 := Oom.fuse_both _ _ _ _ _ _ q1980 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1982 := Oom.fuse_cancel _ _ _ _ _ _ q28 q22 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q1983 := Oom.fuse_cancel _ _ _ _ _ _ q1982 q405 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q1984 := Oom.fuse_both _ _ _ _ _ _ q1983 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q1985 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q405 (Oom.dot (Int.negSucc 0) q22 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ q376))
               have q1986 := Oom.fuse_pos _ _ _ _ _ _ q1984 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1985
               have q1989 := fun (q1987 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q404 q473))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (h_eq c))) (@Oom.Order.restore _ _ _ _
                 (@Oom.Order.step _ _ q431 q404 _ q473 rfl) q1987)
               have q1990 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ q425) _ (shield_eq 10000) (@Eq.refl Bool true)
               have q1991 := Oom.fuse_right _ _ _ _ _ _ q427 q16 (Int.negSucc 9999) (Int.ofNat 1) rfl
               have q1992 := Oom.fuse_left _ _ _ _ _ _ q1991 q429 (Int.negSucc 9999) (Int.negSucc 0) rfl
               have q1993 := Oom.fuse_cancel _ _ _ _ _ _ q1992 q431 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q1994 := Oom.fuse_both _ _ _ _ _ _ q1993 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q1997 := fun (q1995 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q429 (Oom.dot (Int.negSucc 0) q435 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (p_eq c)))
                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q435 q429 _ _ rfl) q1995)
               have q1998 := Oom.fuse_right _ _ _ _ _ _ q13 q16 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q1999 := Oom.fuse_left _ _ _ _ _ _ q1998 q435 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q2000 := Oom.fuse_cancel _ _ _ _ _ _ q1999 q429 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q2001 := Oom.fuse_both _ _ _ _ _ _ q2000 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q2002 := Oom.fuse_cancel _ _ _ _ _ _ q28 q16 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q2003 := Oom.fuse_cancel _ _ _ _ _ _ q2002 q435 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q2004 := Oom.fuse_both _ _ _ _ _ _ q2003 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q2005 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q435 (Oom.dot (Int.negSucc 0) q16 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dp)))
               have q2006 := Oom.fuse_pos _ _ _ _ _ _ q2004 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2005
               have q2007 := Oom.fuse_neg _ _ _ _ _ _ q2001 rfl rfl rfl false false q2006
               have q2008 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1997 q2007)
               have q2009 := Oom.fuse_cancel _ _ _ _ _ _ q2002 q429 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q2010 := Oom.fuse_both _ _ _ _ _ _ q2009 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q2011 := Oom.fuse_pos _ _ _ _ _ _ q2010 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2008
               have q2012 := Oom.fuse_neg _ _ _ _ _ _ q1994 rfl rfl rfl false false q2011
               have q2013 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q431 (Oom.dot (Int.negSucc 9999) q429 Oom.dotZ)))) _ q1990 q2012
               have q2014 := Oom.fuse_cancel _ _ _ _ _ _ q1962 q431 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q2015 := Oom.fuse_both _ _ _ _ _ _ q2014 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q2016 := Oom.fuse_pos _ _ _ _ _ _ q2015 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2013)
               have q2017 := Oom.fuse_left _ _ _ _ _ _ q1972 q431 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q2018 := Oom.fuse_cancel _ _ _ _ _ _ q2017 q404 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q2019 := Oom.fuse_both _ _ _ _ _ _ q2018 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q2020 := Oom.fuse_neg _ _ _ _ _ _ q2019 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2016
               have q2021 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1989 q2020)
               have q2022 := Oom.fuse_pos _ _ _ _ _ _ q1981 rfl rfl rfl true _ q1986 q2021
               have q2023 := Oom.fuse_neg _ _ _ _ _ _ q1977 rfl rfl rfl false false q2022
               have q2024 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
               have q2025 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
               have q2026 := Oom.fuse_right _ _ _ _ _ _ q2024 q14 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) q2025
               have q2027 := Oom.fuse_cancel _ _ _ _ _ _ q2026 q16 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q2028 := Oom.fuse_both _ _ _ _ _ _ q2027 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q2029 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
               have q2030 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
               have q2031 := Oom.fuse_right _ _ _ _ _ _ q2029 q69 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q2030
               have q2032 := Oom.fuse_cancel _ _ _ _ _ _ q2031 q14 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q2033 := Oom.fuse_both _ _ _ _ _ _ q2032 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q2034 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
               have q2035 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
               have q2036 := Oom.fuse_right _ _ _ _ _ _ q2034 q75 (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q2035
               have q2037 := Oom.fuse_cancel _ _ _ _ _ _ q2036 q69 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q2038 := Oom.fuse_both _ _ _ _ _ _ q2037 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q2039 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                 (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
               have q2040 := Oom.fuse_cancel _ _ _ _ _ _ q2039 q75 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1)
                 (@Eq.refl ℤ (Int.ofNat 0))
               have q2041 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
               have q2042 := Oom.fuse_both _ _ _ _ _ _ q2040 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q2041
               have q2043 := Oom.fuse_pos _ _ _ _ _ _ q2042 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q91
               have q2044 := Oom.fuse_pos _ _ _ _ _ _ q2038 rfl rfl rfl false _ q2043 q158
               have q2045 := Oom.fuse_pos _ _ _ _ _ _ q2033 rfl rfl rfl false _ q2044 q174
               have q2046 := Oom.fuse_pos _ _ _ _ _ _ q2028 rfl rfl rfl false _ q2045 q190
               have q2047 := Oom.fuse_right _ _ _ _ _ _ q494 q16 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
               have q2048 := Oom.fuse_cancel _ _ _ _ _ _ q2047 q18 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q2049 := Oom.fuse_both _ _ _ _ _ _ q2048 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q2050 := Oom.fuse_pos _ _ _ _ _ _ q2049 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2046 q206
               have q2051 := Oom.fuse_right _ _ _ _ _ _ q489 q18 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
               have q2052 := Oom.fuse_cancel _ _ _ _ _ _ q2051 q20 (Int.negSucc 999999999999999999) (Int.ofNat 1) rfl
               have q2053 := Oom.fuse_both _ _ _ _ _ _ q2052 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q2054 := Oom.fuse_pos _ _ _ _ _ _ q2053 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2050 q222
               have q2055 := Oom.fuse_right _ _ _ _ _ _ q28 q20 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
               have q2056 := Oom.fuse_cancel _ _ _ _ _ _ q2055 q22 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q2057 := Oom.fuse_both _ _ _ _ _ _ q2056 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q2058 := Oom.fuse_pos _ _ _ _ _ _ q2057 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2054 q238
               have q2059 := Oom.fuse_right _ _ _ _ _ _ q28 q22 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q2060 := Oom.fuse_cancel _ _ _ _ _ _ q2059 q405 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q2061 := Oom.fuse_both _ _ _ _ _ _ q2060 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
               have q2062 := Oom.fuse_pos _ _ _ _ _ _ q2061 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2058 q1985
               let q2063 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q385 (Oom.dot (Int.negSucc 0) q22 (Oom.dot (Int.negSucc 9999) q16 Oom.dotZ)))
               have q2064 := Oom.FM.Forward.constImp (Oom.Miss false q2063) _ q2062
               have q2065 := Oom.fuse_pos _ _ _ _ _ _ q465 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q91
               have q2066 := Oom.fuse_pos _ _ _ _ _ _ q461 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2065 q158
               have q2067 := Oom.fuse_pos _ _ _ _ _ _ q457 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2066 q174
               have q2068 := Oom.fuse_pos _ _ _ _ _ _ q453 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2067 q190
               have q2069 := Oom.fuse_right _ _ _ _ _ _ q28 q16 (Int.negSucc 9999) (Int.negSucc 9999) rfl
               have q2070 := Oom.fuse_cancel _ _ _ _ _ _ q2069 q404 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q2071 := Oom.fuse_both _ _ _ _ _ _ q2070 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
               have q2072 := Oom.fuse_pos _ _ _ _ _ _ q2071 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2068 q2021
               have q2073 := Oom.FM.Forward.constImp (Oom.Miss false q2063) _ q2072
               have q2074 := Oom.FM.Forward.lift3 _ _ _ _ q1971 q2023 q2064 q2073
               have q2075 := Oom.fuse_pos _ _ _ _ _ _ q1965 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2074)
               have q2076 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.s ^ 4)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
               have q2077 := Oom.fuse_right _ _ _ _ _ _ q530 q14 (Int.ofNat 4) (Int.negSucc 0) rfl
               have q2078 := Oom.fuse_left _ _ _ _ _ _ q2077 q532 (Int.ofNat 4) (Int.ofNat 1) rfl
               have q2079 := Oom.fuse_cancel _ _ _ _ _ _ q2078 q384 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q2080 := Oom.fuse_both _ _ _ _ _ _ q2079 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q2081 := Oom.fuse_neg _ _ _ _ _ _ q2080 rfl rfl rfl false false q755
               have q2082 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4000000000000000000) (Int.ofNat 1)
               have q2083 := Oom.fuse_right _ _ _ _ _ _ q2082 q75 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 3999999999999999999999999999999999999999999999999999999999999999999999999) rfl
               have q2084 := Oom.fuse_cancel _ _ _ _ _ _ q2083 q69 (Int.negSucc 3999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q2085 := Oom.fuse_both _ _ _ _ _ _ q2084 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q2086 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000000)
                 (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
               have q2087 := Oom.fuse_cancel _ _ _ _ _ _ q2086 q75 (Int.negSucc 3999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q2088 := @Eq.refl ℤ (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
               have q2089 := Oom.fuse_both _ _ _ _ _ _ q2087 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q2088
               have q2090 := Oom.fuse_pos _ _ _ _ _ _ q2089 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q91
               have q2091 := Oom.fuse_pos _ _ _ _ _ _ q2085 rfl rfl rfl true _ q2090 q158
               have q2092 := Oom.fuse_right _ _ _ _ _ _ q1105 q69 (Int.negSucc 999999999999999999) (Int.negSucc 3999999999999999999) rfl
               have q2093 := Oom.fuse_cancel _ _ _ _ _ _ q2092 q14 (Int.negSucc 3) (Int.ofNat 1) rfl
               have q2094 := Oom.fuse_both _ _ _ _ _ _ q2093 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q2095 := Oom.fuse_pos _ _ _ _ _ _ q2094 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2091 q174
               have q2096 := Oom.fuse_cancel _ _ _ _ _ _ q1902 q384 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q2097 := Oom.fuse_both _ _ _ _ _ _ q2096 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
               have q2098 := Oom.fuse_neg _ _ _ _ _ _ q2097 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2095
               have q2099 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q384 (Oom.dot (Int.ofNat 4) q532 Oom.dotZ)))) (Oom.Miss false q1950) _ q2076 q2081 q2098
               have q2100 := Oom.fuse_pos _ _ _ _ _ _ q1961 rfl rfl rfl true _ q2075 (Oom.FM.Forward.toHolds _ _ q2099)
               have q2101 := Oom.fuse_neg _ _ _ _ _ _ q1956 rfl rfl rfl false false q2100
               have q2102 := Oom.fuse_right _ _ _ _ _ _ q28 q14 (Int.negSucc 3) (Int.negSucc 3) rfl
               have q2103 := Oom.fuse_cancel _ _ _ _ _ _ q2102 q384 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q2104 := Oom.fuse_both _ _ _ _ _ _ q2103 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
               have q2105 := Oom.fuse_pos _ _ _ _ _ _ q2089 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q91
               have q2106 := Oom.fuse_pos _ _ _ _ _ _ q2085 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2105 q158
               have q2107 := Oom.fuse_pos _ _ _ _ _ _ q2094 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2106 q174
               have q2108 := Oom.fuse_pos _ _ _ _ _ _ q2104 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2107 (Oom.FM.Forward.toHolds _ _ q556)
               let q2109 := Oom.dot (Int.negSucc 9999) q16 (Oom.dot (Int.ofNat 4) q14 Oom.dotZ)
               have q2110 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q379 (Oom.dot (Int.negSucc 0) q22 q2109)))) _ q2108
               have q2111 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1952 q2101 q2110)
               have q2112 := Oom.fuse_cancel _ _ _ _ _ _ q1894 q22 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q2113 := Oom.fuse_cancel _ _ _ _ _ _ q2112 q379 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q2114 := Oom.fuse_both _ _ _ _ _ _ q2113 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q2115 := Oom.fuse_pos _ _ _ _ _ _ q2114 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2111
               have q2116 := Oom.fuse_neg _ _ _ _ _ _ q1947 rfl rfl rfl false false q2115
               have q2117 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1943 q2116)
               have q2118 := Oom.fuse_pos _ _ _ _ _ _ q1923 rfl rfl rfl true _ q1940 q2117
               have q2119 := Oom.fuse_neg _ _ _ _ _ _ q1918 rfl rfl rfl false false q2118
               have q2120 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                 (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
               have q2121 := Oom.fuse_cancel _ _ _ _ _ _ q2120 q75 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ
                 (Int.ofNat 0))
               have q2122 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
               have q2123 := Oom.fuse_both _ _ _ _ _ _ q2121 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q2122
               have q2124 := Oom.fuse_pos _ _ _ _ _ _ q2123 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q91
               have q2125 := Oom.fuse_right _ _ _ _ _ _ q2029 q75 (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
               have q2126 := Oom.fuse_cancel _ _ _ _ _ _ q2125 q69 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q2127 := Oom.fuse_both _ _ _ _ _ _ q2126 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q2128 := Oom.fuse_pos _ _ _ _ _ _ q2127 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2124 q158
               have q2129 := Oom.fuse_right _ _ _ _ _ _ q2024 q69 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) rfl
               have q2130 := Oom.fuse_cancel _ _ _ _ _ _ q2129 q14 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q2131 := Oom.fuse_both _ _ _ _ _ _ q2130 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q2132 := Oom.fuse_pos _ _ _ _ _ _ q2131 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2128 q174
               have q2133 := Oom.fuse_right _ _ _ _ _ _ q494 q14 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
               have q2134 := Oom.fuse_cancel _ _ _ _ _ _ q2133 q16 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q2135 := Oom.fuse_both _ _ _ _ _ _ q2134 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q2136 := Oom.fuse_pos _ _ _ _ _ _ q2135 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2132 q190
               have q2137 := Oom.fuse_right _ _ _ _ _ _ q489 q16 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
               have q2138 := Oom.fuse_cancel _ _ _ _ _ _ q2137 q18 (Int.negSucc 999999999999999999) (Int.ofNat 1) rfl
               have q2139 := Oom.fuse_both _ _ _ _ _ _ q2138 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q2140 := Oom.fuse_pos _ _ _ _ _ _ q2139 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2136 q206
               have q2141 := Oom.fuse_right _ _ _ _ _ _ q28 q18 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
               have q2142 := Oom.fuse_cancel _ _ _ _ _ _ q2141 q20 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q2143 := Oom.fuse_both _ _ _ _ _ _ q2142 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q2144 := Oom.fuse_pos _ _ _ _ _ _ q2143 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2140 q222
               have q2145 := Oom.fuse_right _ _ _ _ _ _ q28 q20 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q2146 := Oom.fuse_cancel _ _ _ _ _ _ q2145 q343 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q2147 := Oom.fuse_both _ _ _ _ _ _ q2146 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
               have q2148 := Oom.fuse_pos _ _ _ _ _ _ q2147 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2144 q1937
               let q2149 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q337 (Oom.dot (Int.negSucc 0) q22 (Oom.dot (Int.negSucc 0) q20 q2109)))
               have q2150 := Oom.FM.Forward.constImp (Oom.Miss false q2149) _ q2148
               have q2151 := Oom.fuse_right _ _ _ _ _ _ q28 q14 (Int.ofNat 4) (Int.ofNat 4) rfl
               have q2152 := Oom.fuse_right _ _ _ _ _ _ q2151 q16 (Int.negSucc 9999) (Int.negSucc 9999) rfl
               have q2153 := Oom.fuse_right _ _ _ _ _ _ q2152 q22 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q2154 := Oom.fuse_cancel _ _ _ _ _ _ q2153 q342 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q2155 := Oom.fuse_both _ _ _ _ _ _ q2154 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
               have q2156 := Oom.fuse_pos _ _ _ _ _ _ q581 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q91
               have q2157 := Oom.fuse_pos _ _ _ _ _ _ q577 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2156 q158
               have q2158 := Oom.fuse_pos _ _ _ _ _ _ q572 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2157 q174
               have q2159 := Oom.fuse_pos _ _ _ _ _ _ q587 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2158 q190
               have q2160 := Oom.fuse_pos _ _ _ _ _ _ q567 rfl rfl rfl false _ q2159 q206
               have q2161 := Oom.fuse_pos _ _ _ _ _ _ q563 rfl rfl rfl false _ q2160 q222
               have q2162 := Oom.fuse_pos _ _ _ _ _ _ q593 rfl rfl rfl false _ q2161 q238
               have q2163 := Oom.fuse_pos _ _ _ _ _ _ q2155 rfl rfl rfl false _ q2162 q2117
               have q2164 := Oom.FM.Forward.constImp (Oom.Miss false q2149) _ q2163
               have q2165 := Oom.FM.Forward.lift3 _ _ _ _ q1913 q2119 q2150 q2164
               have q2166 := Oom.fuse_cancel _ _ _ _ _ _ q1896 q337 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q2167 := Oom.fuse_both _ _ _ _ _ _ q2166 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q2168 := Oom.fuse_pos _ _ _ _ _ _ q2167 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2165)
               have q2169 := Oom.fuse_neg _ _ _ _ _ _ q1908 rfl rfl rfl false false q2168
               have q2170 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1901 q2169)
               have q2171 := Oom.fuse_pos _ _ _ _ _ _ q1898 rfl rfl rfl true _ Oom.miss_zero q2170
               have q2172 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ q1060) _ (shield_eq 400) (@Eq.refl Bool true)
               have q2173 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 400)
               have q2174 := Oom.fuse_right _ _ _ _ _ _ q2173 q14 (Int.negSucc 399) (Int.ofNat 1) rfl
               have q2175 := Oom.fuse_left _ _ _ _ _ _ q2174 q532 (Int.negSucc 399) (Int.negSucc 0) rfl
               have q2176 := Oom.fuse_cancel _ _ _ _ _ _ q2175 q1877 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q2177 := Oom.fuse_both _ _ _ _ _ _ q2176 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q2178 := Oom.fuse_neg _ _ _ _ _ _ q2177 rfl rfl rfl false false q554
               have q2179 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1877 (Oom.dot (Int.negSucc 399) q532 Oom.dotZ)))) _ q2172 q2178
               have q2180 := Oom.fuse_pos _ _ _ _ _ _ q1892 rfl rfl rfl true _ q2171 (Oom.FM.Forward.toHolds _ _ q2179)
               have q2181 := Oom.fuse_neg _ _ _ _ _ _ q1885 rfl rfl rfl false false q2180
               have q2182 := Oom.fuse_right _ _ _ _ _ _ q2152 q20 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q2183 := Oom.fuse_right _ _ _ _ _ _ q2182 q22 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q2184 := Oom.fuse_cancel _ _ _ _ _ _ q2183 q310 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q2185 := Oom.fuse_both _ _ _ _ _ _ q2184 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q2186 := Oom.fuse_pos _ _ _ _ _ _ q635 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q91
               have q2187 := Oom.fuse_pos _ _ _ _ _ _ q631 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2186 q158
               have q2188 := Oom.fuse_pos _ _ _ _ _ _ q626 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2187 q174
               have q2189 := Oom.fuse_pos _ _ _ _ _ _ q621 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2188 q190
               have q2190 := Oom.fuse_pos _ _ _ _ _ _ q616 rfl rfl rfl false _ q2189 q206
               have q2191 := Oom.fuse_pos _ _ _ _ _ _ q611 rfl rfl rfl false _ q2190 q222
               have q2192 := Oom.fuse_pos _ _ _ _ _ _ q644 rfl rfl rfl false _ q2191 q238
               have q2193 := Oom.fuse_pos _ _ _ _ _ _ q2185 rfl rfl rfl false _ q2192 q2170
               let q2194 := Oom.dot (Int.negSucc 9999) q16 (Oom.dot (Int.negSucc 395) q14 Oom.dotZ)
               let q2195 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1868 (Oom.dot (Int.negSucc 0) q22 (Oom.dot (Int.negSucc 0) q20 q2194)))
               have q2196 := Oom.FM.Forward.constImp (Oom.Miss false q2195) _ q2193
               have q2197 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 400) (Int.ofNat 1)
               have q2198 := Oom.fuse_right _ _ _ _ _ _ q2197 q69 (Int.negSucc 999999999999999999) (Int.negSucc 399999999999999999999) rfl
               have q2199 := Oom.fuse_cancel _ _ _ _ _ _ q2198 q14 (Int.negSucc 399) (Int.ofNat 1) rfl
               have q2200 := Oom.fuse_both _ _ _ _ _ _ q2199 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q2201 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 400000000000000000000) (Int.ofNat 1)
               have q2202 := Oom.fuse_right _ _ _ _ _ _ q2201 q75 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 399999999999999999999999999999999999999999999999999999999999999999999999999) rfl
               have q2203 := Oom.fuse_cancel _ _ _ _ _ _ q2202 q69 (Int.negSucc 399999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q2204 := Oom.fuse_both _ _ _ _ _ _ q2203 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q2205 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 400000000000000000000000000000000000000000000000000000000000000000000000000)
                 (Int.ofNat 400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
               have q2206 := Oom.fuse_cancel _ _ _ _ _ _ q2205 q75 (Int.negSucc 399999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q2207 := @Eq.refl ℤ (Int.negSucc 400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
               have q2208 := Oom.fuse_both _ _ _ _ _ _ q2206 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q2207
               have q2209 := Oom.fuse_pos _ _ _ _ _ _ q2208 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q91
               have q2210 := Oom.fuse_pos _ _ _ _ _ _ q2204 rfl rfl rfl false _ q2209 q158
               have q2211 := Oom.fuse_pos _ _ _ _ _ _ q2200 rfl rfl rfl false _ q2210 q174
               have q2212 := Oom.fuse_right _ _ _ _ _ _ q28 q14 (Int.negSucc 399) (Int.negSucc 399) rfl
               have q2213 := Oom.fuse_cancel _ _ _ _ _ _ q2212 q1877 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q2214 := Oom.fuse_both _ _ _ _ _ _ q2213 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
               have q2215 := Oom.fuse_pos _ _ _ _ _ _ q2214 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2211 (Oom.FM.Forward.toHolds _ _ q2179)
               have q2216 := Oom.FM.Forward.constImp (Oom.Miss false q2195) _ q2215
               have q2217 := Oom.FM.Forward.lift3 _ _ _ _ q1881 q2181 q2196 q2216
               have q2218 := Oom.fuse_cancel _ _ _ _ _ _ q1864 q1868 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q2219 := Oom.fuse_both _ _ _ _ _ _ q2218 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q2220 := Oom.fuse_pos _ _ _ _ _ _ q2219 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2217)
               have q2221 := Oom.fuse_neg _ _ _ _ _ _ q1875 rfl rfl rfl false false q2220
               have q2222 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1870 q2221)
               have q2223 := Oom.fuse_pos _ _ _ _ _ _ q1866 rfl rfl rfl true _ Oom.miss_zero q2222
               have q2224 := Oom.fuse_right _ _ _ _ _ _ q13 q18 (Int.ofNat 10) (Int.negSucc 9) rfl
               have q2225 := Oom.fuse_left _ _ _ _ _ _ q2224 q657 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q2226 := Oom.fuse_cancel _ _ _ _ _ _ q2225 q309 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q2227 := Oom.fuse_both _ _ _ _ _ _ q2226 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q2228 := Oom.fuse_cancel _ _ _ _ _ _ q28 q18 (Int.negSucc 9) (Int.ofNat 10) rfl
               have q2229 := Oom.fuse_cancel _ _ _ _ _ _ q2228 q667 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q2230 := Oom.fuse_both _ _ _ _ _ _ q2229 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q2231 := Oom.Laws.V_mul_l_up _ _ _ (@Eq.refl ℕ q666) _ (@Eq.refl ℕ 10)
               have q2232 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q667 (Oom.dot (Int.ofNat 10) q18 Oom.dotZ))) q2231
               have q2233 := Oom.fuse_pos _ _ _ _ _ _ q2230 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2232
               have q2234 := Oom.fuse_left _ _ _ _ _ _ q2224 q667 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q2235 := Oom.fuse_cancel _ _ _ _ _ _ q2234 q665 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q2236 := Oom.fuse_both _ _ _ _ _ _ q2235 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q2237 := Oom.fuse_neg _ _ _ _ _ _ q2236 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2233
               have q2238 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q665 (Oom.dot (Int.ofNat 1) q667 Oom.dotZ)))) _ (Oom.Laws.V_le _ _ (Oom.eq_le _ _ (dH_eq c))) q2237
               have q2239 := Oom.fuse_cancel _ _ _ _ _ _ q2228 q665 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q2240 := Oom.fuse_both _ _ _ _ _ _ q2239 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q2241 := Oom.fuse_pos _ _ _ _ _ _ q2240 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2238)
               have q2242 := Oom.fuse_left _ _ _ _ _ _ q2224 q665 (Int.ofNat 1) (Int.ofNat 1) rfl
               have q2243 := Oom.fuse_cancel _ _ _ _ _ _ q2242 q657 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q2244 := Oom.fuse_both _ _ _ _ _ _ q2243 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q2245 := Oom.fuse_neg _ _ _ _ _ _ q2244 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2241
               have q2246 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q657 (Oom.dot (Int.ofNat 1) q665 Oom.dotZ)))) _ (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dH))) q2245
               have q2247 := Oom.fuse_cancel _ _ _ _ _ _ q2228 q657 (Int.ofNat 1) (Int.negSucc 0) rfl
               have q2248 := Oom.fuse_both _ _ _ _ _ _ q2247 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
               have q2249 := Oom.fuse_pos _ _ _ _ _ _ q2248 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2246)
               have q2250 := Oom.fuse_neg _ _ _ _ _ _ q2227 rfl rfl rfl false false q2249
               have q2251 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q309 (Oom.dot (Int.ofNat 1) q657 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (H_eq c))) q2250
               have q2252 := Oom.fuse_pos _ _ _ _ _ _ q1862 rfl rfl rfl true _ q2223 (Oom.FM.Forward.toHolds _ _ q2251)
               have q2253 := Oom.fuse_neg _ _ _ _ _ _ q1854 rfl rfl rfl false false q2252
               have q2254 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10) (Int.ofNat 1)
               have q2255 := Oom.fuse_right _ _ _ _ _ _ q2254 q16 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999) rfl
               have q2256 := Oom.fuse_cancel _ _ _ _ _ _ q2255 q18 (Int.negSucc 9) (Int.ofNat 1) rfl
               have q2257 := Oom.fuse_both _ _ _ _ _ _ q2256 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q2258 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000) (Int.ofNat 1)
               have q2259 := Oom.fuse_right _ _ _ _ _ _ q2258 q14 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999999999999999999) rfl
               have q2260 := Oom.fuse_cancel _ _ _ _ _ _ q2259 q16 (Int.negSucc 9999999999999999999) (Int.ofNat 1) rfl
               have q2261 := Oom.fuse_both _ _ _ _ _ _ q2260 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q2262 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000000000000000000) (Int.ofNat 1)
               have q2263 := Oom.fuse_right _ _ _ _ _ _ q2262 q69 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999999999999999999999999999999999999) rfl
               have q2264 := Oom.fuse_cancel _ _ _ _ _ _ q2263 q14 (Int.negSucc 9999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q2265 := Oom.fuse_both _ _ _ _ _ _ q2264 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q2266 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
               have q2267 := @Eq.refl ℤ (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
               have q2268 := Oom.fuse_right _ _ _ _ _ _ q2266 q75 (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                 (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q2267
               have q2269 := Oom.fuse_cancel _ _ _ _ _ _ q2268 q69 (Int.negSucc 9999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q2270 := Oom.fuse_both _ _ _ _ _ _ q2269 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
               have q2271 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                 (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
               have q2272 := Oom.fuse_cancel _ _ _ _ _ _ q2271 q75 (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q2273 := @Eq.refl ℤ (Int.negSucc 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
               have q2274 := Oom.fuse_both _ _ _ _ _ _ q2272 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q2273
               have q2275 := Oom.fuse_pos _ _ _ _ _ _ q2274 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q91
               have q2276 := Oom.fuse_pos _ _ _ _ _ _ q2270 rfl rfl rfl false _ q2275 q158
               have q2277 := Oom.fuse_pos _ _ _ _ _ _ q2265 rfl rfl rfl false _ q2276 q174
               have q2278 := Oom.fuse_pos _ _ _ _ _ _ q2261 rfl rfl rfl false _ q2277 q190
               have q2279 := Oom.fuse_pos _ _ _ _ _ _ q2257 rfl rfl rfl false _ q2278 q206
               have q2280 := Oom.fuse_right _ _ _ _ _ _ q28 q18 (Int.negSucc 9) (Int.negSucc 9) rfl
               have q2281 := Oom.fuse_cancel _ _ _ _ _ _ q2280 q309 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q2282 := Oom.fuse_both _ _ _ _ _ _ q2281 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
               have q2283 := Oom.fuse_pos _ _ _ _ _ _ q2282 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2279 q693
               have q2284 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1834 (Oom.dot (Int.negSucc 0) q22 (Oom.dot (Int.negSucc 0) q20 (Oom.dot (Int.ofNat 10) q18 q2194)))))) _ q2283
               have q2285 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1850 q2253 q2284)
               have q2286 := Oom.fuse_cancel _ _ _ _ _ _ q1830 q1834 (Int.negSucc 0) (Int.ofNat 1) rfl
               have q2287 := Oom.fuse_both _ _ _ _ _ _ q2286 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q2288 := Oom.fuse_pos _ _ _ _ _ _ q2287 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2285
               have q2289 := Oom.fuse_left _ _ _ _ _ _ q1822 q1834 (Int.negSucc 0) (Int.negSucc 0) rfl
               have q2290 := Oom.fuse_cancel _ _ _ _ _ _ q2289 q1815 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
               have q2291 := Oom.fuse_both _ _ _ _ _ _ q2290 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
               have q2292 := Oom.fuse_neg _ _ _ _ _ _ q2291 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2288
               have q2293 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1836 q2292)
               have q2294 := Oom.fuse_pos _ _ _ _ _ _ q1832 rfl rfl rfl true _ Oom.miss_zero q2293
               have q2295 := Oom.fuse_neg _ _ _ _ _ _ q1825 rfl rfl rfl true true q2294
               have q2298 := fun (q1 : Nat.lt q2 q6) => have q1817 := (fun (q1814 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q8 (Oom.dot (Int.negSucc 0) q1815 Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q1)
                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q1815 q8 _ _ rfl) q1814) :); have q2296 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1817 q2295) :);
                 have q2297 := (Oom.fuse_pos _ _ _ _ _ _ q1798 rfl rfl rfl false _ q1813 q2296 :); (Oom.FM.Forward.lift2 _ _ _ q12 q1750 q1791 q2297 :)
               exact Nat.le_of_not_gt q2298)
  obtain ⟨q, b, hq, hb⟩ := clauses (x := feed u e)
    (y := fun p s => send (f s) p) cost (.refl V)
  let inp (i : Feed c R G) : V := .inr (.inl i)
  let atR : R ↪ V := ⟨fun r => inp (.inl r), by intro _ _ h; cases h; rfl⟩
  let coord : V → Fin c.dH
    | .inr (.inl (.inr (.inl i))) => i
    | _ => ⟨0, by (set_option backward.isDefEq.respectTransparency false in
                   have qq5 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                   have qq6 := Oom.fuse_left _ _ _ _ _ _ qq5 (Oom.L c.dH) (Int.negSucc 0) (Int.negSucc 0) rfl
                   have qq7 := Oom.fuse_cancel _ _ _ _ _ _ qq6 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                   have qq8 := Oom.fuse_both _ _ _ _ _ _ qq7 Oom.dotU (Int.ofNat 0) (Int.negSucc 2000000000000000000000000000000000000000000000000000000000000000000000002)
                     (Int.ofNat 2000000000000000000000000000000000000000000000000000000000000000000000003) rfl
                   let qq10 := Oom.L (10 * c.dJ)
                   have qq12 := fun (qq9 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.dH) (Oom.dot (Int.negSucc 0) qq10 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (dH_eq c)))
                     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ qq10 _ _ _ rfl) qq9)
                   let qq14 := Oom.L c.dJ
                   have qq18 := fun (qq13 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) qq10 (Oom.dot (Int.negSucc 0) qq14 (Oom.dot (Int.negSucc 0) (Oom.L 10) Oom.dotZ))))) (qq15 : Oom.Miss false (Oom.dot
                     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 10) Oom.dotZ))) (qq16 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) qq14 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl
                     (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ qq10 _ _ _ (@Oom.Order.step _ _ _ qq14 _ _ rfl) rfl) qq13) qq15 qq16
                   have qq19 := Oom.fuse_left _ _ _ _ _ _ qq5 (Oom.L 10) (Int.negSucc 0) (Int.negSucc 0) rfl
                   have qq20 := Oom.fuse_left _ _ _ _ _ _ qq19 qq14 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have qq21 := Oom.fuse_cancel _ _ _ _ _ _ qq20 qq10 (Int.ofNat 1) (Int.ofNat 1) rfl
                   have qq22 := @Eq.refl ℤ (Int.ofNat 2000000000000000000000000000000000000000000000000000000000000000000000003)
                   have qq23 := Oom.fuse_both _ _ _ _ _ _ qq21 Oom.dotU (Int.ofNat 0) (Int.negSucc 2000000000000000000000000000000000000000000000000000000000000000000000002)
                     (Int.ofNat 2000000000000000000000000000000000000000000000000000000000000000000000003) qq22
                   have qq24 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                   have qq25 := Oom.fuse_left _ _ _ _ _ _ qq24 (Oom.L 10) (Int.negSucc 0) (Int.negSucc 0) rfl
                   have qq26 := Oom.fuse_cancel _ _ _ _ _ _ qq25 qq14 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have qq27 := Oom.fuse_both _ _ _ _ _ _ qq26 Oom.dotU (Int.ofNat 2000000000000000000000000000000000000000000000000000000000000000000000003)
                     (Int.negSucc 1999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 3) rfl
                   let qq29 := Oom.L (c.S ^ 2)
                   have qq31 := fun (qq28 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) qq14 (Oom.dot (Int.negSucc 0) qq29 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (dJ_eq c)))
                     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ qq29 qq14 _ _ rfl) qq28)
                   have qq32 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.S ^ 2)) _ (@Eq.refl ℕ 2) (@Eq.refl Bool true)
                   have qq33 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2)
                   have qq34 := Oom.fuse_left _ _ _ _ _ _ qq33 (Oom.L c.S) (Int.negSucc 1) (Int.negSucc 0) rfl
                   have qq35 := Oom.fuse_cancel _ _ _ _ _ _ qq34 qq29 (Int.ofNat 1) (Int.ofNat 1) rfl
                   have qq36 := Oom.fuse_both _ _ _ _ _ _ qq35 Oom.dotU (Int.ofNat 0) (Int.negSucc 1999999999999999999999999999999999999999999999999999999999999999999999999)
                     (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) rfl
                   let qq38 := Oom.L (2 ^ c.dS)
                   have qq40 := fun (qq37 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.S) (Oom.dot (Int.negSucc 0) qq38 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (S_eq c)))
                     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ qq38 _ _ _ rfl) qq37)
                   let qq42 := Oom.V (shield 1000000000000000000 * c.R)
                   have qq44 := fun (qq41 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) qq42 Oom.dotZ)))) => Oom.Laws.V_le _ _ (dS_lower c) (@Oom.Order.restore _ _ _ _
                     (@Oom.Order.step _ _ qq42 _ _ _ rfl) qq41)
                   have qq45 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                   have qq46 := Oom.fuse_left _ _ _ _ _ _ qq45 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                   have qq47 := Oom.fuse_cancel _ _ _ _ _ _ qq46 qq42 (Int.ofNat 1) (Int.ofNat 1) rfl
                   have qq48 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                   have qq49 := Oom.fuse_both _ _ _ _ _ _ qq47 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                     (Int.ofNat 1000000000000000000000000000000000000000000000000000000) qq48
                   let qq51 := Oom.V (shield 1000000000000000000 * c.R0)
                   have qq53 := fun (qq50 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) qq51 Oom.dotZ)))) => Oom.Laws.V_le _ _ (R_lower c) (@Oom.Order.restore _ _ _ _
                     (@Oom.Order.step _ _ qq51 _ _ _ rfl) qq50)
                   have qq54 := Oom.fuse_cancel _ _ _ _ _ _ qq24 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                   have qq55 := Oom.fuse_both _ _ _ _ _ _ qq54 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                   let qq57 := Oom.V (shield 1000000000000000000 * c.M)
                   have qq59 := fun (qq56 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) qq57 Oom.dotZ)))) => Oom.Laws.V_le _ _ (R0_lower c) (@Oom.Order.restore _ _ _ _
                     (@Oom.Order.step _ _ qq57 _ _ _ rfl) qq56)
                   have qq60 := Oom.fuse_cancel _ _ _ _ _ _ qq24 (Oom.V c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
                   have qq61 := Oom.fuse_both _ _ _ _ _ _ qq60 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                   have qq64 := fun (qq62 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.M) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (M_lower c)
                     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) qq62)
                   have qq65 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                   have qq66 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right qq65)
                   have qq67 := Oom.fuse_cancel _ _ _ _ _ _ qq24 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                   have qq68 := Oom.fuse_both _ _ _ _ _ _ qq67 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                   have qq69 := Oom.fuse_pos _ _ _ _ _ _ qq68 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero qq66
                   have qq70 := Oom.fuse_left _ _ _ _ _ _ qq5 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                   have qq71 := Oom.fuse_cancel _ _ _ _ _ _ qq70 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                   have qq72 := Oom.fuse_both _ _ _ _ _ _ qq71 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
                   have qq73 := Oom.fuse_neg _ _ _ _ _ _ qq72 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq69
                   have qq74 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ qq64 qq73)
                   have qq75 := Oom.fuse_pos _ _ _ _ _ _ qq61 rfl rfl rfl true _ Oom.miss_zero qq74
                   have qq76 := Oom.fuse_left _ _ _ _ _ _ qq45 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                   have qq77 := Oom.fuse_cancel _ _ _ _ _ _ qq76 qq57 (Int.ofNat 1) (Int.ofNat 1) rfl
                   have qq78 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000)
                   have qq79 := Oom.fuse_both _ _ _ _ _ _ qq77 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) qq78
                   have qq80 := Oom.fuse_neg _ _ _ _ _ _ qq79 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq75
                   have qq81 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) qq57 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.M) Oom.dotZ)))) _
                     (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) qq80
                   have qq82 := Oom.fuse_cancel _ _ _ _ _ _ qq24 qq57 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have qq83 := Oom.fuse_both _ _ _ _ _ _ qq82 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                   have qq84 := Oom.fuse_pos _ _ _ _ _ _ qq83 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ qq81)
                   have qq85 := Oom.fuse_left _ _ _ _ _ _ qq5 qq57 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have qq86 := Oom.fuse_cancel _ _ _ _ _ _ qq85 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) rfl
                   have qq87 := Oom.fuse_both _ _ _ _ _ _ qq86 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) qq78
                   have qq88 := Oom.fuse_neg _ _ _ _ _ _ qq87 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq84
                   have qq89 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ qq59 qq88)
                   have qq90 := Oom.fuse_pos _ _ _ _ _ _ qq55 rfl rfl rfl true _ Oom.miss_zero qq89
                   have qq91 := Oom.fuse_left _ _ _ _ _ _ qq45 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                   have qq92 := Oom.fuse_cancel _ _ _ _ _ _ qq91 qq51 (Int.ofNat 1) (Int.ofNat 1) rfl
                   have qq93 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                   have qq94 := Oom.fuse_both _ _ _ _ _ _ qq92 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) qq93
                   have qq95 := Oom.fuse_neg _ _ _ _ _ _ qq94 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq90
                   have qq96 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) qq51 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R0) Oom.dotZ)))) _
                     (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) qq95
                   have qq97 := Oom.fuse_cancel _ _ _ _ _ _ qq24 qq51 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have qq98 := Oom.fuse_both _ _ _ _ _ _ qq97 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                   have qq99 := Oom.fuse_pos _ _ _ _ _ _ qq98 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ qq96)
                   have qq100 := Oom.fuse_left _ _ _ _ _ _ qq5 qq51 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have qq101 := Oom.fuse_cancel _ _ _ _ _ _ qq100 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) rfl
                   have qq102 := Oom.fuse_both _ _ _ _ _ _ qq101 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) qq93
                   have qq103 := Oom.fuse_neg _ _ _ _ _ _ qq102 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq99
                   have qq104 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ qq53 qq103)
                   have qq105 := Oom.fuse_cancel _ _ _ _ _ _ qq24 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
                   have qq106 := Oom.fuse_both _ _ _ _ _ _ qq105 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                   have qq107 := Oom.fuse_pos _ _ _ _ _ _ qq106 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero qq104
                   have qq108 := Oom.fuse_neg _ _ _ _ _ _ qq49 rfl rfl rfl false false qq107
                   have qq109 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) qq42 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R) Oom.dotZ)))) _
                     (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) qq108
                   have qq110 := Oom.fuse_cancel _ _ _ _ _ _ qq24 qq42 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have qq111 := Oom.fuse_both _ _ _ _ _ _ qq110 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                   have qq112 := Oom.fuse_pos _ _ _ _ _ _ qq111 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ qq109)
                   have qq113 := Oom.fuse_left _ _ _ _ _ _ qq5 qq42 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have qq114 := Oom.fuse_cancel _ _ _ _ _ _ qq113 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) rfl
                   have qq115 := Oom.fuse_both _ _ _ _ _ _ qq114 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                     (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) qq48
                   have qq116 := Oom.fuse_neg _ _ _ _ _ _ qq115 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq112
                   have qq117 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ qq44 qq116)
                   have qq118 := Oom.fuse_cancel _ _ _ _ _ _ qq24 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                   have qq119 := Oom.fuse_both _ _ _ _ _ _ qq118 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                   have qq120 := Oom.fuse_pos _ _ _ _ _ _ qq119 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero qq117
                   have qq121 := Oom.fuse_left _ _ _ _ _ _ qq5 (Oom.V c.dS) (Int.negSucc 0) (Int.negSucc 0) rfl
                   have qq122 := Oom.fuse_cancel _ _ _ _ _ _ qq121 qq38 (Int.ofNat 1) (Int.ofNat 1) rfl
                   have qq123 := Oom.fuse_both _ _ _ _ _ _ qq122 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                     (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) rfl
                   have qq124 := Oom.fuse_neg _ _ _ _ _ _ qq123 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq120
                   have qq125 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) qq38 (Oom.dot (Int.negSucc 0) (Oom.V c.dS) Oom.dotZ)))) _ (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dS))) qq124
                   have qq126 := Oom.fuse_cancel _ _ _ _ _ _ qq24 qq38 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have qq127 := Oom.fuse_both _ _ _ _ _ _ qq126 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                   have qq128 := Oom.fuse_pos _ _ _ _ _ _ qq127 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ qq125)
                   have qq129 := Oom.fuse_left _ _ _ _ _ _ qq5 qq38 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have qq130 := Oom.fuse_cancel _ _ _ _ _ _ qq129 (Oom.L c.S) (Int.ofNat 1) (Int.ofNat 1) rfl
                   have qq131 := Oom.fuse_both _ _ _ _ _ _ qq130 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                     (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) qq48
                   have qq132 := Oom.fuse_neg _ _ _ _ _ _ qq131 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq128
                   have qq133 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ qq40 qq132)
                   have qq134 := Oom.fuse_cancel _ _ _ _ _ _ qq24 (Oom.L c.S) (Int.negSucc 0) (Int.ofNat 1) rfl
                   have qq135 := Oom.fuse_both _ _ _ _ _ _ qq134 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                   have qq136 := Oom.fuse_pos _ _ _ _ _ _ qq135 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero qq133
                   have qq137 := Oom.fuse_neg _ _ _ _ _ _ qq36 rfl rfl rfl false false qq136
                   have qq138 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) qq29 (Oom.dot (Int.negSucc 1) (Oom.L c.S) Oom.dotZ)))) _ qq32 qq137
                   have qq139 := Oom.fuse_cancel _ _ _ _ _ _ qq24 qq29 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have qq140 := Oom.fuse_both _ _ _ _ _ _ qq139 Oom.dotU (Int.ofNat 2000000000000000000000000000000000000000000000000000000000000000000000000)
                     (Int.negSucc 1999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                   have qq141 := Oom.fuse_pos _ _ _ _ _ _ qq140 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ qq138)
                   have qq142 := Oom.fuse_left _ _ _ _ _ _ qq5 qq29 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have qq143 := Oom.fuse_cancel _ _ _ _ _ _ qq142 qq14 (Int.ofNat 1) (Int.ofNat 1) rfl
                   have qq144 := @Eq.refl ℤ (Int.ofNat 2000000000000000000000000000000000000000000000000000000000000000000000000)
                   have qq145 := Oom.fuse_both _ _ _ _ _ _ qq143 Oom.dotU (Int.ofNat 0) (Int.negSucc 1999999999999999999999999999999999999999999999999999999999999999999999999)
                     (Int.ofNat 2000000000000000000000000000000000000000000000000000000000000000000000000) qq144
                   have qq146 := Oom.fuse_neg _ _ _ _ _ _ qq145 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq141
                   have qq147 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ qq31 qq146)
                   have qq148 := Oom.fuse_pos _ _ _ _ _ _ qq27 rfl rfl rfl true _ (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ qq24 _ _ _ rfl) _ _ _ _ rfl) rfl rfl rfl _ _ Oom.miss_zero
                     (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 10 rfl 3 rfl))) qq147
                   have qq149 := Oom.fuse_neg _ _ _ _ _ _ qq23 rfl rfl rfl false false qq148
                   have qq150 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 4)
                   have qq151 := Oom.fuse_cancel _ _ _ _ _ _ qq150 (Oom.L 10) (Int.negSucc 0) (Int.ofNat 1) rfl
                   have qq152 := Oom.fuse_both _ _ _ _ _ _ qq151 Oom.dotU (Int.negSucc 0) (Int.negSucc 2) (Int.negSucc 0) rfl
                   have qq153 := Oom.fuse_pos _ _ _ _ _ _ qq152 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 10 rfl 3 (@Eq.refl Bool true)))
                   let qq154 := Oom.dot (Int.negSucc 2000000000000000000000000000000000000000000000000000000000000000000000002) Oom.dotU (Oom.dot (Int.ofNat 1) qq10 Oom.dotZ)
                   have qq155 := Oom.FM.Forward.constImp (Oom.Miss false qq154) _ qq153
                   have qq156 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2000000000000000000000000000000000000000000000000000000000000000000000001)
                   have qq157 := Oom.fuse_cancel _ _ _ _ _ _ qq156 qq14 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have qq158 := @Eq.refl ℤ (Int.negSucc 2000000000000000000000000000000000000000000000000000000000000000000000000)
                   have qq159 := Oom.fuse_both _ _ _ _ _ _ qq157 Oom.dotU (Int.negSucc 0) (Int.negSucc 1999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) qq158
                   have qq160 := Oom.fuse_pos _ _ _ _ _ _ qq159 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) qq147
                   have qq161 := Oom.FM.Forward.constImp (Oom.Miss false qq154) _ qq160
                   have qq162 := Oom.FM.Forward.lift3 _ _ _ _ qq18 qq149 qq155 qq161
                   have qq163 := Oom.fuse_cancel _ _ _ _ _ _ qq24 qq10 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have qq164 := Oom.fuse_both _ _ _ _ _ _ qq163 Oom.dotU (Int.ofNat 2000000000000000000000000000000000000000000000000000000000000000000000003)
                     (Int.negSucc 2000000000000000000000000000000000000000000000000000000000000000000000002) (Int.ofNat 0) rfl
                   have qq165 := Oom.fuse_pos _ _ _ _ _ _ qq164 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ qq162)
                   have qq166 := Oom.fuse_left _ _ _ _ _ _ qq5 qq10 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have qq167 := Oom.fuse_cancel _ _ _ _ _ _ qq166 (Oom.L c.dH) (Int.ofNat 1) (Int.ofNat 1) rfl
                   have qq168 := Oom.fuse_both _ _ _ _ _ _ qq167 Oom.dotU (Int.ofNat 0) (Int.negSucc 2000000000000000000000000000000000000000000000000000000000000000000000002)
                     (Int.ofNat 2000000000000000000000000000000000000000000000000000000000000000000000003) qq22
                   have qq169 := Oom.fuse_neg _ _ _ _ _ _ qq168 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq165
                   have qq170 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ qq12 qq169)
                   have qq171 := Oom.fuse_cancel _ _ _ _ _ _ qq24 (Oom.L c.dH) (Int.negSucc 0) (Int.ofNat 1) rfl
                   have qq172 := Oom.fuse_both _ _ _ _ _ _ qq171 Oom.dotU (Int.ofNat 2000000000000000000000000000000000000000000000000000000000000000000000003)
                     (Int.negSucc 2000000000000000000000000000000000000000000000000000000000000000000000002) (Int.ofNat 0) rfl
                   have qq173 := Oom.fuse_pos _ _ _ _ _ _ qq172 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero qq170
                   have qq174 := Oom.fuse_neg _ _ _ _ _ _ qq8 rfl rfl rfl false false qq173
                   have qq176 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2000000000000000000000000000000000000000000000000000000000000000000000004)
                   have qq177 := Oom.fuse_cancel _ _ _ _ _ _ qq176 (Oom.L 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have qq178 := @Eq.refl ℤ (Int.negSucc 2000000000000000000000000000000000000000000000000000000000000000000000003)
                   have qq179 := Oom.fuse_both _ _ _ _ _ _ qq177 Oom.dotU (Int.negSucc 0) (Int.negSucc 2000000000000000000000000000000000000000000000000000000000000000000000002) (Int.negSucc 0) qq178
                   have qq181 := fun (qq1 : Nat.le c.dH 0) => have qq4 := (fun (qq2 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 0) (Oom.dot (Int.negSucc 0) (Oom.L c.dH) Oom.dotZ)))) =>
                     Oom.Laws.L_leRow _ _ qq1 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) qq2) :); have qq175 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ qq4 qq174) :);
                     have qq180 := (Oom.fuse_pos _ _ _ _ _ _ qq179 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) qq175 :); (Oom.Laws.L_zeroRow _ rfl qq180 :)
                   exact Nat.lt_of_not_ge qq181)⟩
  let flag : V → c.GraphIndex → Bool
    | .inr (.inl (.inr (.inr (.inl p)))) => fun j => send j p
    | _ => fun _ => false
  have gates (v) : Gates (flag v) (c.h ^ 2) := by unfold flag; split <;> (first
                                                                          | (suffices qqq0 : 0 ≤ c.h ^ 2 from (by
                                                                                set_option backward.isDefEq.respectTransparency false in
                                                                                rename_i qqi1
                                                                                have qq1 := @Cost.send_wire _ _ _ _ _ (fun s => s) (@Cost.own (GraphIndex c) Signed.instBus)
                                                                                exact Cost.le (Cost.eval qq1 qqi1) qqq0))
                                                                          | (suffices qqq0 : 0 ≤ c.h ^ 2 from (by
                                                                                set_option backward.isDefEq.respectTransparency false in
                                                                                have qq1 := @Cost.const (GraphIndex c) Bool instBusBool (Deck.own (GraphIndex c)) false
                                                                                exact Cost.le qq1 qqq0))) <;> (set_option backward.isDefEq.respectTransparency false in
                                                                                                               let qq3 := Oom.L (c.h ^ 2)
                                                                                                               have qq6 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                                                                               have qq7 := Oom.fuse_left _ _ _ _ _ _ qq6 qq3 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                                               have qq8 := Oom.fuse_cancel _ _ _ _ _ _ qq7 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                                               have qq9 := @Eq.refl ℤ (Int.ofNat 20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                                                               have qq10 := Oom.fuse_both _ _ _ _ _ _ qq8 Oom.dotU (Int.ofNat 0)
                                                                                                                 (Int.negSucc 19999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                                                                 (Int.ofNat 20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) qq9
                                                                                                               have qq11 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.h ^ 2)) _ (@Eq.refl ℕ 2) (@Eq.refl Bool true)
                                                                                                               have qq12 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2)
                                                                                                               have qq13 := Oom.fuse_left _ _ _ _ _ _ qq12 (Oom.L c.h) (Int.negSucc 1) (Int.negSucc 0) rfl
                                                                                                               have qq14 := Oom.fuse_cancel _ _ _ _ _ _ qq13 qq3 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                                               have qq15 := Oom.fuse_both _ _ _ _ _ _ qq14 Oom.dotU (Int.ofNat 0)
                                                                                                                 (Int.negSucc 19999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                                                                 (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) rfl
                                                                                                               let qq17 := Oom.L (c.p ^ shield 10000)
                                                                                                               have qq19 := fun (qq16 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.h) (Oom.dot
                                                                                                                 (Int.negSucc 0) qq17 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (h_eq c))) (@Oom.Order.restore _ _ _ _
                                                                                                                 (@Oom.Order.step _ _ qq17 _ _ _ rfl) qq16)
                                                                                                               have qq20 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.p ^ shield 10000)) _ (shield_eq 10000) (@Eq.refl Bool true)
                                                                                                               have qq21 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 10000)
                                                                                                               have qq22 := Oom.fuse_left _ _ _ _ _ _ qq21 (Oom.L c.p) (Int.negSucc 9999) (Int.negSucc 0) rfl
                                                                                                               have qq23 := Oom.fuse_cancel _ _ _ _ _ _ qq22 qq17 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                                               have qq24 := Oom.fuse_both _ _ _ _ _ _ qq23 Oom.dotU (Int.ofNat 0)
                                                                                                                 (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                                                                 (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) rfl
                                                                                                               let qq26 := Oom.L (2 ^ c.dp)
                                                                                                               have qq28 := fun (qq25 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.p) (Oom.dot
                                                                                                                 (Int.negSucc 0) qq26 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (p_eq c))) (@Oom.Order.restore _ _ _ _
                                                                                                                 (@Oom.Order.step _ _ qq26 _ _ _ rfl) qq25)
                                                                                                               let qq30 := Oom.V (shield 1000000000000000000 * c.S)
                                                                                                               have qq32 := fun (qq29 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dp) (Oom.dot
                                                                                                                 (Int.negSucc 0) qq30 Oom.dotZ)))) => Oom.Laws.V_le _ _ (dp_lower c) (@Oom.Order.restore _ _ _ _
                                                                                                                 (@Oom.Order.step _ _ qq30 _ _ _ rfl) qq29)
                                                                                                               have qq33 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                                                                                                               have qq34 := Oom.fuse_left _ _ _ _ _ _ qq33 (Oom.V c.S) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                                                                               have qq35 := Oom.fuse_cancel _ _ _ _ _ _ qq34 qq30 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                                               have qq36 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                                                               have qq37 := Oom.fuse_both _ _ _ _ _ _ qq35 Oom.dotU (Int.ofNat 0)
                                                                                                                 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                                                                 (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) qq36
                                                                                                               let qq39 := Oom.V (shield 1000000000000000000 * c.dS)
                                                                                                               have qq41 := fun (qq38 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.S) (Oom.dot
                                                                                                                 (Int.negSucc 0) qq39 Oom.dotZ)))) => Oom.Laws.V_le _ _ (S_lower c) (@Oom.Order.restore _ _ _ _
                                                                                                                 (@Oom.Order.step _ _ qq39 _ _ _ rfl) qq38)
                                                                                                               let qq43 := Oom.V (shield 1000000000000000000 * c.R)
                                                                                                               have qq45 := fun (qq42 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot
                                                                                                                 (Int.negSucc 0) qq43 Oom.dotZ)))) => Oom.Laws.V_le _ _ (dS_lower c) (@Oom.Order.restore _ _ _ _
                                                                                                                 (@Oom.Order.step _ _ qq43 _ _ _ rfl) qq42)
                                                                                                               let qq47 := Oom.V (shield 1000000000000000000 * c.R0)
                                                                                                               have qq49 := fun (qq46 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot
                                                                                                                 (Int.negSucc 0) qq47 Oom.dotZ)))) => Oom.Laws.V_le _ _ (R_lower c) (@Oom.Order.restore _ _ _ _
                                                                                                                 (@Oom.Order.step _ _ qq47 _ _ _ rfl) qq46)
                                                                                                               have qq50 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                                                                               have qq51 := Oom.fuse_cancel _ _ _ _ _ _ qq50 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                                               have qq52 := Oom.fuse_both _ _ _ _ _ _ qq51 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000)
                                                                                                                 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                                                                               let qq54 := Oom.V (shield 1000000000000000000 * c.M)
                                                                                                               have qq56 := fun (qq53 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot
                                                                                                                 (Int.negSucc 0) qq54 Oom.dotZ)))) => Oom.Laws.V_le _ _ (R0_lower c) (@Oom.Order.restore _ _ _ _
                                                                                                                 (@Oom.Order.step _ _ qq54 _ _ _ rfl) qq53)
                                                                                                               have qq57 := Oom.fuse_cancel _ _ _ _ _ _ qq50 (Oom.V c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                                               have qq58 := Oom.fuse_both _ _ _ _ _ _ qq57 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999)
                                                                                                                 (Int.ofNat 0) rfl
                                                                                                               have qq61 := fun (qq59 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.M) (Oom.dot
                                                                                                                 (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (M_lower c) (@Oom.Order.restore _ _ _ _
                                                                                                                 (@Oom.Order.step _ _ _ _ _ _ rfl) qq59)
                                                                                                               have qq62 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                                                                                                               have qq63 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V
                                                                                                                 (shield 1000000000000000000)) Oom.dotZ)) (And.right qq62)
                                                                                                               have qq64 := Oom.fuse_cancel _ _ _ _ _ _ qq50 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                                               have qq65 := Oom.fuse_both _ _ _ _ _ _ qq64 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999)
                                                                                                                 (Int.ofNat 0) rfl
                                                                                                               have qq66 := Oom.fuse_pos _ _ _ _ _ _ qq65 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                                                                                 (@Eq.refl Bool true) true _ Oom.miss_zero qq63
                                                                                                               have qq67 := Oom.fuse_left _ _ _ _ _ _ qq6 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                                               have qq68 := Oom.fuse_cancel _ _ _ _ _ _ qq67 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                                               have qq69 := Oom.fuse_both _ _ _ _ _ _ qq68 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999)
                                                                                                                 (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
                                                                                                               have qq70 := Oom.fuse_neg _ _ _ _ _ _ qq69 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq66
                                                                                                               have qq71 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ qq61 qq70)
                                                                                                               have qq72 := Oom.fuse_pos _ _ _ _ _ _ qq58 rfl rfl rfl true _ Oom.miss_zero qq71
                                                                                                               have qq73 := Oom.fuse_left _ _ _ _ _ _ qq33 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                                                                               have qq74 := Oom.fuse_cancel _ _ _ _ _ _ qq73 qq54 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                                               have qq75 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000)
                                                                                                               have qq76 := Oom.fuse_both _ _ _ _ _ _ qq74 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999)
                                                                                                                 (Int.ofNat 1000000000000000000) qq75
                                                                                                               have qq77 := Oom.fuse_neg _ _ _ _ _ _ qq76 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq72
                                                                                                               have qq78 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) qq54 (Oom.dot
                                                                                                                 (Int.negSucc 999999999999999999) (Oom.V c.M) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
                                                                                                                 (@shield_eq _)) qq77
                                                                                                               have qq79 := Oom.fuse_cancel _ _ _ _ _ _ qq50 qq54 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                                               have qq80 := Oom.fuse_both _ _ _ _ _ _ qq79 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000)
                                                                                                                 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                                                                               have qq81 := Oom.fuse_pos _ _ _ _ _ _ qq80 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero
                                                                                                                 (Oom.FM.Forward.toHolds _ _ qq78)
                                                                                                               have qq82 := Oom.fuse_left _ _ _ _ _ _ qq6 qq54 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                                               have qq83 := Oom.fuse_cancel _ _ _ _ _ _ qq82 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                                               have qq84 := Oom.fuse_both _ _ _ _ _ _ qq83 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999)
                                                                                                                 (Int.ofNat 1000000000000000000000000000000000000) qq75
                                                                                                               have qq85 := Oom.fuse_neg _ _ _ _ _ _ qq84 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq81
                                                                                                               have qq86 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ qq56 qq85)
                                                                                                               have qq87 := Oom.fuse_pos _ _ _ _ _ _ qq52 rfl rfl rfl true _ Oom.miss_zero qq86
                                                                                                               have qq88 := Oom.fuse_left _ _ _ _ _ _ qq33 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                                                                               have qq89 := Oom.fuse_cancel _ _ _ _ _ _ qq88 qq47 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                                               have qq90 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                                                                               have qq91 := Oom.fuse_both _ _ _ _ _ _ qq89 Oom.dotU (Int.ofNat 0)
                                                                                                                 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) qq90
                                                                                                               have qq92 := Oom.fuse_neg _ _ _ _ _ _ qq91 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq87
                                                                                                               have qq93 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) qq47 (Oom.dot
                                                                                                                 (Int.negSucc 999999999999999999) (Oom.V c.R0) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
                                                                                                                 (@shield_eq _)) qq92
                                                                                                               have qq94 := Oom.fuse_cancel _ _ _ _ _ _ qq50 qq47 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                                               have qq95 := Oom.fuse_both _ _ _ _ _ _ qq94 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                                                                                 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                                                                               have qq96 := Oom.fuse_pos _ _ _ _ _ _ qq95 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero
                                                                                                                 (Oom.FM.Forward.toHolds _ _ qq93)
                                                                                                               have qq97 := Oom.fuse_left _ _ _ _ _ _ qq6 qq47 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                                               have qq98 := Oom.fuse_cancel _ _ _ _ _ _ qq97 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                                               have qq99 := Oom.fuse_both _ _ _ _ _ _ qq98 Oom.dotU (Int.ofNat 0)
                                                                                                                 (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                                                                                 (Int.ofNat 1000000000000000000000000000000000000000000000000000000) qq90
                                                                                                               have qq100 := Oom.fuse_neg _ _ _ _ _ _ qq99 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq96
                                                                                                               have qq101 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ qq49 qq100)
                                                                                                               have qq102 := Oom.fuse_cancel _ _ _ _ _ _ qq50 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                                               have qq103 := Oom.fuse_both _ _ _ _ _ _ qq102 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                                                                                 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                                                                               have qq104 := Oom.fuse_pos _ _ _ _ _ _ qq103 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                                                                                 (@Eq.refl Bool true) true _ Oom.miss_zero qq101
                                                                                                               have qq105 := Oom.fuse_left _ _ _ _ _ _ qq33 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                                                                               have qq106 := Oom.fuse_cancel _ _ _ _ _ _ qq105 qq43 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                                               have qq107 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                                                               have qq108 := Oom.fuse_both _ _ _ _ _ _ qq106 Oom.dotU (Int.ofNat 0)
                                                                                                                 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                                                                 (Int.ofNat 1000000000000000000000000000000000000000000000000000000) qq107
                                                                                                               have qq109 := Oom.fuse_neg _ _ _ _ _ _ qq108 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq104
                                                                                                               have qq110 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) qq43 (Oom.dot
                                                                                                                 (Int.negSucc 999999999999999999) (Oom.V c.R) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
                                                                                                                 (@shield_eq _)) qq109
                                                                                                               have qq111 := Oom.fuse_cancel _ _ _ _ _ _ qq50 qq43 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                                               have qq112 := Oom.fuse_both _ _ _ _ _ _ qq111 Oom.dotU
                                                                                                                 (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                                                                 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                                                                               have qq113 := Oom.fuse_pos _ _ _ _ _ _ qq112 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero
                                                                                                                 (Oom.FM.Forward.toHolds _ _ qq110)
                                                                                                               have qq114 := Oom.fuse_left _ _ _ _ _ _ qq6 qq43 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                                               have qq115 := Oom.fuse_cancel _ _ _ _ _ _ qq114 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                                               have qq116 := Oom.fuse_both _ _ _ _ _ _ qq115 Oom.dotU (Int.ofNat 0)
                                                                                                                 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                                                                 (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) qq107
                                                                                                               have qq117 := Oom.fuse_neg _ _ _ _ _ _ qq116 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq113
                                                                                                               have qq118 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ qq45 qq117)
                                                                                                               have qq119 := Oom.fuse_cancel _ _ _ _ _ _ qq50 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                                               have qq120 := Oom.fuse_both _ _ _ _ _ _ qq119 Oom.dotU
                                                                                                                 (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                                                                 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                                                                               have qq121 := Oom.fuse_pos _ _ _ _ _ _ qq120 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                                                                                 (@Eq.refl Bool true) true _ Oom.miss_zero qq118
                                                                                                               have qq122 := Oom.fuse_left _ _ _ _ _ _ qq33 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                                                                               have qq123 := Oom.fuse_cancel _ _ _ _ _ _ qq122 qq39 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                                               have qq124 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                                                               have qq125 := Oom.fuse_both _ _ _ _ _ _ qq123 Oom.dotU (Int.ofNat 0)
                                                                                                                 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                                                                 (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) qq124
                                                                                                               have qq126 := Oom.fuse_neg _ _ _ _ _ _ qq125 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq121
                                                                                                               have qq127 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) qq39 (Oom.dot
                                                                                                                 (Int.negSucc 999999999999999999) (Oom.V c.dS) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
                                                                                                                 (@shield_eq _)) qq126
                                                                                                               have qq128 := Oom.fuse_cancel _ _ _ _ _ _ qq50 qq39 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                                               have qq129 := Oom.fuse_both _ _ _ _ _ _ qq128 Oom.dotU
                                                                                                                 (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                                                                 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                                                                               have qq130 := Oom.fuse_pos _ _ _ _ _ _ qq129 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero
                                                                                                                 (Oom.FM.Forward.toHolds _ _ qq127)
                                                                                                               have qq131 := Oom.fuse_left _ _ _ _ _ _ qq6 qq39 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                                               have qq132 := Oom.fuse_cancel _ _ _ _ _ _ qq131 (Oom.V c.S) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                                               have qq133 := Oom.fuse_both _ _ _ _ _ _ qq132 Oom.dotU (Int.ofNat 0)
                                                                                                                 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                                                                 (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) qq124
                                                                                                               have qq134 := Oom.fuse_neg _ _ _ _ _ _ qq133 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq130
                                                                                                               have qq135 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ qq41 qq134)
                                                                                                               have qq136 := Oom.fuse_cancel _ _ _ _ _ _ qq50 (Oom.V c.S) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                                               have qq137 := Oom.fuse_both _ _ _ _ _ _ qq136 Oom.dotU
                                                                                                                 (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                                                                 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                                                                               have qq138 := Oom.fuse_pos _ _ _ _ _ _ qq137 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                                                                                 (@Eq.refl Bool true) true _ Oom.miss_zero qq135
                                                                                                               have qq139 := Oom.fuse_neg _ _ _ _ _ _ qq37 rfl rfl rfl false false qq138
                                                                                                               have qq140 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) qq30 (Oom.dot
                                                                                                                 (Int.negSucc 999999999999999999) (Oom.V c.S) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
                                                                                                                 (@shield_eq _)) qq139
                                                                                                               have qq141 := Oom.fuse_cancel _ _ _ _ _ _ qq50 qq30 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                                               have qq142 := Oom.fuse_both _ _ _ _ _ _ qq141 Oom.dotU
                                                                                                                 (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                                                                 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                                                                 (Int.ofNat 0) rfl
                                                                                                               have qq143 := Oom.fuse_pos _ _ _ _ _ _ qq142 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero
                                                                                                                 (Oom.FM.Forward.toHolds _ _ qq140)
                                                                                                               have qq144 := Oom.fuse_left _ _ _ _ _ _ qq6 qq30 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                                               have qq145 := Oom.fuse_cancel _ _ _ _ _ _ qq144 (Oom.V c.dp) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                                               have qq146 := Oom.fuse_both _ _ _ _ _ _ qq145 Oom.dotU (Int.ofNat 0)
                                                                                                                 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                                                                 (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) qq36
                                                                                                               have qq147 := Oom.fuse_neg _ _ _ _ _ _ qq146 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq143
                                                                                                               have qq148 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ qq32 qq147)
                                                                                                               have qq149 := Oom.fuse_cancel _ _ _ _ _ _ qq50 (Oom.V c.dp) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                                               have qq150 := Oom.fuse_both _ _ _ _ _ _ qq149 Oom.dotU
                                                                                                                 (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                                                                 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                                                                 (Int.ofNat 0) rfl
                                                                                                               have qq151 := Oom.fuse_pos _ _ _ _ _ _ qq150 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                                                                                 (@Eq.refl Bool true) true _ Oom.miss_zero qq148
                                                                                                               have qq152 := Oom.fuse_left _ _ _ _ _ _ qq6 (Oom.V c.dp) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                                               have qq153 := Oom.fuse_cancel _ _ _ _ _ _ qq152 qq26 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                                               have qq154 := Oom.fuse_both _ _ _ _ _ _ qq153 Oom.dotU (Int.ofNat 0)
                                                                                                                 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                                                                 (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) rfl
                                                                                                               have qq155 := Oom.fuse_neg _ _ _ _ _ _ qq154 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq151
                                                                                                               have qq156 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) qq26 (Oom.dot
                                                                                                                 (Int.negSucc 0) (Oom.V c.dp) Oom.dotZ)))) _ (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dp))) qq155
                                                                                                               have qq157 := Oom.fuse_cancel _ _ _ _ _ _ qq50 qq26 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                                               have qq158 := Oom.fuse_both _ _ _ _ _ _ qq157 Oom.dotU
                                                                                                                 (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                                                                 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                                                                 (Int.ofNat 0) rfl
                                                                                                               have qq159 := Oom.fuse_pos _ _ _ _ _ _ qq158 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero
                                                                                                                 (Oom.FM.Forward.toHolds _ _ qq156)
                                                                                                               have qq160 := Oom.fuse_left _ _ _ _ _ _ qq6 qq26 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                                               have qq161 := Oom.fuse_cancel _ _ _ _ _ _ qq160 (Oom.L c.p) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                                               have qq162 := Oom.fuse_both _ _ _ _ _ _ qq161 Oom.dotU (Int.ofNat 0)
                                                                                                                 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                                                                 (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) qq36
                                                                                                               have qq163 := Oom.fuse_neg _ _ _ _ _ _ qq162 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq159
                                                                                                               have qq164 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ qq28 qq163)
                                                                                                               have qq165 := Oom.fuse_cancel _ _ _ _ _ _ qq50 (Oom.L c.p) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                                               have qq166 := Oom.fuse_both _ _ _ _ _ _ qq165 Oom.dotU
                                                                                                                 (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                                                                 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                                                                 (Int.ofNat 0) rfl
                                                                                                               have qq167 := Oom.fuse_pos _ _ _ _ _ _ qq166 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                                                                                 (@Eq.refl Bool true) true _ Oom.miss_zero qq164
                                                                                                               have qq168 := Oom.fuse_neg _ _ _ _ _ _ qq24 rfl rfl rfl false false qq167
                                                                                                               have qq169 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) qq17 (Oom.dot
                                                                                                                 (Int.negSucc 9999) (Oom.L c.p) Oom.dotZ)))) _ qq20 qq168
                                                                                                               have qq170 := Oom.fuse_cancel _ _ _ _ _ _ qq50 qq17 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                                               have qq171 := Oom.fuse_both _ _ _ _ _ _ qq170 Oom.dotU
                                                                                                                 (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                                                                 (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                                                                 (Int.ofNat 0) rfl
                                                                                                               have qq172 := Oom.fuse_pos _ _ _ _ _ _ qq171 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero
                                                                                                                 (Oom.FM.Forward.toHolds _ _ qq169)
                                                                                                               have qq173 := Oom.fuse_left _ _ _ _ _ _ qq6 qq17 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                                               have qq174 := Oom.fuse_cancel _ _ _ _ _ _ qq173 (Oom.L c.h) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                                               have qq175 := @Eq.refl ℤ (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                                                               have qq176 := Oom.fuse_both _ _ _ _ _ _ qq174 Oom.dotU (Int.ofNat 0)
                                                                                                                 (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                                                                 (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) qq175
                                                                                                               have qq177 := Oom.fuse_neg _ _ _ _ _ _ qq176 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq172
                                                                                                               have qq178 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ qq19 qq177)
                                                                                                               have qq179 := Oom.fuse_cancel _ _ _ _ _ _ qq50 (Oom.L c.h) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                                               have qq180 := Oom.fuse_both _ _ _ _ _ _ qq179 Oom.dotU
                                                                                                                 (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                                                                 (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                                                                 (Int.ofNat 0) rfl
                                                                                                               have qq181 := Oom.fuse_pos _ _ _ _ _ _ qq180 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                                                                                 (@Eq.refl Bool true) true _ Oom.miss_zero qq178
                                                                                                               have qq182 := Oom.fuse_neg _ _ _ _ _ _ qq15 rfl rfl rfl false false qq181
                                                                                                               have qq183 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) qq3 (Oom.dot
                                                                                                                 (Int.negSucc 1) (Oom.L c.h) Oom.dotZ)))) _ qq11 qq182
                                                                                                               have qq184 := Oom.fuse_cancel _ _ _ _ _ _ qq50 qq3 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                                               have qq185 := Oom.fuse_both _ _ _ _ _ _ qq184 Oom.dotU
                                                                                                                 (Int.ofNat 20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                                                                 (Int.negSucc 19999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                                                                 (Int.ofNat 0) rfl
                                                                                                               have qq186 := Oom.fuse_pos _ _ _ _ _ _ qq185 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero
                                                                                                                 (Oom.FM.Forward.toHolds _ _ qq183)
                                                                                                               have qq187 := Oom.fuse_neg _ _ _ _ _ _ qq10 rfl rfl rfl true true qq186
                                                                                                               have qq189 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1)
                                                                                                                 (Int.ofNat 20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                                                                               have qq190 := Oom.fuse_cancel _ _ _ _ _ _ qq189 (Oom.L 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                                               have qq191 := @Eq.refl ℤ (Int.negSucc 20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                                                               have qq192 := Oom.fuse_both _ _ _ _ _ _ qq190 Oom.dotU (Int.negSucc 0)
                                                                                                                 (Int.negSucc 19999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                                                                 (Int.negSucc 0) qq191
                                                                                                               have qq194 := fun (qq1 : Nat.lt (c.h ^ 2) 0) => have qq5 := (fun (qq2 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                                                                                                                 (Int.ofNat 1) (Oom.L 0) (Oom.dot (Int.negSucc 0) qq3 Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ qq1)
                                                                                                                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ qq3 _ _ _ rfl) qq2) :); have qq188 := (Oom.FM.Forward.toHolds _ _
                                                                                                                 (Oom.FM.Forward.lift1 _ _ qq5 qq187) :); have qq193 := (Oom.fuse_pos _ _ _ _ _ _ qq192 (@Eq.refl Bool true)
                                                                                                                 (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg true (Int.negSucc 0) rfl) qq188 :);
                                                                                                                 (Oom.Laws.L_zeroRow _ rfl qq193 :)
                                                                                                               exact Nat.le_of_not_gt qq194)
  -- Extra condition on inputs besides rule obedience:
  -- exterior / lane bit / exponent-index bit, or unconstrained.
  let suggested (v : V) (own xv : Bool) (z : ZMod 2) (jv : Bool) : Bool :=
    match v with
    | .inr (.inl (.inl _)) => xv
    | .inr (.inl (.inr (.inl _))) => zbit z
    | .inr (.inl (.inr (.inr (.inl _)))) => jv
    | _ => own
  -- Factors only on outputs, so grade product recovers f.
  let grade : V → Bool → SignType := Sum.elim unary (fun _ _ => 1)
  let N : Net c V := {
    q, small, coord, flag, gates
    pin := widen e atR
    sign v own rhs xv z jv :=
      if own = rhs ∧ own = suggested v own xv z jv then grade v own else 0
  }
  obtain ⟨p, hp⟩ := N.compile
  refine ⟨p, fun x j => ?_⟩
  let put a := b (x, j, a)
  let read (d : V → c.Lane → Bool) l g := d (inp (.inr (.inr (.inr g)))) l
  have left a : read (put a) = a := by
    funext l g
    exact ((hq _ _).mpr rfl).1 (.inr (.inr (.inr g))) l
  let req (d : V → c.Lane → Bool) v l :=
    suggested v (d v l) (pick (widen e atR) u x v l) (l (coord v)) (flag v j)
  have req_in d i l : req d (inp i) l = feed u e i ((x, j, read d), l) := by
    rcases i with r | i | p | g
    · exact pick_widen _ _ _ _ r l
    all_goals rfl
  have factor d v l :
      N.factor u x j d v l =
        if d v l = (q v).rhs d l ∧ d v l = req d v l then grade v (d v l) else 0 := rfl
  rw [hp, Net.contraction]
  refine @sum_cert _ _ ?_ _ _ _ put read left ?_ ?_
  · intro a
    rw [Finset.prod_comm]
    apply Finset.prod_congr rfl
    intro l _
    obtain ⟨hfeed, hobey⟩ := (hq _ (put a)).mpr rfl
    have ok (v) : N.factor u x j (put a) v l = grade v (put a v l) := by
      rw [factor, if_pos]
      refine ⟨congrFun (hobey v) l, ?_⟩
      rcases v with p | i | w
      · rfl
      · change put a (inp i) l = req (put a) (inp i) l
        rw [req_in, left]
        exact hfeed i l
      · rfl
    simp_rw [ok]
    unfold V
    rw [Fintype.prod_sum_type]
    have bv p : put a (.inl p) l = send (f ((x, j, a), l)) p := hb _ p l
    simpa [grade, bv] using unary_prod (f ((x, j, a), l))
  · intro d h
    simp only [Finset.prod_ne_zero_iff, Finset.mem_univ, true_implies] at h
    have ok v l : d v l = (q v).rhs d l ∧ d v l = req d v l := by
      by_contra bad
      apply h v l
      rw [factor, if_neg bad]; simp
    apply (hq _ d).mp
    exact ⟨fun i l => (ok _ _).2.trans (req_in d i l),
      fun v => funext fun l => (ok v l).1⟩

end OAI.NumberTheory.HeckeWeil.Flats.Diag
