-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.HeckeWeil.Flats.Stamp.Series
public import OAI.Compat.Mathlib433

/-!
# Turning a dual stencil into a balanced block
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Stamp

open scoped Classical

variable {M : Market} {D : Type} [Fintype D] {r : Request M.S D}

/-- Dual stencil of short header. -/
def Stencil (M : Market) (r : Request M.S D) (k n h : ℕ) (u : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (T : I → Term M r),
    Fintype.card I ≤ 2 ^ n ∧
    (∀ i, qty (T i).width ≤ k * r.mass ∧ M.markHom (T i).width ≤ r.mark ∧
      M.charge (T i).width ≤ u) ∧
    Test h (fun i => (T i).core) ask

/-- Adjusted structural constant for headers and fallback. -/
def bump (M : Market) (k : ℕ) := k + 10 + 10 * M.overhead

variable {k n L H : ℕ} {u : ℝ}

private lemma add_headers (hn : n ≤ r.mass)
    (B : Block M r) (hl : B.len ≤ 4 * n)
    (hr : B.reserve = u + 4 * n * M.overhead) (hu : 0 ≤ u) (j : B.J)
    (h :
      (qty (B.leaf j).width ≤ k * r.mass ∧ M.markHom (B.leaf j).width ≤ r.mark ∧
        M.charge (B.leaf j).width ≤ u) ∨
      ((B.leaf j).width = M.publicLen (2 * qty r.width) ∧
        (B.leaf j).lo + (B.leaf j).hi = r.mass)) :
    qty (B.packed j) ≤ bump M k * r.mass ∧ M.markHom (B.packed j) ≤ r.mark ∧
      M.charge (B.packed j) ≤ B.reserve + bump M k *
        ((B.leaf j).lo + ((B.leaf j).hi : ℝ)) := by
  rw [Block.packed, qty_add, map_add, M.mark_public, add_zero, map_add, hr]
  have q := (M.public_qty B.len).trans (Nat.mul_le_mul_right _
    (hl.trans (Nat.mul_le_mul_left _ hn)))
  have c : M.charge (M.publicLen B.len) ≤ 4 * n * M.overhead :=
    (M.public_charge _).trans (by gcongr; exact_mod_cast hl)
  rcases h with ⟨w, m, a⟩ | ⟨e, s⟩
  · exact ⟨(add_le_add w q).trans (by unfold bump; nlinarith), m,
      le_add_of_le_of_nonneg (add_le_add a c) (by positivity)⟩
  · rw [e, M.mark_public, ← Nat.cast_add, s]
    have w := (M.public_qty (2 * qty r.width)).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 r.qty_le))
    refine ⟨(add_le_add w q).trans (by unfold bump; nlinarith), Nat.zero_le _, ?_⟩
    have a : M.charge (M.publicLen (2 * qty r.width)) ≤ 2 * r.mass * M.overhead :=
      (M.public_charge _).trans (by push_cast; gcongr; exact r.qty_le)
    have lt : 2 * M.overhead ≤ bump M k := by unfold bump; omega
    rify at lt
    nlinarith

private lemma len_bound {t} {I} [Fintype I]
    (pos : 0 < n) (ht : t ≤ 2 ^ n) (hi : Fintype.card I ≤ 2 ^ n) :
    Nat.clog 2 (Fintype.card (Fin t ⊕ (Fin t ⊕ (I × Fin t)))) ≤ 4 * n := by
  rw [Nat.clog_le_iff_le_pow (by decide)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := 2 ^ (4 * n)
   let q3 := t + Fintype.card I * t
   let q4 := t + q3
   have q5 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q4))
   have q6 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
   have q7 := Oom.fuse_right _ _ _ _ _ _ q6 (Oom.V n) (Int.ofNat 2) (Int.negSucc 1) rfl
   have q8 := Oom.fuse_left _ _ _ _ _ _ q7 (Oom.L t) (Int.ofNat 1) (Int.ofNat 1) rfl
   let q9 := Oom.L q4
   have q10 := Oom.fuse_cancel _ _ _ _ _ _ q8 q9 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q11 := Oom.fuse_both _ _ _ _ _ _ q10 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) rfl
   have q12 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
   have q13 := Oom.fuse_both _ _ _ _ _ _ q12 (Oom.V n) (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q14 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.L t) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q15 := Oom.fuse_both _ _ _ _ _ _ q14 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q16 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2)
   have q17 := Oom.fuse_cancel _ _ _ _ _ _ q16 (Oom.V n) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q18 := Oom.fuse_both _ _ _ _ _ _ q17 Oom.dotU (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q21 := fun (q19 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V n) (Oom.dot (Int.negSucc 0) (Oom.V 0) Oom.dotZ)))) => Oom.Laws.V_lt _ _ pos (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ _ _ _ _ rfl) q19)
   have q22 := Oom.fuse_left _ _ _ _ _ _ q6 (Oom.V 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q23 := Oom.fuse_cancel _ _ _ _ _ _ q22 (Oom.V n) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q24 := Oom.fuse_both _ _ _ _ _ _ q23 Oom.dotU (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q25 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.V 0) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q26 := Oom.fuse_both _ _ _ _ _ _ q25 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q27 := Oom.fuse_pos _ _ _ _ _ _ q26 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.V_floor _))
   have q28 := Oom.fuse_neg _ _ _ _ _ _ q24 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q27
   have q29 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q21 q28)
   have q30 := Oom.fuse_pos _ _ _ _ _ _ q18 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q29
   have q31 := Oom.fuse_right _ _ _ _ _ _ q6 (Oom.V n) (Int.ofNat 1) (Int.negSucc 0) rfl
   let q32 := Oom.L (2 ^ n)
   have q33 := Oom.fuse_left _ _ _ _ _ _ q31 q32 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q34 := Oom.fuse_cancel _ _ _ _ _ _ q33 (Oom.L t) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q35 := Oom.fuse_both _ _ _ _ _ _ q34 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q36 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.V n) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q37 := Oom.fuse_cancel _ _ _ _ _ _ q36 q32 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q38 := Oom.fuse_both _ _ _ _ _ _ q37 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q39 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q32 (Oom.dot (Int.ofNat 1) (Oom.V n) Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ n)))
   have q40 := Oom.fuse_pos _ _ _ _ _ _ q38 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q39
   have q41 := Oom.fuse_neg _ _ _ _ _ _ q35 rfl rfl rfl false false q40
   have q42 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L t) (Oom.dot (Int.ofNat 1) q32 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ ht) q41
   have q43 := Oom.fuse_pos _ _ _ _ _ _ q15 rfl rfl rfl true _ q30 (Oom.FM.Forward.toHolds _ _ q42)
   have q44 := Oom.fuse_neg _ _ _ _ _ _ q11 rfl rfl rfl false false q43
   have q45 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q3))
   let q46 := Oom.L q3
   have q47 := Oom.fuse_cancel _ _ _ _ _ _ q8 q46 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q48 := Oom.fuse_both _ _ _ _ _ _ q47 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q49 := Oom.fuse_both _ _ _ _ _ _ q14 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q50 := Oom.fuse_both _ _ _ _ _ _ q36 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q51 := Oom.fuse_pos _ _ _ _ _ _ q50 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q29
   have q52 := Oom.fuse_pos _ _ _ _ _ _ q49 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q51 (Oom.FM.Forward.toHolds _ _ q42)
   have q53 := Oom.fuse_neg _ _ _ _ _ _ q48 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q52
   have q54 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (Fintype.card I * t))
   let q55 := Oom.L (Fintype.card I)
   have q56 := Oom.fuse_cancel _ _ _ _ _ _ q33 q55 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q57 := Oom.fuse_both _ _ _ _ _ _ q56 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q58 := Oom.fuse_neg _ _ _ _ _ _ q57 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q40
   have q59 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q55 (Oom.dot (Int.ofNat 1) q32 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ hi) q58
   have q60 := Oom.fuse_left _ _ _ _ _ _ q13 (Oom.L t) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q61 := Oom.fuse_cancel _ _ _ _ _ _ q60 q55 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q62 := Oom.fuse_both _ _ _ _ _ _ q61 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q63 := Oom.fuse_cancel _ _ _ _ _ _ q36 (Oom.L t) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q64 := Oom.fuse_both _ _ _ _ _ _ q63 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q65 := Oom.fuse_pos _ _ _ _ _ _ q64 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q42)
   have q66 := Oom.fuse_pos _ _ _ _ _ _ q62 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q65 (Oom.FM.Forward.toHolds _ _ q59)
   have q67 := Oom.fuse_left _ _ _ _ _ _ q8 q55 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q68 := Oom.L (Fintype.card I * t)
   have q69 := Oom.fuse_cancel _ _ _ _ _ _ q67 q68 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q70 := Oom.fuse_both _ _ _ _ _ _ q69 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q71 := Oom.fuse_neg _ _ _ _ _ _ q70 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q66
   have q72 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3)
   have q73 := Oom.fuse_cancel _ _ _ _ _ _ q72 (Oom.V n) (Int.negSucc 1) (Int.ofNat 1) rfl
   have q74 := Oom.fuse_both _ _ _ _ _ _ q73 Oom.dotU (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q75 := Oom.fuse_pos _ _ _ _ _ _ q74 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q29
   have q76 := Oom.fuse_cancel _ _ _ _ _ _ q7 q68 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q77 := Oom.fuse_both _ _ _ _ _ _ q76 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q78 := Oom.fuse_neg _ _ _ _ _ _ q77 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q75
   let q79 := Oom.dot (Int.ofNat 1) (Oom.L t) Oom.dotZ
   have q80 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q68 (Oom.dot (Int.ofNat 1) q55 q79)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q68 Oom.dotZ))) _
     (And.left q54) q71 q78
   have q81 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.V n) (Int.negSucc 1) (Int.ofNat 2) rfl
   have q82 := Oom.fuse_cancel _ _ _ _ _ _ q81 q68 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q83 := Oom.fuse_both _ _ _ _ _ _ q82 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q84 := Oom.fuse_pos _ _ _ _ _ _ q83 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q80)
   have q85 := Oom.fuse_left _ _ _ _ _ _ q7 q68 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q86 := Oom.fuse_cancel _ _ _ _ _ _ q85 q46 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q87 := Oom.fuse_both _ _ _ _ _ _ q86 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q88 := Oom.fuse_neg _ _ _ _ _ _ q87 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q84
   have q89 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q46 q79))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q46 (Oom.dot
     (Int.ofNat 1) q68 Oom.dotZ)))) _ q45 q53 q88
   have q90 := Oom.fuse_cancel _ _ _ _ _ _ q81 q46 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q91 := Oom.fuse_both _ _ _ _ _ _ q90 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q92 := Oom.fuse_pos _ _ _ _ _ _ q91 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q89)
   have q93 := Oom.fuse_left _ _ _ _ _ _ q7 q46 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q94 := Oom.fuse_cancel _ _ _ _ _ _ q93 q9 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q95 := Oom.fuse_both _ _ _ _ _ _ q94 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q96 := Oom.fuse_neg _ _ _ _ _ _ q95 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q92
   let q98 := Oom.L q2
   have q101 := Oom.fuse_right _ _ _ _ _ _ q6 (Oom.V n) (Int.negSucc 3) (Int.ofNat 4) rfl
   have q102 := Oom.fuse_left _ _ _ _ _ _ q101 q98 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q103 := Oom.fuse_cancel _ _ _ _ _ _ q102 q9 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q104 := Oom.fuse_both _ _ _ _ _ _ q103 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q105 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.V n) (Int.ofNat 4) (Int.negSucc 3) rfl
   let q106 := Oom.V (4 * n)
   have q107 := Oom.fuse_cancel _ _ _ _ _ _ q105 q106 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q108 := Oom.fuse_both _ _ _ _ _ _ q107 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q109 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ (4 * n)) _ (@Eq.refl ℕ 4)
   have q110 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q106 (Oom.dot (Int.negSucc 3) (Oom.V n) Oom.dotZ))) q109
   have q111 := Oom.fuse_pos _ _ _ _ _ _ q108 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q110
   have q112 := Oom.fuse_left _ _ _ _ _ _ q101 q106 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q113 := Oom.fuse_cancel _ _ _ _ _ _ q112 q98 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q114 := Oom.fuse_both _ _ _ _ _ _ q113 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q115 := Oom.fuse_neg _ _ _ _ _ _ q114 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q111
   have q116 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q98 (Oom.dot (Int.negSucc 0) q106 Oom.dotZ)))) _ (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ q2)) q115
   have q117 := Oom.fuse_cancel _ _ _ _ _ _ q105 q98 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q118 := Oom.fuse_both _ _ _ _ _ _ q117 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q119 := Oom.fuse_pos _ _ _ _ _ _ q118 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q116)
   have q120 := Oom.fuse_neg _ _ _ _ _ _ q104 rfl rfl rfl true true q119
   have q122 := Oom.fuse_both _ _ _ _ _ _ q16 (Oom.V n) (Int.ofNat 2) (Int.negSucc 3) (Int.negSucc 0) rfl
   have q123 := Oom.fuse_cancel _ _ _ _ _ _ q122 q9 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q124 := Oom.fuse_both _ _ _ _ _ _ q123 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 1) rfl
   have q125 := Oom.fuse_both _ _ _ _ _ _ q36 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q126 := Oom.fuse_pos _ _ _ _ _ _ q125 rfl rfl rfl true _ Oom.miss_zero q29
   have q129 := fun (q1 : Nat.lt q2 q4) => have q100 := (fun (q97 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q9 (Oom.dot (Int.negSucc 0) q98 Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q1)
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q98 q9 _ _ rfl) q97) :); have q121 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q100 q120) :); have q127 := (Oom.fuse_pos _ _ _ _ _ _ q124 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q126 q121 :); (Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q9 q79))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                                                        (Int.negSucc 0) q9 (Oom.dot (Int.ofNat 1) q46 Oom.dotZ)))) _ q5 q44 q96 q127 :)
   exact Nat.le_of_not_gt q129)

lemma Stencil.settle (pos : 0 < n) (hn : n ≤ r.mass) (hL : 0 < L)
    (hs : Stencil M r k n (H * r.mass) u) (hu : 0 ≤ u)
    (big : L * (bump M k * r.mass) + H * r.mass + 2 + 1 ≤ 2 ^ n) :
    ∃ B : Block M r, B.Good (bump M k) L H ∧ B.reserve = u + 4 * n * M.overhead := by
  obtain ⟨I, _, T, hi, widths, ht⟩ := hs
  let h := H * r.mass
  let m := bump M k * r.mass
  let d := L * m
  have m₀ : k * r.mass + 10 * r.mass ≤ m := by
    unfold m bump; rw [add_mul, add_mul]; omega
  have ml : r.mass ≤ m := by omega
  have hm : 2 ≤ m := by omega
  have le : 3 * (2 * r.mass) + k * r.mass + 1 + L * r.mass ≤ d := by
    have : 3 * (2 * r.mass) + k * r.mass + 1 ≤ m - r.mass := by omega
    have a := Nat.mul_le_mul_right (m - r.mass) hL
    rw [show Nat.succ 0 = 1 by rfl, one_mul, Nat.mul_sub] at a
    unfold d; omega
  obtain ⟨lo, up, a, hl, hu', ha, total⟩ := Lattice.transfer r.card_le
    (hi.trans (by gcongr ; omega)) rs_coeff
    (fun i x => ((T i).core_coeff x).mono (widths i).1) ht
    (show _ ≤ d by omega)
  let t := d + h + 2
  let e := -(d : ℤ)
  obtain ⟨l, s, p⟩ := fallback_series (M := M) (r := r) (m := t) r.mass 0 e
    (fun x => (hl x).mono (by unfold t; omega))
  obtain ⟨l', s', p'⟩ := fallback_series (M := M) (r := r) (m := t) 0 r.mass (e + h) hu'
  choose ls st pt using fun i =>
    term_series (m := t) e (T i) ((ha i).mono (by unfold t h; omega))
  let B : Block M r := {
    J := Fin (t + 1) ⊕ (Fin (t + 1) ⊕ (I × Fin (t + 1)))
    leaf := Sum.elim l (Sum.elim l' (fun ij => ls ij.1 ij.2))
    reserve := u + 4 * n * M.overhead
  }
  have all (x) : (∑ j, (B.leaf j).ticket x) = ask x := by
    simp only [B, Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr,
      p, p', pt, ← Finset.mul_sum]
    rw [zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_natCast, mul_assoc, ← add_assoc,
      ← mul_add, ← mul_add, total, ← mul_assoc]
    simp [e]
  have len : B.len ≤ 4 * n := len_bound pos big hi
  have bd (j) := add_headers (k := k) hn B len rfl hu j (by
    rcases j with j | j | ⟨i, j⟩
    · exact .inr ⟨(s j).1, by simp [B, (s j).2.1, (s j).2.2.1]⟩
    · exact .inr ⟨(s' j).1, by simp [B, (s' j).2.1, (s' j).2.2.1]⟩
    · exact .inl (by simpa [B, (st i j).1] using widths i))
  refine ⟨B, ⟨pos.trans_le hn, all, fun x => ?_, fun j => (bd j).1,
    fun j => (bd j).2.1, fun j => (bd j).2.2⟩, rfl⟩
  apply balance_of_low (b := r.mass) hm B.leaf x (all x)
  · change |∑ i, (l i).ticket x| ≤ _
    rw [p]
    exact abs_scaled le (hl x)
  · exact fun i => (s i).2.1
  · rintro (j | ⟨i, j⟩)
    · exact (s' j).2.1
    · exact (st i j).2.1
  · rintro (j | j | ⟨i, j⟩)
    · simpa [B, (s j).2.2.1, e, d] using (s j).2.2.2
    · simp only [B, Sum.elim_inl, Sum.elim_inr, (s' j).2.2.1]
      rw [sub_eq_add_neg, add_comm]
      exact (s' j).2.2.2
    · simpa [B, (st i j).2.2.1, e, d] using (st i j).2.2.2

end OAI.NumberTheory.HeckeWeil.Flats.Stamp
