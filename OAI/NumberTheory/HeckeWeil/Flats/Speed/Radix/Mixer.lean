-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix.Bag
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix.Potential

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix

open scoped Classical

open Real

variable {I : Type} {b t : ℕ}

/-- Rowwise ordered. -/
def Sorted {α : Type} [Preorder α] (x : I × Fin b → α) :=
  ∀ i, Monotone fun j => x (i, j)

/-- Desired mixing statement: sort, fixed reindexing, sort.
Then superimposing a common sorted row with the same overall
distribution gives a very sparse difference. -/
def Mixer (t : ℕ) (σ : Equiv.Perm (I × Fin b)) :=
  ∀ {x y : I × Fin b → Fin t} {u : Fin b → Fin t},
    Sorted x → Sorted y → Monotone u →
    (∀ i, Same (fun j => y (i, j)) (fun j => x (σ (i, j)))) →
    Same y (fun p : I × Fin b => u p.2) →
    pop (fun p => y p ≠ u p.2) ≤ Nat.card (I × Fin b) / t ^ 8

private lemma compare_prefix {p q : Fin b → Prop} (hp : Antitone p) (hq : Antitone q) :
    p ≤ q ∨ q ≤ p := by
  by_cases h : ∃ j, p j ∧ ¬ q j
  · right
    obtain ⟨j, pj, nj⟩ := h
    intro k qk
    rcases le_total k j with le | le
    · exact hp le pj
    · exact (nj (hq le qk)).elim
  · left
    exact fun j pj => by_contra (fun nj => h ⟨j, pj, nj⟩)

lemma eq_of_pop [Finite I] {p q : I → Prop} (h : p ≤ q) (eq : pop p = pop q) : p = q := by
  have := pop_sdiff_add h
  exact le_antisymm h (fun i g => by_contra (fun n =>
    pop_zero.mp (show pop (fun j => q j ∧ ¬ p j) = 0 by omega) i ⟨g, n⟩))

private abbrev Initial (b : ℕ) := {p : Fin b → Prop // Antitone p}

private lemma initial_le : Nat.card (Initial b) ≤ b + 1 := by
  let f (p : Initial b) : Fin (b + 1) := ⟨pop p.1, Nat.lt_succ_of_le
    ((pop_le _).trans (Nat.card_fin b).le)⟩
  refine (Nat.card_le_card_of_injective f ?_).trans (Nat.card_fin _).le
  intro p q h
  have eq : pop p.1 = pop q.1 := congrArg Fin.val h
  apply Subtype.ext
  cases compare_prefix p.2 q.2 with
  | inl le => exact eq_of_pop le eq
  | inr le => exact (eq_of_pop le eq.symm).symm

/-- Row-prefixes discrepancy vs row unions. -/
private def Cuts (t : ℕ) (σ : Equiv.Perm (I × Fin b)) :=
  ∀ (p : I × Fin b → Prop) (z : I → Prop),
    (∀ i, Antitone (fun j => p (i, j))) →
    gap p (fun ij => z ij.1) σ ≤ Nat.card (I × Fin b) / (t : ℝ) ^ 16

variable [Finite I] [Nonempty I]

set_option maxHeartbeats 4000000 in
private lemma cuts_exists (ht : 256 ≤ t) (hb : b = t ^ 128) :
    ∃ σ : Equiv.Perm (I × Fin b), Cuts t σ := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   have q1 := @Finite.instProd _ _ qi1 (@Finite.of_fintype (Fin b) (Fin.fintype b))
   have q3 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1025)
   have q4 := Oom.fuse_cancel _ _ _ _ _ _ q3 (Oom.L 0) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q5 := Oom.fuse_both _ _ _ _ _ _ q4 Oom.dotU (Int.negSucc 0) (Int.negSucc 1023) (Int.negSucc 0) rfl
   have q9 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
   have q10 := Oom.fuse_left _ _ _ _ _ _ q9 (Oom.L b) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q11 := Oom.fuse_cancel _ _ _ _ _ _ q10 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q12 := Oom.fuse_both _ _ _ _ _ _ q11 Oom.dotU (Int.ofNat 0) (Int.negSucc 1023) (Int.ofNat 1024) rfl
   have q13 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
   have q14 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.L b) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q15 := Oom.fuse_both _ _ _ _ _ _ q14 Oom.dotU (Int.ofNat 1024) (Int.negSucc 1023) (Int.ofNat 0) rfl
   let q17 := Oom.L (t ^ 128)
   have q19 := fun (q16 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L b) (Oom.dot (Int.negSucc 0) q17 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ hb)) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q17 _ _ _ rfl) q16)
   have q20 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (t ^ 128)) _ (@Eq.refl ℕ 128) (@Eq.refl Bool true)
   have q21 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 128)
   have q22 := Oom.fuse_left _ _ _ _ _ _ q21 (Oom.L t) (Int.negSucc 127) (Int.negSucc 0) rfl
   have q23 := Oom.fuse_cancel _ _ _ _ _ _ q22 q17 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q24 := Oom.fuse_both _ _ _ _ _ _ q23 Oom.dotU (Int.ofNat 0) (Int.negSucc 1023) (Int.ofNat 8) rfl
   have q25 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.L t) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q26 := Oom.fuse_both _ _ _ _ _ _ q25 Oom.dotU (Int.ofNat 8) (Int.negSucc 7) (Int.ofNat 0) rfl
   have q29 := fun (q27 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L t) (Oom.dot (Int.negSucc 0) (Oom.L 256) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ ht (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ _ _ _ _ rfl) q27)
   have q30 := Oom.fuse_left _ _ _ _ _ _ q9 (Oom.L 256) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q31 := Oom.fuse_cancel _ _ _ _ _ _ q30 (Oom.L t) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q32 := Oom.fuse_both _ _ _ _ _ _ q31 Oom.dotU (Int.ofNat 0) (Int.negSucc 7) (Int.ofNat 8) rfl
   have q33 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.L 256) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q34 := Oom.fuse_both _ _ _ _ _ _ q33 Oom.dotU (Int.ofNat 8) (Int.negSucc 7) (Int.ofNat 0) rfl
   have q35 := Oom.fuse_pos _ _ _ _ _ _ q34 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 256 rfl 8 (@Eq.refl Bool true)))
   have q36 := Oom.fuse_neg _ _ _ _ _ _ q32 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q35
   have q37 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q29 q36)
   have q38 := Oom.fuse_pos _ _ _ _ _ _ q26 rfl rfl rfl true _ Oom.miss_zero q37
   have q39 := Oom.fuse_neg _ _ _ _ _ _ q24 rfl rfl rfl false false q38
   have q40 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q17 (Oom.dot (Int.negSucc 127) (Oom.L t) Oom.dotZ)))) _ q20 q39
   have q41 := Oom.fuse_cancel _ _ _ _ _ _ q13 q17 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q42 := Oom.fuse_both _ _ _ _ _ _ q41 Oom.dotU (Int.ofNat 1024) (Int.negSucc 1023) (Int.ofNat 0) rfl
   have q43 := Oom.fuse_pos _ _ _ _ _ _ q42 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q40)
   have q44 := Oom.fuse_left _ _ _ _ _ _ q9 q17 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q45 := Oom.fuse_cancel _ _ _ _ _ _ q44 (Oom.L b) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q46 := Oom.fuse_both _ _ _ _ _ _ q45 Oom.dotU (Int.ofNat 0) (Int.negSucc 1023) (Int.ofNat 1024) (@Eq.refl ℤ (Int.ofNat 1024))
   have q47 := Oom.fuse_neg _ _ _ _ _ _ q46 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q43
   have q48 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q19 q47)
   have q49 := Oom.fuse_pos _ _ _ _ _ _ q15 rfl rfl rfl true _ Oom.miss_zero q48
   have q50 := Oom.fuse_neg _ _ _ _ _ _ q12 rfl rfl rfl false false q49
   have q53 := fun (q2 : Nat.le b 0) => have q8 := (fun (q6 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 0) (Oom.dot (Int.negSucc 0) (Oom.L b) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ q2
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q6) :); have q51 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q8 q50) :); have q52 := (Oom.fuse_pos _ _ _ _ _ _ q5 rfl rfl rfl false _ (Oom.miss_neg false
     (Int.negSucc 0) rfl) q51 :); (Oom.Laws.L_zeroRow _ rfl q52 :)
   have q54 := Nat.lt_of_not_ge q53
   have q55 := @instNonemptyProd _ _ qi2 (@Nonempty.intro (Fin b) (⟨0, q54⟩))
   have q58 := @Pi.finite _ _ (@Finite.of_fintype (Fin b) (Fin.fintype b)) (fun (q57 : Fin b) => Prop.instFinite)
   have q59 := @Finite.instProd _ _ (@Subtype.finite _ q58 Antitone) Prop.instFinite
   let q61 : ℝ := 1 / Nat.cast t ^ 32
   have q62 := Money.Translate.n_le _ _ _ _ (Money.NormLemma.qp_nat 255) (Money.NormLemma.rr (Nat.cast t))
   have q63 := Money.stepTL _ _ _ (Money.NormLemma.qp_pos 255 0) (Money.Translate.yes _ _ q62 ht)
   let q65 : ℝ := Nat.cast t ^ 32
   let q66 := q65⁻¹
   have q70 := fun (q64 : q66 ≤ 0) => have q69 := (fun (q67 : 0 < q65) => Money.absurdLt _ _ (Money.DB.Same.pos (Money.DB.invSame q65) q67) q64 :); (Money.refuteLt _ _ q69 :)
   have q71 := Money.NormLemma.co₂ HPow.hPow _ _ _ _ (Money.NormLemma.rr (Nat.cast t)) (Money.NormLemma.qp_nat 31)
   have q72 := Money.NormLemma.tr _ _ _ q71 (Money.NormLemma.rpnat (Nat.cast t) 31)
   have q73 := Money.NormLemma.tr _ _ _ (Money.Translate.rpowN (Nat.cast t) 32) q72
   have q74 := Money.NormLemma.co₂ HMul.hMul _ _ _ _ (Money.NormLemma.rr 1) (Money.NormLemma.co Inv.inv _ _ q73)
   have q75 := Money.NormLemma.tr _ _ _ q74 (Money.NormLemma.ti1' q66)
   have q76 := Money.NormLemma.tr _ _ _ (Money.Translate.rdiv 1 (Nat.cast t ^ 32)) q75
   have q77 := Money.Translate.r_lt _ _ _ _ (Money.NormLemma.rr 0) q76
   have q80 := fun (q60 : ¬0 < q61) => have q78 := (Money.refuteLt _ _ (Money.Translate.no _ _ q77 q60) :); (Money.badPair _ _ (Money.DB.evenPos _ 32 q63) (Money.protectCut _ q70 q78) :)
   let q82 := log (Nat.cast t)
   let q83 := log q65
   let q84 := Money.scale 625 q83
   have q85 := Money.payRight _ _ _ q84 _ (Money.payLeaf 0 20000 q82)
   let q86 := log q66
   let q87 := Money.scale 625 q86
   let q88 := q87 + Money.scale 20000 (log (Money.NormLemma.qp 255 0))
   have q89 := Money.payRight _ _ _ (Money.scale 768731072 1 + (Money.scale 1109120000 (log (Money.NormLemma.qp 1 0)) + Money.scale 20625 (log 1))) _ (Money.payLeft _ _ _ q88 _ q85)
   let q90 := q84 + Money.scale 0 q82
   let q91 := Money.scale 20000 q82
   have q92 := Money.payScale 625 32 (Money.scale 768731072 1 + (Money.scale 1109120000 (log (Money.NormLemma.qp 1 0)) + Money.scale 20625 (log 1)) + (q90 + q88)) (Money.scale 768731072 1 + (Money.scale 1109120000 (log
     (Money.NormLemma.qp 1 0)) + Money.scale 20625 (log 1)) + (q84 + q91 + q88)) q82 q89
   have q93 := Money.payRight _ _ _ (Money.scale 768731072 1 + (Money.scale 1109120000 (log (Money.NormLemma.qp 1 0)) + Money.scale 20625 (log 1))) _ (@Money.payLeft 625 q90 _ q88 q83 (@Money.payLeft 625 q84 _ _ q83
     (@Money.payLeaf 625 625 q83)))
   have q94 := Money.flipEq _ _ (Money.DB.powLog (Nat.cast t) 32)
   have q95 := Money.payLeft _ _ _ (Money.scale 20000 (log (Money.NormLemma.qp 255 0))) _ (Money.payLeaf 0 625 q86)
   have q96 := Money.payRight _ _ _ (Money.scale 1250 q83 + Money.scale 0 q82) _ q95
   have q97 := Money.payRight _ _ _ (Money.scale 768731072 1 + (Money.scale 1109120000 (log (Money.NormLemma.qp 1 0)) + Money.scale 20625 (log 1))) _ q96
   have q98 := Money.payLeft _ _ _ (Money.scale 0 q82) _ (Money.payLeaf 625 625 q83)
   let q99 := Money.scale 0 q86
   let q100 := q99 + Money.scale 20000 (log (Money.NormLemma.qp 255 0))
   have q101 := Money.payRight _ _ _ (Money.scale 768731072 1 + (Money.scale 1109120000 (log (Money.NormLemma.qp 1 0)) + Money.scale 20625 (log 1))) _ (Money.payLeft _ _ _ q100 _ q98)
   have q102 := Money.payLe _ _ _ _ _ _ q97 (Money.payNeg _ _ _ _ q101) (Money.weakenEq _ _ (log_inv q65))
   have q103 := Money.stepLL _ _ _ (Money.payLe _ _ _ _ _ _ q92 q93 q94) q102
   have q104 := Money.payRight _ _ _ (Money.scale 1109120000 (log (Money.NormLemma.qp 1 0))) _ (Money.payLeaf 20625 20625 (log 1))
   have q105 := Money.payRight _ _ _ (Money.scale 768731072 1) _ q104
   let q106 := q90 + q100
   have q107 := Money.payLe _ _ _ _ _ _ (@Money.payZero 20625 _) (Money.payLeft _ _ _ q106 _ q105) (Money.flipEq _ _ log_one)
   have q108 := Money.payLeaf 1108960000 160000 (log (Money.NormLemma.qp 1 0))
   have q109 := Money.payLeft _ _ _ (Money.scale 21250 (log 1)) _ q108
   have q110 := Money.payRight _ _ _ (Money.scale 768731072 1) _ q109
   have q111 := Money.payScale 20000 8 (Money.scale 768731072 1 + (Money.scale 1108960000 (log (Money.NormLemma.qp 1 0)) + Money.scale 21250 (log 1)) + q106) (Money.scale 768731072 1 + (Money.scale 1109120000 (log
     (Money.NormLemma.qp 1 0)) + Money.scale 21250 (log 1)) + q106) (log (Money.NormLemma.qp 1 0)) (Money.payLeft _ _ _ q106 _ q110)
   have q112 := Money.payRight _ _ _ (Money.scale 1109120000 (log (Money.NormLemma.qp 1 0))) _ (Money.payLeaf 21250 20000 (log 1))
   have q113 := Money.payRight _ _ _ (Money.scale 768731072 1) _ q112
   have q114 := Money.payPlus _ _ _ _ _ _ q111 (Money.payLeft _ _ _ q106 _ q113)
   have q115 := Money.payLeaf 20000 20000 (log (Money.NormLemma.qp 255 0))
   have q116 := Money.payRight _ _ _ q90 _ (Money.payRight _ _ _ q99 _ q115)
   have q117 := Money.payRight _ _ _ (Money.scale 768731072 1 + (Money.scale 1108960000 (log (Money.NormLemma.qp 1 0)) + Money.scale 21250 (log 1))) _ q116
   have q118 := Money.payLe _ _ _ _ _ _ q114 q117 (@Money.flipEq _ _ (@Money.LogConst.splitLog 255 1 8 0 (@Eq.refl Bool true)))
   have q119 := Money.stepLL _ _ _ q103 (Money.stepLL _ _ _ q107 q118)
   let q120 := q90 + (q99 + Money.scale 40000 (log (Money.NormLemma.qp 255 0)))
   let q121 := Money.scale 0 1 + (Money.scale 1108960000 (log (Money.NormLemma.qp 1 0)) + Money.scale 21250 (log 1)) + q120
   have q122 := Money.payScale 110912 6931 q121 (Money.scale 768731072 1 + (Money.scale 1108960000 (log (Money.NormLemma.qp 1 0)) + Money.scale 21250 (log 1)) + q120) 1 (@Money.payLeft 768731072 _ _ _ _ (@Money.payLeft 768731072 _ _ _ _
     (@Money.payLeaf 0 768731072 _)))
   have q123 := Money.payLeaf 1108960000 1109120000 (log (Money.NormLemma.qp 1 0))
   have q124 := Money.payLeft _ _ _ (Money.scale 21250 (log 1)) _ q123
   have q125 := Money.payLeft _ _ _ q120 _ (Money.payRight _ _ _ (Money.scale 0 1) _ q124)
   let q126 := Money.scale 0 1 + (Money.scale 2218080000 (log (Money.NormLemma.qp 1 0)) + Money.scale 21250 (log 1)) + q120
   have q127 := Money.payScale 110912 10000 q121 q126 (log (Money.NormLemma.qp 1 0)) q125
   have q128 := Money.payLt _ _ _ _ _ _ q122 q127 Money.LogConst.lower
   have q129 := Money.payLeaf 1109120000 1108960000 (log (Money.NormLemma.qp 1 0))
   have q130 := Money.payLeft _ _ _ (Money.scale 21250 (log 1)) _ q129
   have q131 := Money.payLeft _ _ _ q120 _ (Money.payRight _ _ _ (Money.scale 0 1) _ q130)
   let q132 := Money.scale 0 1 + (Money.scale 1109120000 (log (Money.NormLemma.qp 1 0)) + Money.scale 21250 (log 1)) + q120
   have q133 := Money.payScale 110896 10000 q132 q126 (log (Money.NormLemma.qp 1 0)) q131
   have q134 := Money.payScale 110896 6932 q132 (Money.scale 768731072 1 + (Money.scale 1109120000 (log (Money.NormLemma.qp 1 0)) + Money.scale 21250 (log 1)) + q120) 1 (@Money.payLeft 768731072 _ _ q120 _ (@Money.payLeft 768731072 _ _ _ _
     (@Money.payLeaf 0 768731072 _)))
   have q135 := Money.payLt _ _ _ _ _ _ q133 q134 Money.LogConst.upper
   have q136 := Money.payRight _ _ _ (Money.scale 1109120000 (log (Money.NormLemma.qp 1 0))) _ (Money.payLeaf 20625 625 (log 1))
   have q137 := Money.payRight _ _ _ (Money.scale 768731072 1) _ q136
   have q140 := Money.DB.logPosLe _ _ (Money.NormLemma.qp_pos 255 0) (Money.Translate.yes _ _ q62 ht)
   have q141 := Money.payLe _ _ _ _ _ _ (@Money.payRight 20000 _ _ _ _ (@Money.payRight 20000 q88 _ q90 _ (@Money.payRight 20000 _ _ q87 _ q115))) q89 q140
   have q143 := fun (q81 : ¬q61 ≤ 1) => have q138 := (Money.refuteLe _ _ (@Money.Translate.no _ _ (@Money.Translate.r_le q61 _ q66 _ q76 (Money.NormLemma.rr 1)) q81) :); have q139 := (Money.payLt _ _ _ _ _ _
     (Money.payLeft _ _ _ q120 _ q137) (@Money.payRight 625 q120 _ _ q86 (@Money.payRight 625 _ _ q90 q86 (@Money.payLeft 625 q99 q87 _ q86 (Money.payLeaf 0 625 q86)))) (Money.DB.logPosLt _ _ Money.DB.onePos q138) :);
     have q142 := (Money.stepTT _ _ _ (Money.stepTT _ _ _ q128 q135) (Money.stepTL _ _ _ q139 q141) :); (Money.crash _ (Money.stepLT _ _ _ q119 q142) :)
   have q144 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 254)
   let q145 : ℝ := 256 * Nat.cast t
   have q146 := @congrArg _ Prop _ _ (fun _a => Nat.cast (Nat.card (I → Initial b × Prop)) ≤ _a) (exp_nat_mul q145 (Nat.card I))
   have q147 := @congrArg _ Prop _ _ (fun _a => Nat.cast _a ≤ rexp q145 ^ Nat.card I) (@Nat.card_fun _ (Initial b × Prop) qi1)
   have q148 := @congrArg _ Prop _ _ (fun _a => Nat.cast (_a ^ Nat.card I) ≤ rexp q145 ^ Nat.card I) (Nat.card_prod (Initial b) Prop)
   have q149 := @congrArg _ Prop _ _ (fun _a => _a = 2) (@Nat.card_eq_fintype_card Prop «Prop».fintype)
   have q150 := @congrArg _ Prop _ _ (fun _a => _a = 2) Fintype.card_prop
   have q151 := @congrArg _ Prop _ _ (fun _a => Nat.cast ((Nat.card (Initial b) * _a) ^ Nat.card I) ≤ rexp q145 ^ Nat.card I) (Eq.mpr (id q149) (Eq.mpr (id q150) rfl))
   let q152 := Nat.card (Initial b) * 2
   have q153 := @congrArg _ Prop _ _ (fun _a => _a ≤ rexp q145 ^ Nat.card I) (@Nat.cast_pow ℝ semiring q152 (Nat.card I))
   have q154 := @IsOrderedRing.toPosMulMono _ _ _ instIsOrderedRing
   have q155 := @IsOrderedRing.toMulPosMono _ _ _ instIsOrderedRing
   have q156 := @IsOrderedAddMonoid.toAddLeftMono _ _ _ instIsOrderedAddMonoid
   have q157 := @Nat.cast_nonneg' _ _ _ q156 Real.instZeroLEOneClass q152
   have q159 := Money.payLeft _ _ _ (Money.scale 128000 (Money.NormLemma.qp 255 0)) _ (Money.payLeaf 226490414004 32768000 1)
   let q160 := Money.scale 256000 (Nat.cast t)
   let q161 := Money.NormLemma.qp 255 0 * Nat.cast t
   let q162 := Money.scale 1000 q161
   let q163 := q162 + Money.scale 326778970000 (log (Money.NormLemma.qp 1 0))
   let q164 := q160 + q163
   let q165 : ℝ := Nat.cast (Nat.card (Initial b))
   let q166 := log (Money.NormLemma.qp 1 0 * q165)
   let q167 := Money.scale 1000 q166
   let q168 := log q165
   let q169 := Money.scale 1000 q168
   let q170 := q169 + Money.scale 128000 q82
   let q171 := q167 + q170
   let q172 := log (rexp q161)
   let q173 := Money.scale 1000 q172
   let q174 := rexp (Nat.cast t)
   let q175 : ℝ := Nat.cast t ^ 128
   let q176 := log q175
   let q177 := Money.scale 1000 q176
   let q178 := Money.scale 128000 (log q174) + q177
   let q179 := q171 + (q173 + q178)
   have q180 := Money.payLeft _ _ _ q179 _ (Money.payLeft _ _ _ q164 _ q159)
   let q181 := Money.scale 226490414004 1 + Money.scale 128000 (Money.NormLemma.qp 255 0) + q164 + q179
   let q182 := Money.scale 226523182004 1 + Money.scale 128000 (Money.NormLemma.qp 255 0) + q164
   have q183 := Money.payScale 128000 256 q181 (q182 + q179) 1 q180
   have q184 := Money.payLeaf 128000 128000 (Money.NormLemma.qp 255 0)
   have q185 := Money.payRight _ _ _ (Money.scale 226490414004 1) _ q184
   have q186 := Money.payLeft _ _ _ q179 _ (Money.payLeft _ _ _ q164 _ q185)
   let q187 := Money.scale 226490414004 1 + Money.scale 256000 (Money.NormLemma.qp 255 0) + q164 + q179
   have q188 := Money.payScale 128000 1 q181 q187 (Money.NormLemma.qp 255 0) q186
   have q189 := Money.payLe _ _ _ _ _ _ q183 q188 (Money.flipEq _ _ (Money.DB.qVal 255 0))
   have q190 := Money.payLeft _ _ _ q163 _ (Money.payLeaf 0 256000 (Nat.cast t))
   have q191 := Money.payRight _ _ _ (Money.scale 226490414004 1 + Money.scale 256000 (Money.NormLemma.qp 255 0)) _ q190
   let q192 := Money.scale 226490414004 1 + Money.scale 256000 (Money.NormLemma.qp 255 0) + (Money.scale 0 (Nat.cast t) + q163)
   let q193 := q192 + q179
   have q194 := Money.payScale 1000 256 q193 q187 (Nat.cast t) (Money.payLeft _ _ _ q179 _ q191)
   have q195 := Money.payLeft _ _ _ (Money.scale 326778970000 (log (Money.NormLemma.qp 1 0))) _ (Money.payLeaf 1000 1000 q161)
   have q196 := Money.payRight _ _ _ (Money.scale 0 (Nat.cast t)) _ q195
   have q197 := Money.payRight _ _ _ (Money.scale 226490414004 1 + Money.scale 256000 (Money.NormLemma.qp 255 0)) _ q196
   have q198 := Money.payScale 1000 1 q193 (Money.scale 226490414004 1 + Money.scale 256000 (Money.NormLemma.qp 255 0) + (Money.scale 0 (Nat.cast t) + (Money.scale 2000 q161 + Money.scale 326778970000 (log
     (Money.NormLemma.qp 1 0)))) + q179) q161 (Money.payLeft _ _ _ q179 _ q197)
   have q199 := Money.flipEq _ _ (Money.DB.mulScale 255 0 (Nat.cast t))
   have q200 := Money.payLeft _ _ _ q178 _ (Money.payLeaf 1000 1000 q172)
   have q201 := Money.payRight _ _ _ q192 _ (Money.payRight _ _ _ q171 _ q200)
   have q202 := Money.payLe _ _ _ _ _ _ (Money.payLeft _ _ _ q179 _ q197) q201 (Money.flipEq _ _ (log_exp q161))
   have q203 := Money.stepLL _ _ _ (Money.payLe _ _ _ _ _ _ q194 q198 q199) q202
   have q204 := Money.payLeft _ _ _ q177 _ (Money.payLeaf 0 128000 (log q174))
   let q205 := Money.scale 2000 q172
   have q206 := Money.payRight _ _ _ q171 _ (Money.payRight _ _ _ q205 _ q204)
   have q207 := Money.payLeft _ _ _ q163 _ (Money.payLeaf 0 128000 (Nat.cast t))
   have q208 := Money.payRight _ _ _ (Money.scale 226490414004 1 + Money.scale 256000 (Money.NormLemma.qp 255 0)) _ q207
   let q209 := Money.scale 0 (log q174)
   let q210 := q209 + q177
   have q211 := Money.payLeft _ _ _ (q171 + (q205 + q210)) _ q208
   have q212 := Money.payLe _ _ _ _ _ _ (Money.payRight _ _ _ q192 _ q206) q211 (Money.weakenEq _ _ (log_exp (Nat.cast t)))
   have q213 := Money.payRight _ _ _ q171 _ (@Money.payRight 1000 _ q210 q205 q176 (@Money.payRight 1000 _ q177 q209 q176 (@Money.payLeaf 0 1000 q176)))
   let q214 := Money.scale 226490414004 1 + Money.scale 256000 (Money.NormLemma.qp 255 0) + (Money.scale 128000 (Nat.cast t) + q163)
   have q215 := Money.payRight _ _ _ q169 _ (Money.payLeaf 128000 128000 q82)
   let q216 := Money.scale 256000 q82
   let q217 := q169 + q216
   let q218 := q209 + Money.scale 0 q176
   let q219 := q205 + q218
   have q220 := Money.payLeft _ _ _ q219 _ (Money.payRight 128000 q170 q217 q167 q82 q215)
   let q221 := q167 + q217
   have q222 := Money.payScale 1000 128 (q214 + (q171 + q219)) (q214 + (q221 + q219)) q82 (Money.payRight _ _ _ q214 _ q220)
   have q223 := Money.weakenEq _ _ (Money.DB.powLog (Nat.cast t) 128)
   have q224 := Money.payLe _ _ _ _ _ _ (Money.payRight _ _ _ q214 _ q213) q222 q223
   have q225 := Money.payRight _ _ _ q214 _ (@Money.payLeft 1000 _ q221 q219 q166 (@Money.payLeft 1000 _ q167 q217 q166 (@Money.payLeaf 0 1000 q166)))
   have q226 := Money.payLeaf 326778970000 1000 (log (Money.NormLemma.qp 1 0))
   have q227 := Money.payRight _ _ _ (Money.scale 128000 (Nat.cast t)) _ (Money.payRight _ _ _ q162 _ q226)
   have q228 := Money.payRight _ _ _ (Money.scale 226490414004 1 + Money.scale 256000 (Money.NormLemma.qp 255 0)) _ q227
   let q229 := Money.scale 0 q166
   have q230 := Money.payLeft _ _ _ q219 _ (@Money.payRight 1000 q217 _ q229 q168 (@Money.payLeft 1000 q169 _ q216 q168 (@Money.payLeaf 1000 1000 q168)))
   let q231 := q162 + Money.scale 326778971000 (log (Money.NormLemma.qp 1 0))
   have q232 := Money.payRight _ _ _ (Money.scale 226490414004 1 + Money.scale 256000 (Money.NormLemma.qp 255 0) + (Money.scale 128000 (Nat.cast t) + q231)) _ q230
   have q233 := Money.payPlus _ _ _ _ _ _ (Money.payLeft _ _ _ (q229 + q217 + q219) _ q228) q232
   have q234 := Money.NormLemma.tr _ _ _ (Money.Translate.nmul (Nat.card (Initial b)) 2) (@Money.NormLemma.tr _ _ _ (@Money.NormLemma.co₂ _ q165 q165 _ _ (@Money.NormLemma.rr q165) (@Money.NormLemma.qp_nat 1))
     (@Money.NormLemma.ticomm q165 _))
   have q235 := Money.NormLemma.co₂ HMul.hMul _ _ _ _ (Money.NormLemma.qp_nat 255) (Money.NormLemma.rr (Nat.cast t))
   have q236 := Money.Translate.r_le _ _ _ _ q234 (Money.NormLemma.co rexp _ _ q235)
   have q242 := Money.payLeft _ _ _ q231 _ (Money.payLeaf 128000 128000 (Nat.cast t))
   have q243 := Money.payRight _ _ _ (Money.scale 226490414004 1 + Money.scale 128000 (Money.NormLemma.qp 255 0)) _ q242
   let q244 := Money.scale 2000 q168 + q216
   let q245 := q229 + q244
   let q246 := q245 + q219
   have q247 := Money.payLe _ _ _ _ _ _ (@Money.payLeft 128000 _ _ _ _ (@Money.payLeft 128000 _ _ _ _ q185)) (Money.payLeft _ _ _ q246 _ q243) (Money.Translate.yes _ _ q62 ht)
   have q248 := Money.payLeft _ _ _ (Money.scale 128000 (Money.NormLemma.qp 255 0)) _ (Money.payLeaf 0 226490414004 1)
   let q249 := q160 + q231
   have q250 := Money.payLeft _ _ _ q246 _ (Money.payLeft _ _ _ q249 _ q248)
   let q251 := Money.scale 0 1 + Money.scale 128000 (Money.NormLemma.qp 255 0) + q249 + q246
   have q252 := Money.payScale 32677884 6931 q251 (Money.scale 226490414004 1 + Money.scale 128000 (Money.NormLemma.qp 255 0) + q249 + q246) 1 q250
   have q253 := Money.payRight _ _ _ (Money.scale 0 1 + Money.scale 128000 (Money.NormLemma.qp 255 0)) _ (@Money.payRight 326778840000 q231 _ q160 _ (@Money.payRight 326778840000 _ _ q162 _ (@Money.payLeaf 326778971000 326778840000 _)))
   let q254 := Money.scale 0 1 + Money.scale 128000 (Money.NormLemma.qp 255 0) + (q160 + (q162 + Money.scale 653557811000 (log (Money.NormLemma.qp 1 0)))) + q246
   have q255 := Money.payScale 32677884 10000 q251 q254 (log (Money.NormLemma.qp 1 0)) (Money.payLeft _ _ _ q246 _ q253)
   have q256 := Money.payLt _ _ _ _ _ _ q252 q255 Money.LogConst.lower
   have q257 := Money.payLeaf 326778841000 326778970000 (log (Money.NormLemma.qp 1 0))
   have q258 := Money.payRight _ _ _ q160 _ (Money.payRight _ _ _ q162 _ q257)
   have q259 := Money.payRight _ _ _ (Money.scale 0 1 + Money.scale 128000 (Money.NormLemma.qp 255 0)) _ q258
   let q260 := q160 + (q162 + Money.scale 326778841000 (log (Money.NormLemma.qp 1 0)))
   let q261 := Money.scale 0 1 + Money.scale 128000 (Money.NormLemma.qp 255 0) + q260 + q246
   have q262 := Money.payScale 32677897 10000 q261 q254 (log (Money.NormLemma.qp 1 0)) (Money.payLeft _ _ _ q246 _ q259)
   have q263 := Money.payLeft _ _ _ (Money.scale 128000 (Money.NormLemma.qp 255 0)) _ (Money.payLeaf 0 226523182004 1)
   have q264 := Money.payLeft _ _ _ q246 _ (Money.payLeft _ _ _ q260 _ q263)
   let q265 := Money.scale 226523182004 1 + Money.scale 128000 (Money.NormLemma.qp 255 0) + q260
   have q266 := Money.payScale 32677897 6932 q261 (q265 + q246) 1 q264
   have q267 := Money.payLt _ _ _ _ _ _ q262 q266 Money.LogConst.upper
   have q268 := Money.stepLT _ _ _ q247 (Money.stepTT _ _ _ q256 q267)
   have q269 := Money.payLeft _ _ _ q244 _ (Money.payLeaf 0 1000 q166)
   let q270 := q173 + q218
   have q271 := Money.payLeft 1000 q245 (q167 + q244) q270 q166 q269
   have q273 := Money.payLeft _ _ _ q216 _ (Money.payLeaf 1000 1000 q168)
   have q274 := Money.payLeft _ _ _ q270 _ (Money.payRight _ _ _ q167 _ q273)
   have q275 := Money.payLeaf 326778841000 1000 (log (Money.NormLemma.qp 1 0))
   have q276 := Money.payRight _ _ _ q160 _ (Money.payRight _ _ _ q162 _ q275)
   have q277 := Money.payRight _ _ _ (Money.scale 226523182004 1 + Money.scale 128000 (Money.NormLemma.qp 255 0)) _ q276
   let q278 := q221 + q270
   let q279 := Money.scale 226523182004 1 + Money.scale 128000 (Money.NormLemma.qp 255 0) + (q160 + (q162 + Money.scale 326778842000 (log (Money.NormLemma.qp 1 0))))
   have q280 := Money.payScale 1000 1 (q265 + q278) (q279 + q278) (log (Money.NormLemma.qp 1 0)) (Money.payLeft _ _ _ q278 _ q277)
   have q281 := Money.payRight _ _ _ q209 _ (Money.payLeaf 0 1000 q176)
   have q282 := Money.payRight _ _ _ q221 _ (Money.payRight _ _ _ q173 _ q281)
   have q283 := Money.payPlus _ _ _ _ _ _ q280 (Money.payRight _ _ _ q279 _ q282)
   have q284 := Money.Bridge.dyadic _ _ _ (Money.Bridge.right q175) 1
   have q289 := fun (q285 : 0 < Money.NormLemma.qp 1 0 * q165) => have q288 := (fun (q286 : q165 ≤ 0) => Money.absurdLe _ _ (@Money.DB.Same.np q165 _ (@Money.DB.scaleSame 1 0 q165) q286) q285 :); (Money.refuteLe _ _ q288 :)
   let q291 : ℝ := Nat.cast b + 1
   let q296 := Money.scale 2 q175
   have q297 := Money.payLeft _ _ _ q296 _ (Money.payLeaf 0 1 q291)
   have q298 := Money.payRight _ _ _ (Money.scale 2 (Nat.cast b)) _ q297
   let q299 := Money.scale 1 q165
   let q300 := Money.scale 1 1 + q299
   let q301 := Money.scale 0 q291
   let q302 := q301 + q296
   have q303 := Money.payLeft _ _ _ q302 _ (Money.payLeaf 2 1 (Nat.cast b))
   have q304 := Money.payLeft _ _ _ (Money.scale 3 (Nat.cast b) + q302) _ (Money.payLeft _ _ _ q299 _ (Money.payLeaf 1 1 1))
   have q305 := Money.payPlus _ _ _ _ _ _ (Money.payRight _ _ _ q300 _ q303) q304
   have q307 := Money.payRight _ _ _ q301 _ (Money.payLeaf 2 2 q175)
   have q308 := Money.payRight _ _ _ (Money.scale 1 (Nat.cast b)) _ q307
   have q309 := Money.payRight _ _ _ (Money.scale 2 1 + q299) _ q308
   let q311 := q301 + Money.scale 4 q175
   let q312 := Money.scale 1 (Nat.cast b) + q311
   have q313 := Money.payLeft _ _ _ q312 _ (Money.payLeft _ _ _ q299 _ (Money.payLeaf 1 1 1))
   have q314 := Money.payLeft _ _ _ q311 _ (Money.payLeaf 1 1 (Nat.cast b))
   let q315 := Money.scale 2 (Nat.cast b) + q311
   have q316 := Money.payRight 1 q312 q315 q300 (Nat.cast b) q314
   let q317 := Money.scale 2 (Nat.cast b) + q302
   have q318 := Money.payScale 1 2 (q300 + q317) (q300 + q315) q175 (@Money.payRight 2 _ q315 q300 q175 (@Money.payRight 2 q302 q311 _ q175 q307))
   have q319 := Money.payRight _ _ _ (Money.scale 1 1) _ (Money.payLeaf 1 1 q165)
   have q325 := fun (q290 : q291 = q291) (q292 : Nat.cast b = q175) (q293 : @LE.le ℝ _ 1 (Nat.cast b)) (q294 : q165 ≤ q291) => have q306 := (Money.payLe _ _ _ _ _ _ (Money.payRight _ _ _ q300 _ q298) q305 (Money.weakenEq _ _ q290) :);
     have q310 := (Money.payLe _ _ _ _ _ _ (@Money.payRight 2 _ _ _ _ (@Money.payLeft 2 _ _ q302 _ (@Money.payLeaf 1 2 _))) q309 (Money.weakenEq _ _ q292) :); have q324 := (fun (q295 : q296 < q165) =>
     have q320 := (Money.payLt _ _ _ _ _ _ q318 (Money.payLeft _ _ _ q317 _ q319) q295 :); have q321 := (Money.stepTL _ _ _ q320 (@Money.payLe 1 _ _ _ q165 q291 (Money.payLeft _ _ _ q317 _ q319) (Money.payRight _ _ _ q300 _ q298) q294) :);
     have q322 := (Money.stepLT _ _ _ (Money.payLe _ _ _ _ _ _ q313 q316 q293) q321 :); have q323 := (Money.stepLT _ _ _ (Money.stepLL _ _ _ q306 q310) q322 :); (Money.crash _ q323 :) :); (Money.refuteLt _ _ q324 :)
   have q326 := Money.NormLemma.co₂ HPow.hPow _ _ _ _ (Money.NormLemma.rr (Nat.cast t)) (Money.NormLemma.qp_nat 127)
   have q327 := Money.NormLemma.tr _ _ _ q326 (Money.NormLemma.rpnat (Nat.cast t) 127)
   have q328 := Money.NormLemma.tr _ _ _ (Money.Translate.rpowN (Nat.cast t) 128) q327
   have q329 := Money.NormLemma.tr _ _ _ (Money.Translate.npow t 128) q328
   have q330 := Money.Translate.n_eq _ _ _ _ (Money.NormLemma.rr (Nat.cast b)) q329
   have q331 := Money.Translate.nWhole _ _ (Money.NormLemma.rr (Nat.cast b))
   have q332 := Money.flipEq _ _ (Money.Translate.yes _ _ q330 hb)
   have q333 := Money.stepTL _ _ _ (Money.DB.evenPos _ 128 q63) q332
   have q334 := Money.NormLemma.co₂ HAdd.hAdd _ _ _ 1 (Money.NormLemma.rr (Nat.cast b)) (Money.NormLemma.qp_nat 0)
   have q335 := Money.NormLemma.tr _ _ _ (Money.Translate.nadd b 1) q334
   have q336 := Money.Translate.n_le _ _ _ _ (Money.NormLemma.rr q165) q335
   have q337 := Money.protectCut _ q325 (Money.NormLemma.rr q291) (Money.Translate.yes _ _ q330 hb) (Money.Translate.unitP _ q331 q333) (Money.Translate.yes _ _ q336 (@initial_le b))
   have q340 := Money.payRight _ _ _ (Money.scale 226523182004 1 + Money.scale 128000 (Money.NormLemma.qp 255 0)) _ (@Money.payRight 128000 _ q163 q160 _ (@Money.payRight 128000 _ _ q162 _ (@Money.payLeaf 326778842000 128000 _)))
   let q341 := q173 + q210
   let q342 := q171 + q341
   have q343 := Money.payScale 128000 1 (q279 + q342) (q182 + q342) (log (Money.NormLemma.qp 1 0)) (Money.payLeft _ _ _ q342 _ q340)
   have q344 := Money.payRight _ _ _ q182 _ (@Money.payRight 128000 q341 _ q171 _ (@Money.payRight 128000 q210 q178 q173 _ q204))
   have q345 := Money.Bridge.dyadic _ _ _ (Money.Bridge.right q174) 1
   let q348 : ℝ := Nat.cast t + 1
   let q354 := Money.scale 2 q348
   let q355 := q354 + (Money.scale 2 q174 + Money.scale 2580000 (log (Money.NormLemma.qp 1 0)))
   let q356 := Money.scale 1788200 1 + (Money.scale 1 (Money.NormLemma.qp 255 0) + Money.scale 2 (Nat.cast t)) + q355
   have q357 := Money.payScale 1 256 q356 (Money.scale 1788456 1 + (Money.scale 1 (Money.NormLemma.qp 255 0) + Money.scale 2 (Nat.cast t)) + q355) 1 (@Money.payLeft 256 _ _ _ _ (@Money.payLeft 256 _ _ _ _ (@Money.payLeaf 1788200 256 _)))
   have q358 := Money.payLeft _ _ _ (Money.scale 2 (Nat.cast t)) _ (Money.payLeaf 1 1 (Money.NormLemma.qp 255 0))
   have q359 := Money.payRight _ _ _ (Money.scale 1788200 1) _ q358
   have q360 := Money.payScale 1 1 q356 (Money.scale 1788200 1 + (Money.scale 2 (Money.NormLemma.qp 255 0) + Money.scale 2 (Nat.cast t)) + q355) (Money.NormLemma.qp 255 0) (Money.payLeft _ _ _ q355 _ q359)
   have q362 := Money.payRight _ _ _ (Money.scale 2 (Money.NormLemma.qp 255 0)) _ (Money.payLeaf 0 2 (Nat.cast t))
   have q363 := Money.payRight _ _ _ (Money.scale 1788198 1) _ q362
   have q364 := Money.payPlus _ _ _ _ _ _ (Money.payLeft _ _ _ q355 _ q363) (@Money.payLeft 2 _ _ q355 _ (@Money.payLeft 2 _ _ _ _ (@Money.payLeaf 1788198 2 _)))
   have q366 := Money.payLeft _ _ _ (Money.scale 2580000 (log (Money.NormLemma.qp 1 0))) _ (Money.payLeaf 2 2 q174)
   have q367 := Money.payRight _ _ _ (Money.scale 1788198 1 + (Money.scale 2 (Money.NormLemma.qp 255 0) + Money.scale 0 (Nat.cast t))) _ (Money.payRight _ _ _ q354 _ q366)
   have q370 := Money.payRight _ _ _ (Money.scale 1 (Money.NormLemma.qp 255 0)) _ (Money.payLeaf 0 1 (Nat.cast t))
   have q371 := Money.payRight _ _ _ (Money.scale 1788198 1) _ q370
   let q372 := q354 + (Money.scale 4 q174 + Money.scale 2580000 (log (Money.NormLemma.qp 1 0)))
   let q374 := Money.scale 1 (Money.NormLemma.qp 255 0) + Money.scale 1 (Nat.cast t)
   let q375 := Money.scale 0 1 + q374
   let q376 := q375 + q372
   have q377 := Money.payScale 258 6931 q376 (Money.scale 1788198 1 + q374 + q372) 1 (@Money.payLeft 1788198 _ _ q372 _ (@Money.payLeft 1788198 _ _ _ _ (@Money.payLeaf 0 1788198 _)))
   have q378 := Money.payLeaf 2580000 2580000 (log (Money.NormLemma.qp 1 0))
   have q379 := Money.payRight _ _ _ q354 _ (Money.payRight _ _ _ (Money.scale 4 q174) _ q378)
   have q380 := Money.payScale 258 10000 q376 (q375 + (q354 + (Money.scale 4 q174 + Money.scale 5160000 (log (Money.NormLemma.qp 1 0))))) (log (Money.NormLemma.qp 1 0)) (Money.payRight _ _ _ q375 _ q379)
   let q382 := Money.scale 1788456 1 + q374
   let q383 := q382 + q372
   have q384 := Money.payScale 258 6932 q376 q383 1 (@Money.payLeft 1788456 q375 _ q372 _ (@Money.payLeft 1788456 _ _ q374 _ (@Money.payLeaf 0 1788456 _)))
   have q385 := Money.payRight _ _ _ (Money.scale 1 (Money.NormLemma.qp 255 0)) _ (Money.payLeaf 1 1 (Nat.cast t))
   have q386 := Money.payRight _ _ _ (Money.scale 1788456 1) _ q385
   have q391 := fun (q346 : Money.scale 1 (Money.NormLemma.qp 255 0) = Money.scale 256 1) (q347 : q348 = q348) (q349 : q348 ≤ q174) (q350 : Money.NormLemma.qp 255 0 ≤ Nat.cast t) (q351 : Money.scale 6931 1 < Money.scale 10000 (log
     (Money.NormLemma.qp 1 0))) (q352 : Money.scale 10000 (log (Money.NormLemma.qp 1 0)) < Money.scale 6932 1) => have q361 := (Money.payLe _ _ _ _ _ _ q357 q360 (Money.flipEq _ _ q346) :); have q365 := (Money.payLe _ _ _ _ _ _ q364
     (@Money.payRight 2 q355 _ _ q348 (@Money.payLeft 2 q354 _ _ q348 (@Money.payLeaf 2 2 q348))) (Money.flipEq _ _ q347) :); have q368 := (Money.payLe _ _ _ _ _ _ (@Money.payRight 2 q355 _ _ q348 (@Money.payLeft 2 q354 _ _ q348
     (@Money.payLeaf 2 2 q348))) q367 q349 :); have q369 := (Money.stepLL _ _ _ q361 (Money.stepLL _ _ _ q365 q368) :); have q373 := (Money.payLe _ _ _ _ _ _ (@Money.payLeft 1 _ _ _ _ (@Money.payRight 1 _ _ _ _ (@Money.payLeft 1 _ _ _ _
     (Money.payLeaf 1 1 (Money.NormLemma.qp 255 0))))) (Money.payLeft _ _ _ q372 _ q371) q350 :); have q381 := (Money.stepLT _ _ _ q373 (Money.payLt _ _ _ _ _ _ q377 q380 q351) :); have q390 := (fun
     (q353 : Money.scale 2 q174 < Nat.cast t) => have q387 := (Money.payLt _ _ _ _ _ _ (@Money.payScale 1 2 _ q383 q174 (@Money.payRight 2 q355 q372 q382 q174 (Money.payRight _ _ _ q354 _ q366))) (Money.payLeft _ _ _ q355 _ q386) q353 :);
     have q388 := (Money.stepTT _ _ _ (Money.payLt _ _ _ _ _ _ q380 q384 q352) q387 :); have q389 := (Money.stepLT _ _ _ q369 (Money.stepTT _ _ _ q381 q388) :); (Money.crash _ q389 :) :); (Money.refuteLt _ _ q390 :)
   have q392 := Money.protectCut _ q391 (Money.DB.qVal 255 0) (Money.NormLemma.rr q348) (add_one_le_exp (Nat.cast t)) (Money.Translate.yes _ _ q62 ht) Money.LogConst.lower Money.LogConst.upper
   have q393 := Money.Bridge.cmpLe _ _ _ (Money.Bridge.right (Nat.cast t)) _ (Money.scale 2 q174) _ q345 q63 q392
   have q394 := Money.payLe _ _ _ _ _ _ (@Money.payRight 128000 _ _ q279 q82 (@Money.payLeft 128000 q171 q221 _ q82 (Money.payRight 128000 q170 q217 q167 q82 q215))) (Money.payPlus _ _ _ _ _ _ q343 q344) q393
   have q397 := fun (q158 : ¬Nat.cast q152 ≤ rexp q145) => have q237 := (Money.refuteLe _ _ (Money.Translate.no _ _ q236 q158) :); have q238 := (Money.stepLT _ _ _ (Money.relax _ _ (exp_pos q161)) q237 :);
     have q239 := (Money.payLe _ _ _ _ _ _ q225 q233 (Money.weakenEq _ _ (Money.DB.mulLogP _ _ q238)) :); have q240 := (Money.stepLL _ _ _ q212 (Money.stepLL _ _ _ q224 q239) :); have q241 := (Money.stepLL _ _ _
     (Money.stepLL _ _ _ q189 q203) q240 :); have q272 := (Money.payLt _ _ _ _ _ _ (@Money.payRight 1000 _ q246 q265 q172 (@Money.payRight 1000 _ q219 q245 q172 (@Money.payLeft 1000 q173 q205 q218 q172 (Money.payLeaf 1000 1000 q172))))
     (Money.payRight _ _ _ q265 _ q271) (@Money.DB.logPosLt _ _ (exp_pos q161) q237) :); have q338 := (Money.Bridge.cmpLe _ _ _ (Money.Bridge.right q165) _ q296 _ q284 (Money.protectCut _ q289 q238) q337 :);
     have q339 := (Money.payLe _ _ _ _ _ _ (Money.payRight _ _ _ q265 _ q274) q283 q338 :); have q395 := (Money.stepTL _ _ _ q272 (Money.stepLL _ _ _ q339 q394) :); have q396 := (Money.stepLT _ _ _ q241 (Money.stepTT _ _ _ q268 q395) :);
     (Money.crash _ q396 :)
   have q398 := @pow_le_pow_left₀ _ _ _ _ _ q154 q155 q157 (Classical.byContradiction q397) (Nat.card I)
   have q399 := Eq.mpr (id q148) (Eq.mpr (id q151) (Eq.mpr (id q153) q398))
   have q400 := @potential _ _ q1 q55 (@Pi.finite _ _ qi1 (fun (q56 : I) => q59)) (fun k ij => (k ij.1).1.val ij.2) (fun k ij => (k ij.1).2) _ _ (Classical.byContradiction q80) (Classical.byContradiction q143) (Eq.mpr (id q146) (id (Eq.mpr
     (id q147) q399)))
   let q403 : ℝ := Nat.cast (Nat.card I)
   have q404 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q413 := Nat.cast t * q403
   let q414 := Money.NormLemma.qp 255 0 * q413
   let q415 := Money.scale 512 q413
   have q416 := Money.payRight _ _ _ q415 _ (Money.payLeaf 0 2 q414)
   let q419 := q66 ^ 2
   let q420 := Nat.cast b * q403
   let q421 := q419 * q420
   let q422 := Money.scale 1 q421
   let q423 := Money.NormLemma.qp 0 1 * q421
   let q424 := Money.scale 2 q423
   let q425 := q414 + q423
   let q426 := Money.scale 2 q425
   let q427 := q424 + q426
   let q428 := q422 + q427
   let q430 := Money.scale 0 q414
   let q432 := Money.scale 2 q414
   let q440 := Money.scale 0 q423
   let q441 := q440 + q426
   let q443 := Money.scale 2 q421
   let q447 := Money.scale 0 q425
   have q448 := Money.payLeft _ _ _ q447 _ (Money.payLeaf 0 2 q423)
   let q449 := Money.scale 1024 q413 + q432
   have q458 := Money.NormLemma.tr _ _ _ (Money.Translate.rpowN q61 2) (@Money.NormLemma.tr _ _ q419 (@Money.NormLemma.co₂ _ q61 q66 _ _ q76 (@Money.NormLemma.qp_nat 1)) (@Money.NormLemma.rpnat q66 1))
   have q459 := Money.NormLemma.tr _ _ _ (Money.Translate.nmul (Nat.card I) b) (Money.NormLemma.ticomm q403 (Nat.cast b))
   have q460 := Money.NormLemma.co Inv.inv _ _ (Money.NormLemma.qp_nat 1)
   have q461 := Money.NormLemma.tr _ _ _ q460 (Money.NormLemma.qp_inv 1 0)
   have q462 := Money.NormLemma.co₂ HMul.hMul _ _ _ _ (Money.NormLemma.co₂ HMul.hMul _ _ _ _ q458 q459) q461
   have q463 := Money.NormLemma.ticomm q421 (Money.NormLemma.qp 0 1)
   have q464 := Money.NormLemma.tr _ _ _ (@Money.Translate.rdiv _ _) (Money.NormLemma.tr _ _ _ q462 q463)
   have q465 := Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ (@Money.NormLemma.tr _ _ q414 (@Money.NormLemma.co₂ _ q403 q403 q145 q161 (@Money.NormLemma.rr q403) q235) (@Money.NormLemma.tr _ _ q414 (@Money.NormLemma.ticomm q403 q161)
     (@Money.NormLemma.tiass _ _ q403))) q464
   have q470 := Money.DB.Same.pos (Money.DB.invSame q65) (Money.DB.evenPos _ 32 q63)
   have q471 := Money.DB.Same.nn (Money.DB.invSame (Nat.cast t ^ 16)) (Money.DB.evenNN (Nat.cast t) 8)
   have q472 := Money.DB.mulNN _ _ q471 (Money.Translate.nn _ _ q459)
   have q473 := Money.Translate.rdiv (Nat.cast (Nat.card I * b)) (Nat.cast t ^ 16)
   have q474 := Money.NormLemma.co₂ HPow.hPow _ _ _ _ (Money.NormLemma.rr (Nat.cast t)) (Money.NormLemma.qp_nat 15)
   have q475 := Money.NormLemma.tr _ _ _ q474 (Money.NormLemma.rpnat (Nat.cast t) 15)
   have q476 := Money.NormLemma.tr _ _ _ (Money.Translate.rpowN (Nat.cast t) 16) q475
   have q477 := Money.NormLemma.co₂ HMul.hMul _ _ _ _ q459 (Money.NormLemma.co Inv.inv _ _ q476)
   let q478 : ℝ := (Nat.cast t ^ 16)⁻¹
   have q479 := Money.NormLemma.tr _ _ _ q477 (Money.NormLemma.ticomm q420 q478)
   let q483 := q443 + q427
   let q488 := q478 * q420
   let q489 := log q488
   let q491 := log q478
   let q492 := log q420
   let q493 := log (Nat.cast b)
   let q494 := log q403
   let q495 := log q414
   let q496 := log q413
   let q499 := log (Nat.cast t ^ 16)
   let q500 := Money.scale 1 (log (Money.NormLemma.qp 1 0)) + q495
   let q519 := log q419
   have q526 := Money.payLeft _ _ _ q91 _ (Money.payLeaf 0 625 q499)
   let q527 := Money.scale 625 q491
   let q528 := Money.scale 625 q489
   let q529 := q527 + q528
   let q530 := Money.scale 625 q492
   let q531 := Money.scale 10000 (log 1) + q530
   let q532 := Money.scale 384365536 1 + Money.scale 554560625 (log (Money.NormLemma.qp 1 0)) + q531
   have q533 := Money.payRight _ _ _ q532 _ (Money.payLeft _ _ _ q529 _ q526)
   let q534 := q84 + Money.scale 1250 q86
   let q538 := Money.scale 625 q519
   let q539 := Money.scale 10000 (log (Money.NormLemma.qp 255 0)) + q538
   let q540 := log q421
   let q541 := Money.scale 625 q540
   let q542 := log q423
   let q543 := Money.scale 625 q542
   let q544 := q543 + Money.scale 625 (log (Money.NormLemma.qp 0 1))
   let q545 := q541 + q544
   let q546 := q539 + q545
   let q548 := Money.scale 0 q499
   have q549 := Money.payRight _ _ _ q548 _ (Money.payLeaf 20000 10000 q82)
   have q550 := Money.payRight _ _ _ q532 _ (Money.payLeft _ _ _ q529 _ q549)
   let q551 := Money.scale 30000 q82
   have q554 := Money.payLeft _ _ _ q551 _ (Money.payLeaf 0 625 q499)
   have q555 := Money.payRight _ _ _ q532 _ (Money.payLeft _ _ _ q529 _ q554)
   have q557 := Money.payLeft _ _ _ q528 _ (Money.payLeaf 625 625 q491)
   let q558 := Money.scale 625 q499
   let q559 := q558 + q551
   have q560 := Money.payRight _ _ _ q532 _ (Money.payRight _ _ _ q559 _ q557)
   have q562 := Money.payRight _ _ _ q558 _ (Money.payLeaf 10000 20000 q82)
   let q563 := Money.scale 1250 q491 + q528
   have q564 := Money.payRight _ _ _ q532 _ (Money.payLeft _ _ _ q563 _ q562)
   let q565 := q558 + Money.scale 10000 q82
   let q566 := q565 + q563
   let q567 := q532 + q566
   have q571 := Money.payRight _ _ _ (Money.scale 1250 q83) _ (Money.payLeaf 625 625 q86)
   have q573 := Money.payLeft _ _ _ q87 _ (Money.payLeaf 625 625 q83)
   let q580 := Money.scale 10000 (log (Money.NormLemma.qp 255 0)) + Money.scale 0 q519
   let q581 := q580 + q545
   let q583 := q84 + Money.scale 1875 q86
   have q588 := Money.payLeft _ _ _ q530 _ (Money.payLeaf 10000 9375 (log 1))
   have q589 := Money.payRight _ _ _ (Money.scale 384365536 1 + Money.scale 554560625 (log (Money.NormLemma.qp 1 0))) _ q588
   have q592 := Money.payLeaf 0 625 (log (Money.NormLemma.qp 0 1))
   have q593 := Money.payRight _ _ _ q541 _ (Money.payRight _ _ _ q543 _ q592)
   have q596 := Money.payLeft _ _ _ q530 _ (Money.payLeaf 19375 625 (log 1))
   have q597 := Money.payRight _ _ _ (Money.scale 384365536 1 + Money.scale 554560625 (log (Money.NormLemma.qp 1 0))) _ q596
   let q598 := q543 + Money.scale 0 (log (Money.NormLemma.qp 0 1))
   let q599 := q541 + q598
   have q602 := Money.payLeaf 554560000 625 (log (Money.NormLemma.qp 1 0))
   have q603 := Money.payRight _ _ _ (Money.scale 384365536 1) _ q602
   have q604 := Money.payLeft _ _ _ (Money.scale 20000 (log 1) + q530) _ q603
   have q608 := Money.payLeaf 554480000 80000 (log (Money.NormLemma.qp 1 0))
   have q609 := Money.payRight _ _ _ (Money.scale 384365536 1) _ q608
   have q610 := Money.payLeft _ _ _ q566 _ (Money.payLeft _ _ _ q531 _ q609)
   let q611 := Money.scale 384365536 1 + Money.scale 554480000 (log (Money.NormLemma.qp 1 0)) + q531
   let q612 := q611 + q566
   let q613 := Money.scale 384365536 1 + Money.scale 554560000 (log (Money.NormLemma.qp 1 0)) + q531
   have q615 := Money.payLeft _ _ _ q530 _ (Money.payLeaf 10000 10000 (log 1))
   have q616 := Money.payRight _ _ _ (Money.scale 384365536 1 + Money.scale 554560000 (log (Money.NormLemma.qp 1 0))) _ q615
   have q621 := Money.payRight _ _ _ q84 _ (Money.payLeaf 1250 625 q86)
   let q623 := Money.scale 20000 (log (Money.NormLemma.qp 255 0)) + Money.scale 0 q519
   let q624 := q623 + q599
   have q631 := Money.payRight _ _ _ (Money.scale 10000 (log 1)) _ (Money.payLeaf 0 625 q492)
   have q632 := Money.payRight _ _ _ (Money.scale 384365536 1 + Money.scale 554480000 (log (Money.NormLemma.qp 1 0))) _ q631
   let q637 := Money.scale 384365536 1 + Money.scale 554480000 (log (Money.NormLemma.qp 1 0)) + (Money.scale 10000 (log 1) + Money.scale 0 q492)
   have q638 := Money.payRight _ _ _ q637 _ (@Money.payRight 625 q529 _ q565 q489 (@Money.payRight 625 q528 _ q527 q489 (@Money.payLeaf 625 625 q489)))
   have q644 := fun (q639 : 0 < q413) (q640 : @LE.le ℝ _ 0 (Nat.cast t)) => have q643 := (fun (q641 : q403 ≤ 0) => Money.absurdLe _ _ (Money.DB.mulNB _ _ q640 q641) q639 :); (Money.refuteLe _ _ q643 :)
   have q648 := Money.payRight _ _ _ q623 _ (@Money.payLeft 625 _ q541 q598 q540 (@Money.payLeaf 0 625 q540))
   let q649 := q527 + Money.scale 1250 q489
   let q650 := q565 + q649
   let q651 := q637 + q650
   have q653 := Money.payRight _ _ _ (Money.scale 20000 (log (Money.NormLemma.qp 255 0))) _ (Money.payLeaf 0 625 q519)
   let q654 := Money.scale 0 q540
   have q658 := Money.payLeft _ _ _ (Money.scale 0 (log (Money.NormLemma.qp 0 1))) _ (Money.payLeaf 0 625 q542)
   let q659 := Money.scale 20000 (log (Money.NormLemma.qp 255 0)) + q538
   have q660 := Money.payRight _ _ _ q659 _ (Money.payRight _ _ _ q654 _ q658)
   let q661 := q611 + q650
   let q663 := Money.scale 0 q542
   have q664 := Money.payRight _ _ _ q654 _ (Money.payRight _ _ _ q663 _ q592)
   let q666 := q663 + Money.scale 625 (log (Money.NormLemma.qp 0 1))
   have q667 := Money.payLeft _ _ _ q666 _ (Money.payLeaf 0 625 q540)
   have q673 := Money.payLeft _ _ _ (Money.scale 554480000 (log (Money.NormLemma.qp 1 0))) _ (Money.payLeaf 0 384365536 1)
   have q674 := Money.payLeft _ _ _ q650 _ (Money.payLeft _ _ _ q531 _ q673)
   let q675 := q541 + q666
   have q679 := Money.payLeaf 554480000 554560000 (log (Money.NormLemma.qp 1 0))
   have q680 := Money.payLeft _ _ _ q531 _ (Money.payRight _ _ _ (Money.scale 0 1) _ q679)
   have q684 := Money.payLeaf 554560000 554480000 (log (Money.NormLemma.qp 1 0))
   have q685 := Money.payLeft _ _ _ q531 _ (Money.payRight _ _ _ (Money.scale 0 1) _ q684)
   let q690 := q613 + q650
   have q693 := Money.payLeaf 10000 10000 (log (Money.NormLemma.qp 255 0))
   have q694 := Money.payLeft _ _ _ q675 _ (Money.payLeft _ _ _ q538 _ q693)
   have q696 := Money.payRight _ _ _ q558 _ (Money.payLeaf 10000 10000 q82)
   have q697 := Money.payRight _ _ _ q613 _ (Money.payLeft _ _ _ q649 _ q696)
   let q698 := q539 + q675
   have q701 := Money.payRight _ _ _ q527 _ (Money.payLeaf 625 625 q489)
   let q702 := q558 + q91
   have q703 := Money.payRight _ _ _ q613 _ (Money.payRight _ _ _ q702 _ q701)
   let q704 := q702 + q529
   let q705 := q613 + q704
   let q711 := q532 + q704
   have q713 := Money.payLeft _ _ _ (Money.scale 625 (log (Money.NormLemma.qp 0 1))) _ (Money.payLeaf 0 625 q542)
   have q714 := Money.payRight 625 q675 q545 q539 q542 (Money.payRight 625 q666 q544 q541 q542 q713)
   let q750 := Money.scale 10000 q491
   let q751 := Money.scale 1280000 q82 + q750
   have q752 := Money.payLeft _ _ _ q751 _ (Money.payLeaf 0 10000 q499)
   let q753 := Money.scale 10000 q493
   let q754 := Money.scale 10000 q494
   let q755 := q753 + q754
   let q756 := Money.scale 10000 q492
   let q757 := Money.scale 780000 (log 1) + q756
   let q758 := Money.scale 29932466116 1 + Money.scale 43186370000 (log (Money.NormLemma.qp 1 0)) + q757
   have q759 := Money.payRight _ _ _ q758 _ (Money.payRight _ _ _ q755 _ q752)
   let q760 := Money.scale 10000 q489
   let q761 := Money.scale 10000 q176
   let q762 := Money.scale 10000 q86
   let q763 := Money.scale 10000 q83 + q762
   let q764 := q760 + q761 + q763
   let q767 := Money.scale 10000 q496
   let q768 := Money.scale 10000 q495
   have q771 := Money.payRight _ _ _ q755 _ (@Money.payRight 160000 q751 _ q548 q82 (@Money.payLeft 160000 _ _ q750 q82 (@Money.payLeaf 1280000 160000 q82)))
   let q773 := Money.scale 1440000 q82
   let q774 := q773 + q750
   let q775 := q548 + q774
   have q778 := Money.payLeft _ _ _ q774 _ (Money.payLeaf 0 10000 q499)
   let q779 := Money.scale 10000 q499
   have q780 := Money.payRight 10000 q775 (q779 + q774) q755 q499 q778
   have q782 := Money.payRight _ _ _ q773 _ (Money.payLeaf 10000 10000 q491)
   have q783 := Money.payRight _ _ _ q755 _ (Money.payRight _ _ _ q779 _ q782)
   let q786 := Money.scale 20000 q491
   have q787 := Money.payLeft _ _ _ q786 _ (Money.payLeaf 160000 1280000 q82)
   have q788 := Money.payRight _ _ _ q755 _ (Money.payRight _ _ _ q779 _ q787)
   let q790 := q758 + (q755 + (q779 + (Money.scale 160000 q82 + q786)))
   have q794 := Money.payLeft _ _ _ q762 _ (Money.payLeaf 0 10000 q83)
   let q795 := q760 + Money.scale 20000 q176
   have q797 := Money.payRight _ _ _ q755 _ (@Money.payRight 320000 _ _ q779 q82 (@Money.payLeft 320000 _ _ q786 q82 (@Money.payLeaf 160000 320000 q82)))
   let q800 := q755 + (q779 + (Money.scale 480000 q82 + q786))
   let q801 := q758 + q800
   have q807 := Money.payLeft _ _ _ q756 _ (Money.payLeaf 780000 780000 (log 1))
   have q808 := Money.payRight 780000 q757 (Money.scale 1560000 (log 1) + q756) (Money.scale 29932466116 1 + Money.scale 43186370000 (log (Money.NormLemma.qp 1 0))) (log 1) q807
   let q809 := q795 + (Money.scale 10000 q83 + Money.scale 20000 q86)
   have q813 := Money.payLeaf 43180130000 6240000 (log (Money.NormLemma.qp 1 0))
   have q814 := Money.payRight _ _ _ (Money.scale 29932466116 1) _ q813
   have q815 := Money.payLeft _ _ _ q800 _ (Money.payLeft _ _ _ q757 _ q814)
   let q816 := Money.scale 29932466116 1 + Money.scale 43180130000 (log (Money.NormLemma.qp 1 0)) + q757
   let q817 := q816 + q800
   have q819 := Money.payLeaf 790000 780000 (log (Money.NormLemma.qp 255 0))
   have q820 := Money.payRight _ _ _ q767 _ (Money.payRight _ _ _ q768 _ q819)
   let q823 := q768 + Money.scale 1570000 (log (Money.NormLemma.qp 255 0))
   let q824 := q767 + q823
   let q830 := q795 + q763
   have q836 := Money.payRight _ _ _ q755 _ (@Money.payRight 10000 _ _ q779 q82 (@Money.payLeft 10000 _ _ q786 q82 (@Money.payLeaf 480000 10000 q82)))
   let q837 := Money.scale 0 q496
   have q840 := Money.payRight _ _ _ q753 _ (Money.payLeaf 10000 10000 q494)
   let q841 := q779 + (Money.scale 490000 q82 + q786)
   have q842 := Money.payRight _ _ _ q816 _ (Money.payLeft _ _ _ q841 _ q840)
   have q847 := Money.payLeft _ _ _ (Money.scale 1570000 (log (Money.NormLemma.qp 255 0))) _ (Money.payLeaf 0 10000 q495)
   let q849 := q816 + (q753 + Money.scale 20000 q494 + q841)
   have q851 := Money.payLeaf 1570000 10000 (log (Money.NormLemma.qp 255 0))
   let q852 := Money.scale 0 q495
   have q853 := Money.payRight _ _ _ q837 _ (Money.payRight _ _ _ q852 _ q851)
   let q855 := q852 + Money.scale 1580000 (log (Money.NormLemma.qp 255 0))
   have q856 := Money.payLeft _ _ _ q855 _ (Money.payLeaf 0 10000 q496)
   have q860 := Money.payRight _ _ _ q816 _ (@Money.payLeft 10000 _ q755 q841 q493 (@Money.payLeft 10000 _ q753 q754 q493 (@Money.payLeaf 0 10000 q493)))
   have q864 := Money.payRight _ _ _ (Money.scale 780000 (log 1)) _ (Money.payLeaf 10000 10000 q492)
   have q865 := Money.payRight _ _ _ (Money.scale 29932466116 1 + Money.scale 43180130000 (log (Money.NormLemma.qp 1 0))) _ q864
   let q866 := Money.scale 0 q493 + q754
   have q869 := Money.payRight _ _ _ q816 _ (@Money.payRight 10000 _ q841 q866 q491 (@Money.payRight 10000 _ _ q779 q491 (@Money.payRight 10000 q750 q786 _ q491 (Money.payLeaf 10000 10000 q491))))
   let q872 := q866 + (q779 + (Money.scale 490000 q82 + q750))
   let q873 := q816 + q872
   have q875 := Money.payLeft _ _ _ (Money.scale 43180130000 (log (Money.NormLemma.qp 1 0))) _ (Money.payLeaf 0 29932466116 1)
   have q876 := Money.payLeft _ _ _ q872 _ (Money.payLeft _ _ _ q757 _ q875)
   let q877 := Money.scale 20000 q489
   let q878 := q877 + Money.scale 20000 q176 + q763
   have q882 := Money.payLeaf 43180130000 43186360000 (log (Money.NormLemma.qp 1 0))
   have q883 := Money.payLeft _ _ _ q757 _ (Money.payRight _ _ _ (Money.scale 0 1) _ q882)
   have q889 := Money.payLeaf 43186360000 43180130000 (log (Money.NormLemma.qp 1 0))
   have q890 := Money.payLeft _ _ _ q757 _ (Money.payRight _ _ _ (Money.scale 0 1) _ q889)
   have q894 := Money.payLeft _ _ _ (Money.scale 43186360000 (log (Money.NormLemma.qp 1 0))) _ (Money.payLeaf 0 29932466116 1)
   have q895 := Money.payLeft _ _ _ q872 _ (Money.payLeft _ _ _ q757 _ q894)
   let q896 := Money.scale 29932466116 1 + Money.scale 43186360000 (log (Money.NormLemma.qp 1 0)) + q757
   let q897 := q896 + q872
   have q899 := Money.payLeaf 790000 790000 (log (Money.NormLemma.qp 255 0))
   have q900 := Money.payRight _ _ _ q767 _ (Money.payRight _ _ _ q852 _ q899)
   have q902 := Money.payRight _ _ _ q866 _ (@Money.payRight 790000 _ q751 q779 q82 (@Money.payLeft 790000 _ _ q750 q82 (@Money.payLeaf 490000 790000 q82)))
   let q903 := q767 + (q852 + Money.scale 790000 (log (Money.NormLemma.qp 255 0)))
   let q909 := q779 + q751
   have q911 := Money.payLeft _ _ _ q754 _ (Money.payLeaf 0 10000 q493)
   have q912 := Money.payRight _ _ _ q896 _ (Money.payLeft _ _ _ q909 _ q911)
   have q914 := Money.payLeft _ _ _ q761 _ (Money.payLeaf 10000 10000 q489)
   let q916 := q755 + q909
   let q917 := q896 + q916
   have q921 := Money.payLeaf 43186360000 10000 (log (Money.NormLemma.qp 1 0))
   have q922 := Money.payRight _ _ _ (Money.scale 29932466116 1) _ q921
   have q923 := Money.payLeft _ _ _ q916 _ (Money.payLeft _ _ _ q757 _ q922)
   let q925 := q758 + q916
   have q940 := Money.payLeft _ _ _ q447 _ (Money.payLeaf 2 2 q423)
   let q941 := Money.scale 4 q414
   let q947 := Money.scale 4 q423
   let q948 := q947 + q447
   have q949 := Money.payRight _ _ _ q947 _ (Money.payLeaf 0 2 q425)
   let q950 := q947 + q426
   have q958 := Money.DB.Same.pos (Money.DB.invSame (Nat.cast t ^ 16)) (Money.DB.evenPos _ 16 q63)
   have q959 := Money.DB.logPosLe _ _ (Money.DB.evenPos _ 128 q63) q332
   have q960 := Money.Translate.nn _ _ (Money.NormLemma.rr (Nat.cast t))
   have q963 := Money.payLeft _ _ _ q427 _ (Money.payLeaf 1 1 q421)
   have q964 := Money.Translate.nn _ _ (Money.NormLemma.rr (Nat.cast b))
   have q970 := fun (q965 : q413 ≤ 0) (q966 : @LT.lt ℝ _ 0 (Nat.cast t)) => have q969 := (fun (q967 : 0 < q403) => Money.absurdLt _ _ (Money.DB.mulPP _ _ q966 q967) q965 :); (Money.refuteLt _ _ q969 :)
   have q980 := fun (q401 : Equiv.Perm (I × Fin b)) (q402 : ∀ (k : I → Initial b × Prop), q61 * gap (fun ij => (k ij.1).1.val ij.2) (fun ij => (k ij.1).2) q401 ≤ q403 * q145 + q61 ^ 2 * Nat.cast (Nat.card (I × Fin b)) / 2) =>
     have q978 := (fun (q405 : I × Fin b → Prop) (q406 : I → Prop) (q407 : ∀ (i : I), Antitone fun j => q405 (i, j)) => let q409 := (gap q405 (fun ij => q406 ij.1) q401 :); have q410 := (@congrArg _ Prop _ _ (fun _a =>
     q409 ≤ Nat.cast _a / Nat.cast t ^ 16) (Nat.card_prod I (Fin b)) :); have q411 := (@congrArg _ Prop _ _ (fun _a => q409 ≤ Nat.cast (Nat.card I * _a) / Nat.cast t ^ 16) (Nat.card_fin b) :); let q417 := (q66 * q409 :);
     let q418 := (Money.scale 2 q417 :); have q429 := (Money.payLeft _ _ _ q428 _ (Money.payRight _ _ _ q418 _ q416) :); let q431 := (q418 + (q415 + q430) + q428 :); let q433 := (q418 + (q415 + q432) :); let q434 := (q433 + q428 :);
     have q435 := (Money.payLeft _ _ _ q428 _ (@Money.payRight 512 _ _ q418 q413 (@Money.payLeft 512 q415 _ q430 q413 (@Money.payLeaf 512 512 q413))) :); let q436 := (q418 + (Money.scale 1024 q413 + q430) :); let q437 := (q436 + q428 :);
     have q438 := (Money.payLe _ _ _ _ _ _ (Money.payScale 2 1 q431 q434 q414 q429) (Money.payScale 2 256 q431 q437 q413 q435) (@Money.weakenEq _ _ (@Money.DB.mulScale 255 0 q413)) :); have q439 := (Money.payRight _ _ _ q436 _
     (@Money.payRight 2 _ q427 q422 q423 (@Money.payLeft 2 _ q424 q426 q423 (@Money.payLeaf 0 2 q423))) :); let q442 := (q436 + (q422 + q441) :); have q444 := (Money.payScale 1 1 q442 (q436 + (q443 + q441)) q421
     (@Money.payRight 1 _ _ q436 q421 (@Money.payLeft 1 q422 _ q441 q421 (@Money.payLeaf 1 1 q421))) :); have q445 := (Money.payLe _ _ _ _ _ _ (Money.payScale 1 2 q442 q437 q423 q439) q444 (Money.weakenEq _ _
     (Money.DB.mulScale 0 1 q421)) :); have q446 := (Money.payRight _ _ _ q436 _ (@Money.payRight 2 _ q441 q443 q425 (@Money.payRight 2 _ q426 q440 q425 (@Money.payLeaf 0 2 q425))) :); have q450 := (Money.payRight _ _ _ (q418 + q449) _
     (Money.payRight _ _ _ q443 _ q448) :); have q451 := (Money.payPlus _ _ _ _ _ _ (@Money.payLeft 2 q436 _ _ q414 (@Money.payRight 2 _ _ q418 q414 (@Money.payRight 2 q430 q432 _ q414 (Money.payLeaf 0 2 q414)))) q450 :);
     have q452 := (Money.payLe _ _ _ _ _ _ q446 q451 (Money.weakenEq _ _ (Money.NormLemma.rr q425)) :); have q453 := (Money.stepLL _ _ _ q438 (Money.stepLL _ _ _ q445 q452) :); let q454 := (Money.scale 0 q417 :);
     let q455 := (q454 + q449 :); have q456 := (Money.payRight _ _ _ q455 _ (@Money.payRight 2 _ q427 q443 q425 (@Money.payRight 2 q447 q426 q424 q425 (@Money.payLeaf 0 2 q425))) :); have q457 := (Money.NormLemma.co₂ HMul.hMul _ _ _ _ q76
     (Money.NormLemma.rr q409) :); have q466 := (@congrArg _ Prop _ _ (fun _a => q61 * q409 ≤ q403 * q145 + q61 ^ 2 * Nat.cast _a / 2) (Nat.card_prod I (Fin b)) :); have q467 := (@congrArg _ Prop _ _ (fun _a =>
     q61 * q409 ≤ q403 * q145 + q61 ^ 2 * Nat.cast (Nat.card I * _a) / 2) (Nat.card_fin b) :); have q480 := (Money.Translate.r_le _ _ _ _ (Money.NormLemma.rr q409) (Money.NormLemma.tr _ _ _ q473 q479) :);
     have q484 := (Money.payLeft _ _ _ q449 _ (Money.payLeaf 0 2 q417) :); have q486 := (Money.payLeft _ _ _ q483 _ (@Money.payRight 512 _ q449 q418 q413 (@Money.payLeft 512 q415 _ q432 q413 (@Money.payLeaf 512 512 q413))) :);
     let q490 := (log q409 :); let q497 := (log q417 :); let q498 := (q86 + q490 :); let q535 := (Money.scale 625 q497 :); let q536 := (q535 + Money.scale 625 q490 :); let q537 := (q534 + q536 :); let q547 := (q537 + q546 :);
     have q552 := (Money.payScale 625 16 (q532 + (q548 + q91 + q529) + q547) (q532 + (q548 + q551 + q529) + q547) q82 (Money.payLeft _ _ _ q547 _ q550) :); have q556 := (Money.payNeg _ _ _ _ (Money.payLeft _ _ _ q547 _ q555) :);
     have q568 := (Money.payScale 625 32 (q567 + q547) (q532 + (q559 + q563) + q547) q82 (Money.payLeft _ _ _ q547 _ q564) :); have q569 := (Money.payRight _ _ _ q567 _ (@Money.payLeft 625 q537 _ q546 q83 (@Money.payLeft 625 q534 _ q536 q83
     (@Money.payLeft 625 q84 _ _ q83 (Money.payLeaf 625 625 q83)))) :); have q572 := (Money.payLeft _ _ _ q546 _ (Money.payLeft _ _ _ q536 _ q571) :); have q574 := (Money.payLeft _ _ _ q546 _ (Money.payLeft _ _ _ q536 _ q573) :);
     have q575 := (Money.payNeg _ _ _ _ (Money.payRight _ _ _ q567 _ q574) :); let q578 := (q84 + q87 + q536 :); have q579 := (Money.payRight _ _ _ q578 _ (@Money.payLeft 625 _ q539 q545 q519 (@Money.payRight 625 _ q538 _ q519
     (@Money.payLeaf 0 625 q519))) :); have q582 := (Money.payLeft _ _ _ q581 _ (@Money.payLeft 1250 _ _ q536 q86 (@Money.payRight 1250 q87 _ q84 q86 (@Money.payLeaf 625 1250 q86))) :); let q584 := (q583 + q536 :);
     let q585 := (q584 + q581 :); have q586 := (Money.payScale 625 2 (q567 + (q578 + q581)) (q567 + q585) q86 (Money.payRight _ _ _ q567 _ q582) :); have q590 := (Money.payLeft _ _ _ q585 _ (Money.payLeft _ _ _ q566 _ q589) :);
     have q594 := (Money.payRight _ _ _ q584 _ (Money.payRight _ _ _ q580 _ q593) :); have q595 := (Money.payRight _ _ _ (Money.scale 384365536 1 + Money.scale 554560625 (log (Money.NormLemma.qp 1 0)) + (Money.scale 19375
     (log 1) + q530) + q566) _ q594 :); let q600 := (q584 + (q580 + q599) :); have q601 := (Money.payLeft _ _ _ q600 _ (Money.payLeft _ _ _ q566 _ q597) :); have q605 := (Money.payLeft _ _ _ q600 _ (Money.payLeft _ _ _ q566 _ q604) :);
     have q606 := (Money.payPlus _ _ _ _ _ _ q601 (Money.payNeg _ _ _ _ q605) :); have q614 := (Money.payScale 10000 8 (q612 + q600) (q613 + q566 + q600) (log (Money.NormLemma.qp 1 0)) (Money.payLeft _ _ _ q600 _ q610) :);
     have q617 := (Money.payLeft _ _ _ q600 _ (Money.payLeft _ _ _ q566 _ q616) :); have q618 := (Money.payRight _ _ _ q584 _ (@Money.payLeft 10000 q580 _ q599 _ (@Money.payLeft 10000 _ _ _ _ (@Money.payLeaf 10000 10000 _))) :);
     let q622 := (Money.scale 0 q490 :); have q625 := (Money.payLeft _ _ _ q624 _ (Money.payLeft _ _ _ (q535 + q622) _ q621) :); have q626 := (Money.payRight _ _ _ q535 _ (Money.payLeaf 0 625 q490) :);
     have q627 := (Money.payLeft _ _ _ q624 _ (Money.payRight _ _ _ q583 _ q626) :); have q628 := (Money.payPlus _ _ _ _ _ _ (Money.payRight _ _ _ q612 _ q625) (Money.payRight _ _ _ q612 _ q627) :); have q629 := (Money.payLeft _ _ _ q624 _
     (@Money.payRight 625 _ _ q534 q497 (@Money.payLeft 625 q535 _ q622 q497 (@Money.payLeaf 625 625 q497))) :); let q633 := (q534 + (Money.scale 1250 q497 + q622) :); let q634 := (q633 + q624 :); have q635 := (Money.payLeft _ _ _ q634 _
     (Money.payLeft _ _ _ q566 _ q632) :); have q636 := (Money.payPlus _ _ _ _ _ _ (@Money.payLeft 625 _ _ _ q491 (@Money.payRight 625 _ q566 _ q491 (@Money.payRight 625 q529 q563 q565 q491 q557))) q635 :);
     have q652 := (Money.payRight _ _ _ q651 _ (Money.payRight _ _ _ q633 _ q648) :); have q655 := (Money.payRight _ _ _ q633 _ (Money.payLeft _ _ _ (q654 + q598) _ q653) :); have q656 := (Money.payPlus _ _ _ _ _ _
     (Money.payRight _ _ _ q651 _ q655) (@Money.payLeft 625 q651 _ _ q492 (@Money.payLeft 625 q637 q611 q650 q492 q632)) :); have q662 := (Money.payRight _ _ _ q661 _ (Money.payRight _ _ _ q633 _ q660) :);
     have q665 := (Money.payRight _ _ _ q633 _ (Money.payRight _ _ _ q659 _ q664) :); have q668 := (Money.payRight _ _ _ q633 _ (Money.payRight _ _ _ q659 _ q667) :); have q669 := (Money.payPlus _ _ _ _ _ _
     (Money.payRight _ _ _ q661 _ q665) (Money.payRight _ _ _ q661 _ q668) :); let q676 := (q633 + (q659 + q675) :); let q677 := (Money.scale 0 1 + Money.scale 554480000 (log (Money.NormLemma.qp 1 0)) + q531 + q650 + q676 :);
     have q678 := (Money.payScale 55456 6931 q677 (q661 + q676) 1 (Money.payLeft _ _ _ q676 _ q674) :); have q681 := (Money.payLeft _ _ _ q676 _ (Money.payLeft _ _ _ q650 _ q680) :); let q682 := (Money.scale 0 1 + Money.scale 1109040000
     (log (Money.NormLemma.qp 1 0)) + q531 + q650 + q676 :); have q683 := (Money.payScale 55456 10000 q677 q682 (log (Money.NormLemma.qp 1 0)) q681 :); have q686 := (Money.payLeft _ _ _ q676 _ (Money.payLeft _ _ _ q650 _ q685) :);
     let q687 := (Money.scale 0 1 + Money.scale 554560000 (log (Money.NormLemma.qp 1 0)) + q531 + q650 + q676 :); have q688 := (Money.payScale 55448 10000 q687 q682 (log (Money.NormLemma.qp 1 0)) q686 :);
     have q689 := (Money.payLeft _ _ _ q676 _ (@Money.payLeft 384365536 _ q613 q650 _ (@Money.payLeft 384365536 _ _ q531 _ (@Money.payLeft 384365536 _ _ _ _ (Money.payLeaf 0 384365536 1)))) :); have q691 := (Money.payScale 55448 6932 q687
     (q690 + q676) 1 q689 :); have q695 := (Money.payRight _ _ _ q690 _ (Money.payRight _ _ _ q633 _ q694) :); let q699 := (q633 + q698 :); have q706 := (Money.payRight _ _ _ q705 _ (@Money.payLeft 625 q633 _ q698 q490
     (@Money.payRight 625 _ _ q534 q490 (@Money.payRight 625 q622 _ _ q490 (Money.payLeaf 0 625 q490)))) :); have q709 := (Money.payLeft _ _ _ q698 _ (@Money.payRight 625 q536 _ q534 q497 (@Money.payLeft 625 q535 _ _ q497
     (@Money.payLeaf 625 625 q497))) :); let q710 := (q537 + q698 :); have q712 := (Money.payScale 625 1 (q705 + q710) (q711 + q710) (log (Money.NormLemma.qp 1 0)) (@Money.payLeft 625 q705 _ _ _ (@Money.payLeft 625 q613 q532 q704 _
     (@Money.payLeft 625 _ _ q531 _ q603))) :); have q715 := (Money.payRight _ _ _ q711 _ (Money.payRight _ _ _ q537 _ q714) :); have q721 := (fun (q716 : q500 < q497) (q717 : 0 < q417) => have q720 := (fun (q718 : q417 ≤ q432) =>
     Money.absurdLe _ _ (@Money.Bridge.cmpLe _ q417 q497 (Money.Bridge.right q417) _ q432 q500 (@Money.Bridge.dyadic _ q414 q495 (@Money.Bridge.right q414) 1) q717 q718) q716 :); (Money.refuteLe _ _ q720 :) :); have q731 := (fun
     (q487 : q489 < q490 → q489 = q491 + q492 → q492 = q493 + q494 → q495 = log (Money.NormLemma.qp 255 0) + q496 → q496 = q82 + q494 → q497 = q498 → q176 ≤ q493 → log (Money.NormLemma.qp 255 0) ≤ q82 → log
     (Money.NormLemma.qp 255 0) = Money.scale 8 (log (Money.NormLemma.qp 1 0)) + log 1 → Money.scale 10000 (log (Money.NormLemma.qp 1 0)) < Money.scale 6932 1 → Money.scale 6931 1 < Money.scale 10000 (log
     (Money.NormLemma.qp 1 0)) → log 1 = 0 → q86 = -q83 → q83 = Money.scale 32 q82 → q176 = Money.scale 128 q82 → q491 = -q499 → q499 = Money.scale 16 q82 → q500 < q497) (q501 : q425 = q425 → q417 ≤ q425 → q432 < q417 → q417 ≤ q424)
     (q502 : q497 = q498) (q503 : 0 < q419) (q504 : 0 < q417) (q505 : 0 < q478) (q506 : q176 ≤ q493) (q507 : @LT.lt ℝ _ 0 (Nat.cast b)) (q508 : log (Money.NormLemma.qp 255 0) ≤ q82) (q509 : log (Money.NormLemma.qp 255 0) = Money.scale 8
     (log (Money.NormLemma.qp 1 0)) + log 1) (q510 : log (Money.NormLemma.qp 0 1) = log 1 + -log (Money.NormLemma.qp 1 0)) (q511 : Money.scale 10000 (log (Money.NormLemma.qp 1 0)) < Money.scale 6932 1)
     (q512 : Money.scale 6931 1 < Money.scale 10000 (log (Money.NormLemma.qp 1 0))) (q513 : log 1 = 0) (q514 : q417 ≤ q425) (q515 : q488 < q409) (q516 : @LE.le ℝ _ 0 (Nat.cast t)) (q517 : q425 = q425) (q518 : q519 = Money.scale 2 q86)
     (q520 : q86 = -q83) (q521 : q83 = Money.scale 32 q82) (q522 : q176 = Money.scale 128 q82) (q523 : q491 = -q499) (q524 : q499 = Money.scale 16 q82) => have q553 := (Money.payLe _ _ _ _ _ _ (Money.payLeft _ _ _ q547 _ q533) q552
     (Money.weakenEq _ _ q524) :); have q561 := (Money.payLe _ _ _ _ _ _ q556 (Money.payLeft _ _ _ q547 _ q560) (Money.flipEq _ _ q523) :); have q570 := (Money.payLe _ _ _ _ _ _ q568 q569 (Money.flipEq _ _ q521) :);
     have q576 := (Money.payLe _ _ _ _ _ _ (Money.payRight _ _ _ q567 _ q572) q575 (Money.weakenEq _ _ q520) :); have q577 := (Money.stepLL _ _ _ (Money.stepLL _ _ _ q553 q561) (Money.stepLL _ _ _ q570 q576) :);
     have q587 := (Money.payLe _ _ _ _ _ _ (Money.payRight _ _ _ q567 _ q579) q586 (Money.weakenEq _ _ q518) :); have q591 := (Money.payLe _ _ _ _ _ _ (@Money.payZero 9375 _) q590 (Money.flipEq _ _ q513) :);
     have q607 := (Money.payLe _ _ _ _ _ _ q595 q606 (@Money.weakenEq _ _ q510) :); have q619 := (Money.payLe _ _ _ _ _ _ (Money.payPlus _ _ _ _ _ _ q614 q617) (Money.payRight _ _ _ q612 _ q618) (@Money.flipEq _ _ q509) :);
     have q620 := (Money.stepLL _ _ _ (Money.stepLL _ _ _ q587 q591) (Money.stepLL _ _ _ q607 q619) :); have q630 := (Money.payLe _ _ _ _ _ _ q628 (Money.payRight _ _ _ q612 _ q629) (Money.flipEq _ _ q502) :);
     have q692 := (Money.stepTT _ _ _ (Money.payLt _ _ _ _ _ _ q678 q683 q512) (Money.payLt _ _ _ _ _ _ q688 q691 q511) :); have q700 := (Money.payLe _ _ _ _ _ _ q695 (Money.payLeft _ _ _ q699 _ q697) q508 :); have q730 := (fun
     (q525 : 0 < q413) => have q645 := (Money.DB.mulPP _ _ q507 (Money.protectCut _ q644 q525 q516) :); have q646 := (Money.DB.mulLogP _ _ (Money.DB.mulPP _ _ q505 q645) :); have q647 := (Money.payLe _ _ _ _ _ _ q636
     (Money.payLeft _ _ _ q634 _ q638) (Money.flipEq _ _ q646) :); have q657 := (Money.payLe _ _ _ _ _ _ q652 q656 (@Money.weakenEq q540 _ (@Money.DB.mulLogP q419 q420 (@Money.DB.mulPP q419 q420 q503 q645))) :);
     have q670 := (Money.DB.Same.pos (Money.DB.scaleSame 0 1 q421) (Money.DB.mulPP _ _ q503 q645) :); have q671 := (Money.payLe _ _ _ _ _ _ q662 q669 (Money.weakenEq _ _ (Money.DB.mulLogP _ _ q670)) :); have q672 := (Money.stepLL _ _ _
     (Money.stepLL _ _ _ q630 q647) (Money.stepLL _ _ _ q657 q671) :); have q707 := (Money.DB.logPosLt _ _ (Money.DB.mulPP _ _ q505 q645) q515 :); have q708 := (Money.payLt _ _ _ _ _ _ (Money.payLeft _ _ _ q699 _ q703) q706 q707 :);
     have q722 := (Money.DB.Same.pos (Money.DB.scaleSame 255 0 q413) q525 :); have q723 := (q487 q707 q646 (Money.DB.mulLogP _ _ q645) (Money.DB.mulLogP _ _ q722)
     (Money.DB.mulLogP _ _ q525) q502 q506 q508 q509 q511 q512 q513 q520 q521 q522 q523 q524 :); have q724 := (q501 q517 q514 (Money.protectCut _ q721 q723 q504) :); have q725 := (Money.Bridge.cmpLe _ _ _ (Money.Bridge.right q417) _ q424 _
     (@Money.Bridge.dyadic _ q423 q542 (@Money.Bridge.right q423) 1) q504 q724 :); have q726 := (Money.payLe _ _ _ _ _ _ (Money.payRight _ _ _ q705 _ q709) (Money.payPlus _ _ _ _ _ _ q712 q715) q725 :); have q727 := (Money.stepLT _ _ _ q700
     (Money.stepTL _ _ _ q708 q726) :); have q728 := (Money.stepLT _ _ _ q672 (Money.stepTT _ _ _ q692 q727) :); have q729 := (Money.stepLT _ _ _ (Money.stepLL _ _ _ q577 q620) q728 :); (Money.crash _ q729 :) :);
     (Money.refuteLt _ _ q730 :) :); let q765 := (Money.scale 10000 q497 :); let q766 := (q765 + Money.scale 10000 q490 :); let q769 := (q766 + (q767 + (q768 + Money.scale 790000 (log (Money.NormLemma.qp 255 0)))) :);
     let q770 := (q764 + q769 :); have q772 := (Money.payLeft _ _ _ q770 _ (Money.payRight _ _ _ q758 _ q771) :); have q776 := (Money.payScale 10000 16 (q758 + (q755 + (q548 + q751)) + q770) (q758 + (q755 + q775) + q770) q82 q772 :);
     have q781 := (Money.payLeft _ _ _ q770 _ (Money.payRight _ _ _ q758 _ q780) :); have q784 := (Money.payLeft _ _ _ q770 _ (Money.payRight _ _ _ q758 _ q783) :); have q789 := (Money.payLeft _ _ _ q770 _
     (Money.payRight _ _ _ q758 _ q788) :); have q791 := (Money.payScale 10000 128 (q790 + q770) (q758 + (q755 + (q779 + (q773 + q786))) + q770) q82 q789 :); have q792 := (Money.payLeft _ _ _ q769 _ (@Money.payLeft 10000 _ _ q763 q176
     (@Money.payRight 10000 q761 _ q760 q176 (@Money.payLeaf 10000 10000 q176))) :); have q796 := (Money.payLeft _ _ _ q769 _ (Money.payRight _ _ _ q795 _ q794) :); let q798 := (q795 + (Money.scale 0 q83 + q762) + q769 :);
     have q799 := (Money.payLeft _ _ _ q798 _ (Money.payRight _ _ _ q758 _ q797) :); have q802 := (Money.payScale 10000 32 (q790 + q798) (q801 + q798) q82 q799 :); have q805 := (Money.payLeft _ _ _ q769 _
     (@Money.payRight 10000 q763 _ q795 q86 (@Money.payRight 10000 q762 _ _ q86 (@Money.payLeaf 10000 10000 q86))) :); let q810 := (q809 + q769 :); have q811 := (Money.payLeft _ _ _ q810 _ (Money.payLeft _ _ _ q800 _ q808) :);
     have q818 := (Money.payScale 780000 8 (q817 + q810) (q801 + q810) (log (Money.NormLemma.qp 1 0)) (Money.payLeft _ _ _ q810 _ q815) :); have q821 := (Money.payRight _ _ _ q809 _ (Money.payRight _ _ _ q766 _ q820) :);
     have q825 := (Money.payLeft _ _ _ (q765 + q622 + q824) _ (@Money.payRight 10000 q763 _ q795 q86 (@Money.payRight 10000 q762 _ _ q86 (@Money.payLeaf 10000 10000 q86))) :); have q826 := (Money.payLeft _ _ _ q824 _
     (@Money.payRight 10000 q622 _ q765 q490 (@Money.payLeaf 0 10000 q490)) :); have q827 := (Money.payRight _ _ _ q817 _ (Money.payRight _ _ _ q809 _ q826) :); have q828 := (Money.payPlus _ _ _ _ _ _
     (Money.payRight _ _ _ q817 _ q825) q827 :); have q829 := (Money.payLeft _ _ _ q824 _ (@Money.payLeft 10000 q765 _ q622 q497 (@Money.payLeaf 10000 10000 q497)) :); have q831 := (Money.payRight _ _ _ q817 _
     (Money.payRight _ _ _ q830 _ q829) :); let q833 := (Money.scale 20000 q497 + q622 :); have q834 := (Money.payRight _ _ _ q833 _ (@Money.payLeft 10000 _ q767 q823 q496 (@Money.payLeaf 0 10000 q496)) :);
     have q835 := (Money.payRight _ _ _ q817 _ (Money.payRight _ _ _ q830 _ q834) :); let q838 := (q830 + (q833 + (q837 + q823)) :); have q839 := (Money.payLeft _ _ _ q838 _ (Money.payRight _ _ _ q816 _ q836) :);
     have q843 := (Money.payPlus _ _ _ _ _ _ q839 (Money.payLeft _ _ _ q838 _ q842) :); have q848 := (Money.payRight _ _ _ q833 _ (Money.payRight _ _ _ q837 _ q847) :); have q850 := (Money.payRight _ _ _ q849 _
     (Money.payRight _ _ _ q830 _ q848) :); have q854 := (Money.payRight _ _ _ q830 _ (Money.payRight _ _ _ q833 _ q853) :); have q857 := (Money.payRight _ _ _ q830 _ (Money.payRight _ _ _ q833 _ q856) :);
     have q858 := (Money.payPlus _ _ _ _ _ _ (Money.payRight _ _ _ q849 _ q854) (Money.payRight _ _ _ q849 _ q857) :); let q861 := (q833 + (q767 + q855) :); let q862 := (q830 + q861 :); have q863 := (Money.payPlus _ _ _ _ _ _
     (Money.payLeft _ _ _ q862 _ q860) (@Money.payLeft 10000 _ q849 q862 q494 q842) :); have q867 := (Money.payLeft _ _ _ q862 _ (Money.payLeft _ _ _ (q866 + q841) _ q865) :); have q870 := (Money.payPlus _ _ _ _ _ _
     (Money.payLeft _ _ _ q862 _ q869) q867 :); have q871 := (Money.payLeft _ _ _ q861 _ (@Money.payLeft 10000 q795 _ q763 q489 (@Money.payLeft 10000 q760 _ _ q489 (@Money.payLeaf 10000 10000 q489))) :); let q879 := (q878 + q861 :);
     let q880 := (Money.scale 0 1 + Money.scale 43180130000 (log (Money.NormLemma.qp 1 0)) + q757 + q872 + q879 :); have q881 := (Money.payScale 4318636 6931 q880 (q873 + q879) 1 (Money.payLeft _ _ _ q879 _ q876) :);
     have q884 := (Money.payLeft _ _ _ q879 _ (Money.payLeft _ _ _ q872 _ q883) :); let q885 := (Money.scale 0 1 + Money.scale 86366490000 (log (Money.NormLemma.qp 1 0)) + q757 + q872 + q879 :);
     have q886 := (Money.payScale 4318636 10000 q880 q885 (log (Money.NormLemma.qp 1 0)) q884 :); have q891 := (Money.payLeft _ _ _ q879 _ (Money.payLeft _ _ _ q872 _ q890) :); let q892 := (Money.scale 0 1 + Money.scale 43186360000 (log
     (Money.NormLemma.qp 1 0)) + q757 + q872 + q879 :); have q893 := (Money.payScale 4318013 10000 q892 q885 (log (Money.NormLemma.qp 1 0)) q891 :); have q898 := (Money.payScale 4318013 6932 q892 (q897 + q879) 1
     (Money.payLeft _ _ _ q879 _ q895) :); have q901 := (Money.payRight _ _ _ q878 _ (Money.payRight _ _ _ q833 _ q900) :); let q904 := (q833 + q903 :); have q905 := (Money.payLeft _ _ _ (q878 + q904) _
     (Money.payRight _ _ _ q896 _ q902) :); have q908 := (Money.payLeft _ _ _ q904 _ (@Money.payLeft 10000 _ _ q763 q176 (@Money.payRight 10000 q761 _ q877 q176 (@Money.payLeaf 10000 10000 q176))) :); have q910 := (Money.payRight _ _ _
     (q896 + (q866 + q909)) _ q908 :); have q913 := (Money.payLeft _ _ _ (q877 + q761 + q763 + q904) _ q912 :); have q915 := (Money.payLeft _ _ _ q904 _ (Money.payLeft _ _ _ q763 _ q914) :); have q918 := (Money.payRight _ _ _ q764 _
     (@Money.payLeft 10000 q833 _ q903 q490 (@Money.payRight 10000 q622 _ _ q490 (@Money.payLeaf 0 10000 q490))) :); have q920 := (Money.payRight _ _ _ q764 _ (@Money.payLeft 10000 q766 _ q903 q497 (@Money.payLeft 10000 q765 _ _ q497
     (@Money.payLeaf 10000 10000 q497))) :); let q924 := (q764 + (q766 + q903) :); have q926 := (Money.payScale 10000 1 (q917 + q924) (q925 + q924) (log (Money.NormLemma.qp 1 0)) (Money.payLeft _ _ _ q924 _ q923) :);
     have q927 := (Money.payRight _ _ _ q764 _ (@Money.payRight 10000 q903 _ q766 q495 (@Money.payRight 10000 _ _ q767 q495 (@Money.payLeft 10000 q852 q768 _ q495 (Money.payLeaf 0 10000 q495)))) :);
     have q928 := (Money.payPlus _ _ _ _ _ _ q926 (Money.payRight _ _ _ q925 _ q927) :); have q934 := (fun (q732 : q489 < q490) (q733 : q489 = q491 + q492) (q734 : q492 = q493 + q494) (q735 : q495 = log (Money.NormLemma.qp 255 0) + q496)
     (q736 : q496 = q82 + q494) (q737 : q497 = q498) (q738 : q176 ≤ q493) (q739 : log (Money.NormLemma.qp 255 0) ≤ q82) (q740 : log (Money.NormLemma.qp 255 0) = Money.scale 8 (log (Money.NormLemma.qp 1 0)) + log 1) (q741 : Money.scale 10000
     (log (Money.NormLemma.qp 1 0)) < Money.scale 6932 1) (q742 : Money.scale 6931 1 < Money.scale 10000 (log (Money.NormLemma.qp 1 0))) (q743 : log 1 = 0) (q744 : q86 = -q83) (q745 : q83 = Money.scale 32 q82)
     (q746 : q176 = Money.scale 128 q82) (q747 : q491 = -q499) (q748 : q499 = Money.scale 16 q82) => have q777 := (Money.payLe _ _ _ _ _ _ (Money.payLeft _ _ _ q770 _ q759) q776 (Money.weakenEq _ _ q748) :);
     have q785 := (Money.payLe _ _ _ _ _ _ (Money.payNeg _ _ _ _ q781) q784 (Money.flipEq _ _ q747) :); have q793 := (Money.payLe _ _ _ _ _ _ q791 (Money.payRight _ _ _ q790 _ q792) (Money.flipEq _ _ q746) :);
     have q803 := (Money.payLe _ _ _ _ _ _ (Money.payRight _ _ _ q790 _ q796) q802 (Money.weakenEq _ _ q745) :); have q804 := (Money.stepLL _ _ _ (Money.stepLL _ _ _ q777 q785) (Money.stepLL _ _ _ q793 q803) :);
     have q806 := (Money.payLe _ _ _ _ _ _ (@Money.payNeg 10000 _ _ q83 (@Money.payRight 10000 q798 _ q801 q83 q796)) (Money.payRight _ _ _ q801 _ q805) (Money.flipEq _ _ q744) :); have q812 := (Money.payLe _ _ _ _ _ _
     (@Money.payZero 780000 _) q811 (Money.flipEq _ _ q743) :); have q822 := (Money.payLe _ _ _ _ _ _ (Money.payPlus _ _ _ _ _ _ q818 q811) (Money.payRight _ _ _ q817 _ q821) (@Money.flipEq _ _ q740) :);
     have q832 := (Money.payLe _ _ _ _ _ _ q828 q831 (Money.flipEq _ _ q737) :); have q844 := (Money.payLe _ _ _ _ _ _ q835 q843 (@Money.weakenEq q496 _ q736) :); have q845 := (Money.stepLL _ _ _ q822 (Money.stepLL _ _ _ q832 q844) :);
     have q846 := (Money.stepLL _ _ _ (Money.stepLL _ _ _ q806 q812) q845 :); have q859 := (Money.payLe _ _ _ _ _ _ q850 q858 (@Money.weakenEq q495 _ q735) :); have q868 := (Money.payLe _ _ _ _ _ _ q863 q867 (@Money.flipEq q492 _ q734) :);
     have q874 := (Money.payLe _ _ _ _ _ _ q870 (Money.payRight _ _ _ q873 _ q871) (@Money.flipEq q489 _ q733) :); have q887 := (Money.stepLT _ _ _ q874 (Money.payLt _ _ _ _ _ _ q881 q886 q742) :); have q888 := (Money.stepLT _ _ _
     (Money.stepLL _ _ _ q859 q868) q887 :); have q906 := (Money.payLe _ _ _ _ _ _ (Money.payRight _ _ _ q897 _ q901) q905 q739 :); have q907 := (Money.stepTL _ _ _ (Money.payLt _ _ _ _ _ _ q893 q898 q741) q906 :);
     have q919 := (Money.payLt _ _ _ _ _ _ (Money.payRight _ _ _ q917 _ q915) (Money.payRight _ _ _ q917 _ q918) q732 :); have q933 := (fun (q749 : q497 ≤ q500) => have q929 := (Money.payLe _ _ _ _ _ _
     (Money.payRight _ _ _ q917 _ q920) q928 q749 :); have q930 := (Money.stepLT _ _ _ (Money.payLe _ _ _ _ _ _ q910 q913 q738) (Money.stepTL _ _ _ q919 q929) :); have q931 := (Money.stepTT _ _ _ q888 (Money.stepTT _ _ _ q907 q930) :);
     have q932 := (Money.stepLT _ _ _ (Money.stepLL _ _ _ q804 q846) q931 :); (Money.crash _ q932 :) :); (Money.refuteLe _ _ q933 :) :); have q939 := (Money.payLeft _ _ _ (q424 + q447) _ (@Money.payRight 2 q432 _ q418 q414
     (@Money.payLeaf 2 2 q414)) :); let q942 := (q418 + q941 :); have q943 := (Money.payPlus _ _ _ _ _ _ q939 (Money.payRight _ _ _ q942 _ q940) :); have q945 := (Money.payLeft _ _ _ q941 _ (Money.payLeaf 0 2 q417) :);
     let q946 := (q454 + q941 :); have q952 := (Money.payScale 1 2 (q454 + q432 + q950) (q946 + q950) q414 (@Money.payLeft 2 _ q946 q950 q414 (@Money.payRight 2 q432 q941 q454 q414 (@Money.payLeaf 2 2 q414))) :); have q957 := (fun
     (q935 : q425 = q425) (q936 : q417 ≤ q425) (q937 : q432 < q417) => have q944 := (Money.payLe _ _ _ _ _ _ (@Money.payRight 2 _ q427 _ q425 (@Money.payRight 2 q447 q426 q424 q425 (@Money.payLeaf 0 2 q425))) q943
     (Money.weakenEq _ _ q935) :); have q951 := (Money.payLe _ _ _ _ _ _ (Money.payLeft 2 q946 q942 q948 q417 q945) (Money.payRight 2 q948 q950 q946 q425 q949) q936 :); have q953 := (Money.payLt _ _ _ _ _ _ q952
     (@Money.payLeft 1 _ _ q950 q417 (@Money.payLeft 1 q454 _ q432 q417 (@Money.payLeaf 0 1 q417))) q937 :); have q956 := (fun (q938 : q424 < q417) => have q954 := (Money.payLt _ _ _ _ _ _ (@Money.payScale 1 2 _ _ q423
     (@Money.payRight 2 q427 q950 _ q423 (@Money.payLeft 2 q424 q947 q426 q423 (Money.payLeaf 2 2 q423)))) (@Money.payLeft 1 _ _ q427 q417 (@Money.payLeft 1 _ q418 q432 q417 (@Money.payLeaf 1 1 q417))) q938 :);
     have q955 := (Money.stepLT _ _ _ (Money.stepLL _ _ _ q944 q951) (Money.stepTT _ _ _ q953 q954) :); (Money.crash _ q955 :) :); (Money.refuteLt _ _ q956 :) :); have q976 := (fun (q408 : q61 * q409 ≤ q403 * q145 + q61 ^ 2 * Nat.cast
     (Nat.card (I × Fin b)) / 2) => have q468 := (Money.Translate.yes _ _ (Money.Translate.r_le _ _ _ _ q457 q465) (Eq.mp q467 (Eq.mp q466 q408)) :); have q469 := (Money.payLe _ _ _ _ _ _ (@Money.payLeft 2 _ _ _ q417
     (@Money.payLeft 2 _ q418 q449 q417 (@Money.payLeaf 0 2 q417))) q456 q468 :); have q974 := (fun (q412 : ¬q409 ≤ Nat.cast (Nat.card I * b) / Nat.cast t ^ 16) => have q481 := (Money.refuteLe _ _ (Money.Translate.no _ _ q480 q412) :);
     have q482 := (Money.DB.mulPP _ _ q470 (Money.stepLT _ _ _ q472 q481) :); have q485 := (Money.payLt _ _ _ _ _ _ (Money.payZero 2 (q455 + q483)) (Money.payLeft _ _ _ q483 _ q484) q482 :); have q961 := (Money.protectCut _ q731
     (Money.protectCut _ q934) (Money.protectCut _ q957) (Money.DB.mulLogP _ _ q482) (Money.DB.evenPos _ 2 q470) q482 q958 q959 q333 q140 (Money.LogConst.splitLog 255 1 8 0 rfl)
     (Money.LogConst.ratLog 0 1) Money.LogConst.upper Money.LogConst.lower log_one q468 q481 q960 (Money.NormLemma.rr q425) (Money.DB.powLog q66 2) (log_inv q65) (Money.DB.powLog (Nat.cast t) 32) (Money.DB.powLog (Nat.cast t) 128) (log_inv
     (Nat.cast t ^ 16)) (Money.DB.powLog (Nat.cast t) 16) :); have q962 := (Money.payLe _ _ _ _ _ _ q486 (@Money.payZero 512 _) q961 :); have q971 := (Money.DB.mulNB _ _ q964 (Money.protectCut _ q970 q961 q63) :);
     have q972 := (Money.payLe 1 (q433 + q483) q434 q434 q421 0 (Money.payRight _ _ _ q433 _ q963) (Money.payZero 1 q434) (Money.DB.mulNB _ _ (Money.DB.evenNN q66 1) q971) :); have q973 := (Money.stepTL _ _ _ (Money.stepLT _ _ _ q469 q485)
     (Money.stepLL _ _ _ q962 q972) :); (Money.crash _ (Money.stepLT _ _ _ q453 q973) :) :); have q975 := (Eq.mpr (id q411) (Classical.byContradiction q974) :); (Eq.mpr (id q410) q975 :) :); have q977 := (q402 (fun i => (⟨fun j => q405
     (i, j), q407 i⟩, q406 i)) :); (id q976 q977 :) :); (@Exists.intro (Equiv.Perm (I × Fin b)) (fun σ => Cuts t σ) q401 q978 :)
   exact @Exists.casesOn _ _ (fun (x : ∃ (σ : Equiv.Perm (I × Fin b)), ∀ (k : I → Initial b × Prop), q61 * gap (fun (ij : I × Fin b) => (k ij.1).1.val ij.2) (fun (ij : I × Fin b) => (k ij.1).2) σ ≤ q403 * q145 + q61 ^ OfNat.ofNat
     (nat_lit 2) * Nat.cast (Nat.card (I × Fin b)) / OfNat.ofNat (nat_lit 2)) => ∃ (σ : Equiv.Perm (I × Fin b)), Cuts t σ) q400 q980)

omit [Nonempty I] in
private lemma hamming (x y z : I → Prop) (eq : pop x = pop y)
    (h : ∀ i, (z i → y i → x i) ∧ (¬ z i → x i → y i)) :
    (pop (fun i => x i ≠ y i) : ℝ) =
      2 * ((pop (fun i => x i ∧ z i) : ℝ) - pop (fun i => y i ∧ z i)) := by
  let := Fintype.ofFinite I
  conv => rhs; rw [← sub_zero (2 * _),
    ← show (pop x : ℝ) - pop y = 0 by rw [eq, sub_self]]
  simp only [pop_eq, Nat.cast_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  specialize h i
  by_cases a : x i <;> by_cases b : y i <;> by_cases c : z i <;>
    simp [a, b, c] at h ⊢
  norm_num

private lemma prediction (hb : 0 < b) (y : Fin b → Prop) (z : I → Prop) :
    (pop (fun ij : I × Fin b => y ij.2) : ℝ) *
      pop (fun ij : I × Fin b => z ij.1) / Nat.card (I × Fin b) =
      pop (fun ij : I × Fin b => y ij.2 ∧ z ij.1) := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   have q2 := funext (fun (q1 : I × Fin b) => true_and (y q1.2))
   have q3 := @congrArg _ (ℕ → Prop) _ _ Eq (@congrArg _ ℕ _ _ pop q2)
   have q4 := @congrArg _ (ℕ → ℕ) _ _ HMul.hMul (@pop_univ _ qi1)
   have q5 := @pop_prod _ _ qi1 (@Finite.of_fintype (Fin b) (Fin.fintype b)) (fun x => True) y
   have q6 := @congrArg _ Prop _ _ (fun (_a : ℕ) => HMul.hMul (α := ℝ) (Nat.cast _a) (Nat.cast (pop fun (ij : I × Fin b) => z ij.1)) / Nat.cast (Nat.card (I × Fin b)) = Nat.cast (pop fun (ij : I × Fin b) => y ij.2 ∧ z ij.1)) (Eq.mp
     (congr q3 (congrFun' q4 (pop y))) q5)
   have q7 := @pop_lift _ _ qi1 (@Finite.of_fintype (Fin b) (Fin.fintype b)) z
   have q8 := @congrArg _ Prop _ _ (fun (_a : ℕ) => HMul.hMul (α := ℝ) (Nat.cast (Nat.card I * pop y)) (Nat.cast _a) / Nat.cast (Nat.card (I × Fin b)) = Nat.cast (pop fun (ij : I × Fin b) => y ij.2 ∧ z ij.1)) q7
   have q10 := fun (q9 : I × Fin b) => propext (@and_comm (z q9.1) (y q9.2))
   have q11 := @congrArg _ (ℕ → Prop) _ _ Eq (@congrArg _ ℕ _ _ pop (funext q10))
   have q12 := @pop_prod _ _ qi1 (@Finite.of_fintype (Fin b) (Fin.fintype b)) z y
   have q13 := @congrArg _ Prop _ _ (fun (_a : ℕ) => HMul.hMul (α := ℝ) (Nat.cast (Nat.card I * pop y)) (Nat.cast (pop z * Nat.card (Fin b))) / Nat.cast (Nat.card (I × Fin b)) = Nat.cast _a) (Eq.mp (congrFun' q11 (pop z * pop y)) q12)
   have q14 := @congrArg _ Prop _ _ (fun (_a : ℕ) => HMul.hMul (α := ℝ) (Nat.cast (Nat.card I * pop y)) (Nat.cast (pop z * Nat.card (Fin b))) / Nat.cast _a = Nat.cast (pop z * pop y)) (Nat.card_prod I (Fin b))
   have q15 := @congrArg _ Prop _ _ (fun (_a : ℕ) => HMul.hMul (α := ℝ) (Nat.cast (Nat.card I * pop y)) (Nat.cast (pop z * _a)) / Nat.cast (Nat.card I * _a) = Nat.cast (pop z * pop y)) (Nat.card_fin b)
   let q17 : ℝ := Nat.cast (Nat.card I)
   let q18 := Nat.cast b * q17
   let q19 := q18⁻¹
   let q20 := log q19
   let q21 : ℝ := Nat.cast (pop z)
   let q22 : ℝ := Nat.cast (pop y)
   let q23 := q21 * q22
   let q24 := Money.scale 1 (log q23)
   have q25 := Money.payRight _ _ _ q24 _ (Money.payLeaf 0 1 q20)
   let q26 := log q18
   let q27 := Money.scale 1 q26
   let q28 := q22 * q17
   let q29 := q21 * q28
   let q30 := log q29
   let q31 := Money.scale 1 q30
   let q32 := Nat.cast b * q29
   let q33 := log q32
   let q34 := Money.scale 1 q33
   let q35 := q19 * q32
   let q36 := log q35
   let q37 := q31 + (q34 + Money.scale 1 q36)
   have q38 := Money.payLeft _ _ _ q37 _ (Money.payRight _ _ _ q27 _ q25)
   let q39 := Money.scale 1 (log q28)
   let q40 := log q22
   let q41 := q39 + Money.scale 1 q40
   let q42 := log q17
   let q43 := Money.scale 1 q42
   let q44 := log (Nat.cast b)
   let q45 := log q21
   let q46 := Money.scale 1 q45
   let q47 := Money.scale 1 q44 + q46
   let q48 := q41 + (q43 + q47)
   let q49 := q24 + Money.scale 0 q20
   have q50 := Money.payLeft _ _ _ q49 _ (Money.payLeaf 0 1 q26)
   have q51 := Money.payRight _ _ _ q48 _ (Money.payLeft _ _ _ q37 _ q50)
   have q52 := Money.payLe _ _ _ _ _ _ (Money.payRight _ _ _ q48 _ q38) (Money.payNeg _ _ _ _ q51) (@Money.weakenEq q20 _ (@log_inv q18))
   have q53 := Money.payLeft _ _ _ q46 _ (Money.payLeaf 0 1 q44)
   let q54 := Money.scale 0 q42
   have q55 := Money.payRight _ _ _ q41 _ (Money.payRight _ _ _ q54 _ q53)
   let q56 := Money.scale 0 q26 + q49 + q37
   have q57 := Money.payLeft _ _ _ q56 _ (@Money.payRight 1 _ _ q41 q42 (@Money.payLeft 1 q54 q43 q47 q42 (@Money.payLeaf 0 1 q42)))
   have q58 := Money.payPlus _ _ _ _ _ _ (Money.payLeft _ _ _ q56 _ q55) q57
   have q59 := Money.Translate.n_lt _ _ _ _ Money.Translate.nzero (Money.NormLemma.rr (Nat.cast b))
   have q60 := Money.Translate.n_lt _ _ _ _ Money.Translate.nzero (Money.NormLemma.rr q17)
   have q61 := Money.Translate.yes _ _ q60 (@Nat.card_pos _ qi2 qi1)
   have q62 := Money.DB.mulPP _ _ (Money.Translate.yes _ _ q59 hb) q61
   have q63 := Money.payLe _ _ _ _ _ _ q58 (@Money.payRight 1 q56 _ _ q26 (Money.payLeft _ _ _ q37 _ q50)) (Money.flipEq _ _ (Money.DB.mulLogP _ _ q62))
   have q64 := Money.payRight _ _ _ (q27 + q49) _ (@Money.payRight 1 _ _ q31 q36 (@Money.payRight 1 _ _ q34 q36 (@Money.payLeaf 0 1 q36)))
   let q65 := q41 + (q54 + (Money.scale 0 q44 + q46))
   let q66 := Money.scale 0 q36
   have q67 := Money.payLeft 1 q34 (Money.scale 2 q33) q66 q33 (Money.payLeaf 1 1 q33)
   let q68 := Money.scale 1 q20
   let q69 := q27 + (q24 + q68)
   have q70 := Money.payRight _ _ _ q69 _ (Money.payRight _ _ _ q31 _ q67)
   have q71 := Money.payPlus _ _ _ _ _ _ (@Money.payRight 1 _ _ q65 q20 (@Money.payLeft 1 _ _ _ q20 (Money.payRight _ _ _ q27 _ q25))) (Money.payRight _ _ _ q65 _ q70)
   have q72 := Money.Translate.nn _ _ (Money.Translate.nmul (pop z) (pop y))
   have q73 := Money.NormLemma.tr _ _ _ (Money.Translate.nmul (Nat.card I) (pop y)) (Money.NormLemma.ticomm q17 q22)
   have q74 := Money.NormLemma.tr _ _ _ (Money.Translate.nmul (pop z) b) (Money.NormLemma.ticomm q21 (Nat.cast b))
   have q75 := Money.NormLemma.tr _ _ _ (Money.NormLemma.co₂ HMul.hMul _ _ _ _ q73 q74) (@Money.NormLemma.tr _ _ q32 (@Money.NormLemma.ticomm q28 _) (@Money.NormLemma.tiass _ q21 q28))
   have q76 := Money.NormLemma.tr _ _ _ (Money.Translate.nmul (Nat.card I) b) (Money.NormLemma.ticomm q17 (Nat.cast b))
   have q77 := Money.NormLemma.co₂ HMul.hMul _ _ _ _ q75 (Money.NormLemma.co Inv.inv _ _ q76)
   have q78 := Money.NormLemma.tr _ _ _ q77 (Money.NormLemma.ticomm q32 q19)
   have q79 := Money.NormLemma.tr _ _ _ (@Money.Translate.rdiv _ _) q78
   have q80 := Money.Translate.r_eq _ _ _ _ q79 (Money.Translate.nmul (pop z) (pop y))
   have q90 := Money.payRight _ _ _ q48 _ (@Money.payLeft 1 q69 _ q37 q26 (@Money.payLeft 1 q27 _ _ q26 (@Money.payLeaf 1 1 q26)))
   have q91 := Money.payRight _ _ _ (Money.scale 2 q26) _ (@Money.payRight 1 q68 _ q24 q20 (@Money.payLeaf 1 1 q20))
   have q92 := Money.payRight _ _ _ q48 _ (Money.payLeft _ _ _ q37 _ q91)
   let q94 := Money.scale 2 q20
   let q95 := q24 + q94
   have q96 := Money.payLeft _ _ _ q95 _ (Money.payLeaf 1 1 q26)
   have q97 := Money.payRight _ _ _ q48 _ (Money.payLeft _ _ _ q37 _ q96)
   have q98 := Money.payLeft _ _ _ q46 _ (Money.payLeaf 1 1 q44)
   have q99 := Money.payRight _ _ _ q41 _ (Money.payRight _ _ _ q43 _ q98)
   let q100 := q27 + q95 + q37
   let q101 := Money.scale 2 q44 + q46
   have q102 := Money.payLeft _ _ _ q101 _ (Money.payLeaf 1 1 q42)
   have q103 := Money.payLeft _ _ _ q100 _ (Money.payRight _ _ _ q41 _ q102)
   have q104 := Money.payPlus _ _ _ _ _ _ (Money.payLeft _ _ _ q100 _ q99) q103
   have q106 := Money.payLeft _ _ _ q37 _ (@Money.payRight 1 _ q95 q27 _ (@Money.payLeft 1 _ q24 q94 _ (@Money.payLeaf 0 1 _)))
   let q107 := Money.scale 2 q42
   have q108 := Money.payRight _ _ _ (q41 + (q107 + q101)) _ q106
   have q109 := Money.payRight _ _ _ (Money.scale 2 q44) _ (Money.payLeaf 1 1 q45)
   have q110 := Money.payRight _ _ _ q41 _ (Money.payRight _ _ _ q107 _ q109)
   let q111 := Money.scale 0 (log q23)
   let q112 := q27 + (q111 + q94)
   let q113 := q112 + q37
   have q114 := Money.payRight _ _ _ q39 _ (Money.payLeaf 1 1 q40)
   let q115 := q39 + Money.scale 2 q40
   let q116 := Money.scale 2 q44 + Money.scale 2 q45
   have q117 := Money.payLeft _ _ _ q113 _ (Money.payLeft 1 q41 q115 (q107 + q116) q40 q114)
   have q118 := Money.payPlus _ _ _ _ _ _ (Money.payLeft _ _ _ q113 _ q110) q117
   let q120 := q43 + q116
   have q121 := Money.payLeft _ _ _ q113 _ (Money.payLeft _ _ _ q120 _ q114)
   have q122 := Money.payLeft _ _ _ q116 _ (Money.payLeaf 1 1 q42)
   have q123 := Money.payRight 1 q120 (q107 + q116) q115 q42 q122
   have q124 := Money.payPlus _ _ _ _ _ _ q121 (Money.payLeft _ _ _ q113 _ q123)
   have q125 := Money.payLeft _ _ _ (Money.scale 1 q40) _ (Money.payLeaf 1 1 (log q28))
   have q126 := Money.payLeft _ _ _ q113 _ (Money.payLeft _ _ _ q120 _ q125)
   have q132 := fun (q127 : 0 < q23) (q128 : 0 ≤ q21) => have q131 := (fun (q129 : q22 ≤ 0) => Money.absurdLe _ _ (Money.DB.mulNB _ _ q128 q129) q127 :); (Money.refuteLe _ _ q131 :)
   have q137 := Money.payPlus _ _ _ _ _ _ (@Money.payLeft 1 _ _ q113 q45 (@Money.payRight 1 _ q120 q41 q45 (@Money.payRight 1 q101 q116 q43 q45 q109))) q126
   have q138 := Money.payRight _ _ _ (q41 + (q43 + q101)) _ (@Money.payRight 1 q37 _ q112 q30 (@Money.payLeft 1 q31 _ _ q30 (@Money.payLeaf 1 1 q30)))
   have q144 := fun (q139 : 0 < q23) (q140 : 0 ≤ q22) => have q143 := (fun (q141 : q21 ≤ 0) => Money.absurdLe _ _ (Money.DB.mulBN _ _ q141 q140) q139 :); (Money.refuteLe _ _ q143 :)
   have q148 := Money.payRight _ _ _ q48 _ (@Money.payRight 1 q37 _ q112 q33 (@Money.payRight 1 _ _ q31 q33 (@Money.payLeft 1 q34 _ _ q33 (Money.payLeaf 1 1 q33))))
   have q150 := Money.payLeft _ _ _ q37 _ (@Money.payRight 1 _ _ q27 q20 (@Money.payRight 1 q68 q94 q111 q20 (@Money.payLeaf 1 1 q20)))
   have q151 := Money.payPlus _ _ _ _ _ _ (Money.payRight _ _ _ q48 _ q150) q148
   have q152 := Money.payRight _ _ _ (q27 + (q111 + q68)) _ (@Money.payRight 1 _ _ q31 q36 (@Money.payRight 1 _ _ q34 q36 (@Money.payLeaf 1 1 q36)))
   have q155 := Money.payLeft _ _ _ q37 _ (@Money.payRight 1 _ _ q27 _ (@Money.payLeft 1 q111 q24 q68 _ (@Money.payLeaf 0 1 _)))
   have q159 := fun (q81 : 0 < q19) (q82 : q26 = q44 + q42) (q83 : 0 ≤ q35) (q84 : @LT.lt ℝ _ 0 (Nat.cast b)) (q85 : 0 < q17) (q86 : 0 ≤ q21) (q87 : 0 ≤ q22) (q88 : q20 = -q26) => have q93 := (Money.payLe _ _ _ _ _ _
     (Money.payNeg _ _ _ _ q90) q92 (@Money.flipEq q20 _ q88) :); have q105 := (Money.payLe _ _ _ _ _ _ q97 q104 (@Money.weakenEq q26 _ q82) :); have q158 := (fun (q89 : q35 < q23) => have q119 := (Money.payLe _ _ _ _ _ _ q108 q118
     (@Money.weakenEq _ _ (@Money.DB.mulLogP q21 q22 (@Money.stepLT _ q35 q23 q83 q89))) :); have q133 := (Money.protectCut _ q132 (Money.stepLT _ _ _ q83 q89) q86 :); have q134 := (Money.DB.mulLogP _ _ (Money.DB.mulPP _ _ q133 q85) :);
     have q135 := (Money.payLe _ _ _ _ _ _ q124 q126 (Money.flipEq _ _ q134) :); have q136 := (Money.stepLL _ _ _ (Money.stepLL _ _ _ q93 q105) (Money.stepLL _ _ _ q119 q135) :); have q145 := (Money.protectCut _ q144
     (Money.stepLT _ _ _ q83 q89) q87 :); have q146 := (Money.DB.mulPP _ _ q145 (Money.DB.mulPP _ _ q133 q85) :); have q147 := (Money.payLe _ _ _ _ _ _ q137 q138 (Money.flipEq _ _ (Money.DB.mulLogP _ _ q146)) :);
     have q149 := (Money.payLe _ _ _ _ _ _ (@Money.payPlus 1 _ _ _ q44 q30 (@Money.payLeft 1 q48 _ q113 q44 q99) q138) q148 (@Money.flipEq q33 _ (@Money.DB.mulLogP _ q29 (@Money.DB.mulPP _ q29 q84 q146))) :);
     have q153 := (Money.DB.mulPP _ _ q81 (Money.DB.mulPP _ _ q84 q146) :); have q154 := (Money.payLe _ _ _ _ _ _ q151 (Money.payRight _ _ _ q48 _ q152) (Money.flipEq _ _ (Money.DB.mulLogP _ _ q153)) :);
     have q156 := (Money.payLt _ _ _ _ _ _ (Money.payRight _ _ _ q48 _ q152) (Money.payRight _ _ _ q48 _ q155) (Money.DB.logPosLt _ _ q153 q89) :); have q157 := (Money.stepLT _ _ _ (Money.stepLL _ _ _ q147 q149)
     (Money.stepLT _ _ _ q154 q156) :); (Money.crash _ (Money.stepLT _ _ _ q136 q157) :) :); (Money.refuteLt _ _ q158 :)
   have q160 := Money.DB.Same.nn (Money.DB.invSame q18) (Money.Translate.nn _ _ q76)
   have q161 := Money.Translate.nn _ _ (Money.NormLemma.rr (Nat.cast b))
   have q162 := Money.DB.mulNN _ _ (Money.Translate.nn _ _ (Money.NormLemma.rr q21)) (Money.Translate.nn _ _ q73)
   have q163 := Money.DB.mulNN _ _ q160 (Money.DB.mulNN _ _ q161 q162)
   have q164 := Money.protectCut _ q159 (Money.DB.Same.pos (Money.DB.invSame q18) q62) (Money.DB.mulLogP _ _ q62) q163 (Money.Translate.yes _ _ q59 hb) q61 (Money.Translate.nn _ _ (Money.NormLemma.rr q21)) (Money.Translate.nn _ _
     (Money.NormLemma.rr q22)) (log_inv q18)
   let q168 := q34 + q66
   have q169 := Money.payLeft 1 q31 (Money.scale 2 q30) q168 q30 (Money.payLeaf 1 1 q30)
   have q170 := Money.payRight _ _ _ (q41 + (q54 + q47)) _ (Money.payRight _ _ _ q69 _ q169)
   have q171 := Money.payPlus _ _ _ _ _ _ (@Money.payLeft 1 q65 _ _ q44 q55) q170
   have q177 := fun (q172 : 0 < q35) (q173 : 0 ≤ q19) => have q176 := (fun (q174 : q32 ≤ 0) => Money.absurdLe _ _ (Money.DB.mulNB _ _ q173 q174) q172 :); (Money.refuteLe _ _ q176 :)
   have q181 := Money.payRight _ _ _ (Money.scale 1 q44) _ (Money.payLeaf 1 1 q45)
   have q182 := Money.payRight _ _ _ q41 _ (Money.payRight _ _ _ q54 _ q181)
   let q183 := q31 + q168
   let q184 := q69 + q183
   have q185 := Money.payPlus _ _ _ _ _ _ (Money.payLeft _ _ _ q184 _ q182) (@Money.payLeft 1 _ _ q184 _ (@Money.payLeft 1 q41 _ _ _ q125))
   have q191 := fun (q186 : 0 < q32) (q187 : @LE.le ℝ _ 0 (Nat.cast b)) => have q190 := (fun (q188 : q29 ≤ 0) => Money.absurdLe _ _ (Money.DB.mulNB _ _ q187 q188) q186 :); (Money.refuteLe _ _ q190 :)
   have q194 := Money.payLeft _ _ _ (Money.scale 1 q44 + Money.scale 2 q45) _ (Money.payLeaf 0 1 q42)
   have q195 := Money.payLeft _ _ _ q184 _ (Money.payRight _ _ _ q115 _ q194)
   have q196 := Money.payPlus _ _ _ _ _ _ (@Money.payLeft 1 _ _ q184 q40 (@Money.payLeft 1 q41 q115 _ q40 q114)) q195
   have q202 := fun (q197 : 0 < q29) (q198 : 0 ≤ q21) => have q201 := (fun (q199 : q28 ≤ 0) => Money.absurdLe _ _ (Money.DB.mulNB _ _ q198 q199) q197 :); (Money.refuteLe _ _ q201 :)
   have q205 := Money.payPlus _ _ _ _ _ _ (@Money.payLeft 1 q48 _ q184 q45 (@Money.payRight 1 _ _ q41 q45 (@Money.payRight 1 q47 _ q43 q45 q181))) (@Money.payLeft 1 _ _ q184 q40 (@Money.payLeft 1 q41 q115 _ q40 q114))
   have q206 := Money.payLeft _ _ _ q183 _ (@Money.payRight 1 _ _ q27 _ (@Money.payLeft 1 q24 _ q68 _ (@Money.payLeaf 1 1 _)))
   have q212 := fun (q207 : 0 < q29) (q208 : 0 ≤ q28) => have q211 := (fun (q209 : q21 ≤ 0) => Money.absurdLe _ _ (Money.DB.mulBN _ _ q209 q208) q207 :); (Money.refuteLe _ _ q211 :)
   have q219 := fun (q214 : 0 < q28) (q215 : 0 ≤ q17) => have q218 := (fun (q216 : q22 ≤ 0) => Money.absurdLe _ _ (Money.DB.mulBN _ _ q216 q215) q214 :); (Money.refuteLe _ _ q218 :)
   have q223 := Money.payRight _ _ _ q69 _ (@Money.payRight 1 q168 _ q31 q36 (@Money.payRight 1 q66 _ q34 q36 (@Money.payLeaf 0 1 q36)))
   have q227 := fun (q16 : ¬HMul.hMul (α := ℝ) (Nat.cast (Nat.card I * pop y)) (Nat.cast (pop z * b)) / Nat.cast (Nat.card I * b) = Nat.cast (pop z * pop y)) => have q165 := (Money.Translate.ne_gt _ _
     (Money.Translate.no _ _ q80 q16) q164 :); have q166 := (Money.DB.mulLogP _ _ (Money.stepLT _ _ _ q72 q165) :); have q167 := (Money.payLe _ _ _ _ _ _ (Money.payRight _ _ _ q65 _ q64) q71 (Money.weakenEq _ _ q166) :);
     have q178 := (Money.protectCut _ q177 (Money.stepLT _ _ _ q72 q165) q160 :); have q179 := (Money.payLe _ _ _ _ _ _ (Money.payRight _ _ _ q65 _ q70) q171 (Money.weakenEq _ _ (Money.DB.mulLogP _ _ q178)) :);
     have q180 := (Money.stepLL _ _ _ (Money.stepLL _ _ _ q52 q63) (Money.stepLL _ _ _ q167 q179) :); have q192 := (Money.DB.mulLogP _ _ (Money.protectCut _ q191 q178 q161) :); have q193 := (Money.payLe _ _ _ _ _ _ q170 q185
     (Money.weakenEq _ _ q192) :); have q203 := (Money.protectCut _ q202 (Money.protectCut _ q191 q178 q161) (Money.Translate.nn _ _ (Money.NormLemma.rr q21)) :); have q204 := (Money.payLe _ _ _ _ _ _ (@Money.payLeft 1 _ _ q184 _
     (@Money.payLeft 1 q41 _ _ _ q125)) q196 (Money.weakenEq _ _ (Money.DB.mulLogP _ _ q203)) :); have q213 := (Money.protectCut _ q212 (Money.protectCut _ q191 q178 q161) (Money.Translate.nn _ _ q73) :);
     have q220 := (Money.protectCut _ q219 q203 (Money.Translate.nn _ _ (Money.NormLemma.rr q17)) :); have q221 := (Money.DB.mulLogP _ _ (Money.DB.mulPP _ _ q213 q220) :); have q222 := (Money.payLe _ _ _ _ _ _ q205
     (Money.payRight _ _ _ q48 _ q206) (Money.flipEq _ _ q221) :); have q224 := (Money.DB.logPosLt _ _ (Money.DB.mulPP _ _ q213 q220) q165 :); have q225 := (Money.payLt _ _ _ _ _ _ (Money.payRight _ _ _ q48 _ q206)
     (Money.payRight _ _ _ q48 _ q223) q224 :); have q226 := (Money.stepLT _ _ _ (Money.stepLL _ _ _ q193 q204) (Money.stepLT _ _ _ q222 q225) :); (Money.crash _ (Money.stepLT _ _ _ q180 q226) :)
   have q228 := Eq.mpr (id q14) (Eq.mpr (id q15) (Classical.byContradiction q227))
   exact Eq.mpr (id q6) (Eq.mpr (id q8) (Eq.mpr (id q13) q228)))

/-- The binary case: discrepancies become Hamming errors.
The row mask `z` indicates rows where set inclusion goes one way;
since prefixes, it goes the other way elsewhere. -/
private lemma binary (hb : 0 < b) {σ : Equiv.Perm (I × Fin b)} (K : Cuts t σ)
    (p q : I × Fin b → Prop) (y : Fin b → Prop)
    (hp : ∀ i, Antitone (fun j => p (i, j))) (hq : ∀ i, Antitone (fun j => q (i, j)))
    (hy : Antitone y)
    (row : ∀ i, Same (fun j => q (i, j)) (fun j => p (σ (i, j))))
    (eq : pop q = pop (fun ij : I × Fin b => y ij.2)) :
    (pop (fun ij => q ij ≠ y ij.2) : ℝ) ≤ 2 * (Nat.card (I × Fin b) / (t : ℝ) ^ 16) := by
  let z i := y ≤ fun j => q (i, j)
  have d : pop q = pop p := ((Same.row row).trans (Same.pull _ _)).pop id
  have e : pop (fun ij => q ij ∧ z ij.1) = pop (fun ij => p (σ ij) ∧ z ij.1) :=
    (Same.row (fun i => (row i).map (fun v => v ∧ z i))).pop id
  have h := K p z hp
  rw [gap, ← e, ← d, eq, prediction hb y z] at h
  rw [hamming q (fun ij => y ij.2) (fun ij => z ij.1) eq]
  · exact mul_le_mul_of_nonneg_left h (by norm_num)
  · exact fun ⟨i, j⟩ => ⟨fun h => h j, fun h => (compare_prefix (hq i) hy).resolve_right h j⟩

set_option maxHeartbeats 4000000 in
/-- Existence of a two-sort mixer; union bound over label thresholds. -/
lemma mixer (ht : 256 ≤ t) (hb : b = t ^ 128) :
    ∃ σ : Equiv.Perm (I × Fin b), Mixer t σ := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   have q12 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 65)
   have q13 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.L 0) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q14 := Oom.fuse_both _ _ _ _ _ _ q13 Oom.dotU (Int.negSucc 0) (Int.negSucc 63) (Int.negSucc 0) rfl
   have q18 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
   have q19 := Oom.fuse_left _ _ _ _ _ _ q18 (Oom.L (t ^ 8)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q20 := Oom.fuse_cancel _ _ _ _ _ _ q19 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q21 := Oom.fuse_both _ _ _ _ _ _ q20 Oom.dotU (Int.ofNat 0) (Int.negSucc 63) (Int.ofNat 64) (@Eq.refl ℤ (Int.ofNat 64))
   have q22 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (t ^ 8)) _ (@Eq.refl ℕ 8) (@Eq.refl Bool true)
   have q23 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 8)
   have q24 := Oom.fuse_left _ _ _ _ _ _ q23 (Oom.L t) (Int.negSucc 7) (Int.negSucc 0) rfl
   have q25 := Oom.fuse_cancel _ _ _ _ _ _ q24 (Oom.L (t ^ 8)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q26 := Oom.fuse_both _ _ _ _ _ _ q25 Oom.dotU (Int.ofNat 0) (Int.negSucc 63) (Int.ofNat 8) rfl
   have q27 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
   have q28 := Oom.fuse_cancel _ _ _ _ _ _ q27 (Oom.L t) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q29 := Oom.fuse_both _ _ _ _ _ _ q28 Oom.dotU (Int.ofNat 8) (Int.negSucc 7) (Int.ofNat 0) rfl
   have q32 := fun (q30 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L t) (Oom.dot (Int.negSucc 0) (Oom.L 256) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ ht (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ _ _ _ _ rfl) q30)
   have q33 := Oom.fuse_left _ _ _ _ _ _ q18 (Oom.L 256) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q34 := Oom.fuse_cancel _ _ _ _ _ _ q33 (Oom.L t) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q35 := Oom.fuse_both _ _ _ _ _ _ q34 Oom.dotU (Int.ofNat 0) (Int.negSucc 7) (Int.ofNat 8) rfl
   have q36 := Oom.fuse_cancel _ _ _ _ _ _ q27 (Oom.L 256) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q37 := Oom.fuse_both _ _ _ _ _ _ q36 Oom.dotU (Int.ofNat 8) (Int.negSucc 7) (Int.ofNat 0) rfl
   have q38 := Oom.fuse_pos _ _ _ _ _ _ q37 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 256 rfl 8 (@Eq.refl Bool true)))
   have q39 := Oom.fuse_neg _ _ _ _ _ _ q35 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q38
   have q40 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q32 q39)
   have q41 := Oom.fuse_pos _ _ _ _ _ _ q29 rfl rfl rfl true _ Oom.miss_zero q40
   have q42 := Oom.fuse_neg _ _ _ _ _ _ q26 rfl rfl rfl false false q41
   have q43 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (t ^ 8)) (Oom.dot (Int.negSucc 7) (Oom.L t) Oom.dotZ)))) _ q22 q42
   have q44 := Oom.fuse_cancel _ _ _ _ _ _ q27 (Oom.L (t ^ 8)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q45 := Oom.fuse_both _ _ _ _ _ _ q44 Oom.dotU (Int.ofNat 64) (Int.negSucc 63) (Int.ofNat 0) rfl
   have q46 := Oom.fuse_pos _ _ _ _ _ _ q45 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q43)
   have q47 := Oom.fuse_neg _ _ _ _ _ _ q21 rfl rfl rfl false false q46
   have q50 := fun (q11 : Nat.le (t ^ 8) 0) => have q17 := (fun (q15 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 0) (Oom.dot (Int.negSucc 0) (Oom.L (t ^ 8)) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ q11
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q15) :); have q48 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q17 q47) :); have q49 := (Oom.fuse_pos _ _ _ _ _ _ q14 rfl rfl rfl false _ (Oom.miss_neg false
     (Int.negSucc 0) rfl) q48 :); (Oom.Laws.L_zeroRow _ rfl q49 :)
   have q54 := Money.payLeft _ _ _ (Money.scale 32000 (log (Nat.cast t))) _ (Money.payLeaf 0 2000 (log (Nat.cast t ^ 8)))
   have q58 := Money.payRight _ _ _ (Money.scale 0 (log (Nat.cast t ^ 8))) _ (Money.payLeaf 32000 16000 (log (Nat.cast t)))
   have q63 := Money.weakenEq _ _ (Money.DB.powLog (Nat.cast t) 8)
   have q64 := Money.payRight _ _ _ (Money.scale 0 (log (Nat.cast t ^ 8))) _ (Money.payLeaf 16000 32000 (log (Nat.cast t)))
   have q69 := Money.payLeft _ _ _ (Money.scale 2000 (log (Nat.cast t ^ 16)⁻¹) + Money.scale 2000 (log (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t))) _ (Money.payLeaf 2000 2000 (log (Nat.cast t ^ 16)))
   have q70 := Money.payLeft _ _ _ (Money.scale 2000 (log (Nat.cast (Nat.card (I × Fin b)))) + Money.scale 2000 (log ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t))) + (Money.scale 2000 (log
     (Money.NormLemma.qp 1 0 * ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t)))) + Money.scale 14000 (log (Money.NormLemma.qp 255 0)))) _ q69
   have q72 := Money.flipEq _ _ (Money.DB.powLog (Nat.cast t) 16)
   have q73 := Money.payLeft _ _ _ (Money.scale 2000 (log (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t))) _ (Money.payLeaf 0 2000 (log (Nat.cast t ^ 16)⁻¹))
   have q74 := Money.payRight _ _ _ (Money.scale 4000 (log (Nat.cast t ^ 16))) _ q73
   have q75 := Money.payLeft _ _ _ (Money.scale 2000 (log (Nat.cast (Nat.card (I × Fin b)))) + Money.scale 2000 (log ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t))) + (Money.scale 2000 (log
     (Money.NormLemma.qp 1 0 * ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t)))) + Money.scale 14000 (log (Money.NormLemma.qp 255 0)))) _ q74
   have q77 := Money.payLeft _ _ _ (Money.scale 0 (log (Nat.cast t ^ 16)⁻¹) + Money.scale 2000 (log (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t))) _ (Money.payLeaf 2000 2000 (log (Nat.cast t ^ 16)))
   have q78 := Money.payLeft _ _ _ (Money.scale 2000 (log (Nat.cast (Nat.card (I × Fin b)))) + Money.scale 2000 (log ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t))) + (Money.scale 2000 (log
     (Money.NormLemma.qp 1 0 * ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t)))) + Money.scale 14000 (log (Money.NormLemma.qp 255 0)))) _ q77
   have q83 := Money.payRight _ _ _ (Money.scale 762522000 (log (Money.NormLemma.qp 1 0))) _ (Money.payLeaf 14000 14000 (log 1))
   have q84 := Money.payRight _ _ _ (Money.scale 528502612 1) _ q83
   have q88 := Money.payLeaf 762410000 112000 (log (Money.NormLemma.qp 1 0))
   have q89 := Money.payLeft _ _ _ (Money.scale 14000 (log 1)) _ q88
   have q90 := Money.payRight _ _ _ (Money.scale 528502612 1) _ q89
   have q94 := Money.payLeaf 14000 14000 (log (Money.NormLemma.qp 255 0))
   have q95 := Money.payRight _ _ _ (Money.scale 2000 (log (Money.NormLemma.qp 1 0 * ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t))))) _ q94
   have q96 := Money.payRight _ _ _ (Money.scale 2000 (log (Nat.cast (Nat.card (I × Fin b)))) + Money.scale 2000 (log ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t)))) _ q95
   have q97 := Money.payRight _ _ _ (Money.scale 2000 (log (Nat.cast t ^ 16)) + (Money.scale 0 (log (Nat.cast t ^ 16)⁻¹) + Money.scale 2000 (log (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t)))) _ q96
   have q105 := Money.payLeft _ _ _ (Money.scale 16000 (log (Nat.cast t))) _ (Money.payLeaf 0 2000 (log (Nat.cast t ^ 8)))
   have q114 := Money.NormLemma.rr (Nat.cast (Nat.card (I × Fin b)))
   have q117 := Money.NormLemma.co₂ HPow.hPow _ _ _ _ (Money.NormLemma.rr (Nat.cast t)) (Money.NormLemma.qp_nat 7)
   have q118 := Money.NormLemma.tr _ _ _ q117 (Money.NormLemma.rpnat (Nat.cast t) 7)
   have q119 := Money.NormLemma.tr _ _ _ (Money.Translate.rpowN (Nat.cast t) 8) q118
   have q120 := Money.NormLemma.tr _ _ _ (Money.Translate.npow t 8) q119
   have q127 := Money.payLeaf 0 2000 (log (Money.NormLemma.qp 1 0 * ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t))))
   have q128 := Money.payLeft _ _ _ (Money.scale 28000 (log (Money.NormLemma.qp 255 0))) _ q127
   have q129 := Money.payRight _ _ _ (Money.scale 2000 (log (Nat.cast (Nat.card (I × Fin b)))) + Money.scale 2000 (log ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t)))) _ q128
   have q130 := Money.payRight _ _ _ (Money.scale 2000 (log (Nat.cast t ^ 16)) + (Money.scale 0 (log (Nat.cast t ^ 16)⁻¹) + Money.scale 2000 (log (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t)))) _ q129
   have q132 := Money.payLeaf 762410000 2000 (log (Money.NormLemma.qp 1 0))
   have q133 := Money.payLeft _ _ _ (Money.scale 14000 (log 1)) _ q132
   have q134 := Money.payRight _ _ _ (Money.scale 528502612 1) _ q133
   have q137 := Money.payLeaf 2000 2000 (log ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t)))
   have q138 := Money.payRight _ _ _ (Money.scale 2000 (log (Nat.cast (Nat.card (I × Fin b))))) _ q137
   have q139 := Money.payLeft _ _ _ (Money.scale 0 (log (Money.NormLemma.qp 1 0 * ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t)))) + Money.scale 28000 (log (Money.NormLemma.qp 255 0))) _ q138
   have q140 := Money.payRight _ _ _ (Money.scale 2000 (log (Nat.cast t ^ 16)) + (Money.scale 0 (log (Nat.cast t ^ 16)⁻¹) + Money.scale 2000 (log (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t)))) _ q139
   have q149 := @Finite.instProd _ _ qi1 (@Finite.of_fintype (Fin b) (Fin.fintype b))
   have q159 := @instReflLe (Fin t) Fin.instPartialOrder.toPreorder
   have q179 := Money.Translate.rdiv (Nat.cast (Nat.card (I × Fin b))) (Nat.cast t ^ 16)
   have q180 := Money.NormLemma.co₂ HPow.hPow _ _ _ _ (Money.NormLemma.rr (Nat.cast t)) (Money.NormLemma.qp_nat 15)
   have q181 := Money.NormLemma.tr _ _ _ q180 (Money.NormLemma.rpnat (Nat.cast t) 15)
   have q182 := Money.NormLemma.tr _ _ _ (Money.Translate.rpowN (Nat.cast t) 16) q181
   have q183 := Money.NormLemma.co₂ HMul.hMul _ _ _ _ q114 (Money.NormLemma.co Inv.inv _ _ q182)
   have q184 := Money.NormLemma.ticomm (Nat.cast (Nat.card (I × Fin b))) ((Nat.cast t ^ 16)⁻¹)
   have q185 := Money.NormLemma.tr _ _ _ q179 (Money.NormLemma.tr _ _ _ q183 q184)
   have q186 := Money.NormLemma.co₂ HMul.hMul _ _ _ _ (Money.NormLemma.qp_nat 1) q185
   have q187 := Money.NormLemma.co₂ HMul.hMul _ _ _ _ (Money.NormLemma.rr (Nat.cast t)) q186
   have q188 := Money.NormLemma.ticomm (Nat.cast t) (Money.NormLemma.qp 1 0 * ((Nat.cast t ^ 16)⁻¹ * Nat.cast (Nat.card (I × Fin b))))
   have q189 := Money.NormLemma.tiass (Money.NormLemma.qp 1 0) ((Nat.cast t ^ 16)⁻¹ * Nat.cast (Nat.card (I × Fin b))) (Nat.cast t)
   have q190 := Money.NormLemma.tiass ((Nat.cast t ^ 16)⁻¹) (Nat.cast (Nat.card (I × Fin b))) (Nat.cast t)
   have q191 := Money.NormLemma.co₂ HMul.hMul _ _ _ _ (Money.NormLemma.rr (Money.NormLemma.qp 1 0)) q190
   have q192 := Money.NormLemma.tr _ _ _ q188 (Money.NormLemma.tr _ _ _ q189 q191)
   have q195 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q198 := @IsOrderedAddMonoid.toAddLeftMono _ _ _ instIsOrderedAddMonoid
   have q202 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1025)
   have q203 := Oom.fuse_cancel _ _ _ _ _ _ q202 (Oom.L 0) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q204 := Oom.fuse_both _ _ _ _ _ _ q203 Oom.dotU (Int.negSucc 0) (Int.negSucc 1023) (Int.negSucc 0) rfl
   have q208 := Oom.fuse_cancel _ _ _ _ _ _ q27 (Oom.L b) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q209 := Oom.fuse_both _ _ _ _ _ _ q208 Oom.dotU (Int.ofNat 1024) (Int.negSucc 1023) (Int.ofNat 0) rfl
   have q212 := fun (q210 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L b) (Oom.dot (Int.negSucc 0) (Oom.L (t ^ 128)) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ hb))
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q210)
   have q213 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (t ^ 128)) _ (@Eq.refl ℕ 128) (@Eq.refl Bool true)
   have q214 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 128)
   have q215 := Oom.fuse_left _ _ _ _ _ _ q214 (Oom.L t) (Int.negSucc 127) (Int.negSucc 0) rfl
   have q216 := Oom.fuse_cancel _ _ _ _ _ _ q215 (Oom.L (t ^ 128)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q217 := Oom.fuse_both _ _ _ _ _ _ q216 Oom.dotU (Int.ofNat 0) (Int.negSucc 1023) (Int.ofNat 8) rfl
   have q218 := Oom.fuse_neg _ _ _ _ _ _ q217 rfl rfl rfl false false q41
   have q219 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (t ^ 128)) (Oom.dot (Int.negSucc 127) (Oom.L t) Oom.dotZ)))) _ q213 q218
   have q220 := Oom.fuse_cancel _ _ _ _ _ _ q27 (Oom.L (t ^ 128)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q221 := Oom.fuse_both _ _ _ _ _ _ q220 Oom.dotU (Int.ofNat 1024) (Int.negSucc 1023) (Int.ofNat 0) rfl
   have q222 := Oom.fuse_pos _ _ _ _ _ _ q221 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q219)
   have q223 := Oom.fuse_left _ _ _ _ _ _ q18 (Oom.L (t ^ 128)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q224 := Oom.fuse_cancel _ _ _ _ _ _ q223 (Oom.L b) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q225 := Oom.fuse_both _ _ _ _ _ _ q224 Oom.dotU (Int.ofNat 0) (Int.negSucc 1023) (Int.ofNat 1024) (@Eq.refl ℤ (Int.ofNat 1024))
   have q226 := Oom.fuse_neg _ _ _ _ _ _ q225 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q222
   have q227 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q212 q226)
   have q228 := Oom.fuse_pos _ _ _ _ _ _ q209 rfl rfl rfl true _ Oom.miss_zero q227
   have q229 := Oom.fuse_left _ _ _ _ _ _ q18 (Oom.L b) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q230 := Oom.fuse_cancel _ _ _ _ _ _ q229 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q231 := Oom.fuse_both _ _ _ _ _ _ q230 Oom.dotU (Int.ofNat 0) (Int.negSucc 1023) (Int.ofNat 1024) rfl
   have q232 := Oom.fuse_neg _ _ _ _ _ _ q231 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q228
   have q235 := fun (q201 : Nat.le b 0) => have q207 := (fun (q205 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 0) (Oom.dot (Int.negSucc 0) (Oom.L b) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ q201
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q205) :); have q233 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q207 q232) :); have q234 := (Oom.fuse_pos _ _ _ _ _ _ q204 rfl rfl rfl false _
     (Oom.miss_neg false (Int.negSucc 0) rfl) q233 :); (Oom.Laws.L_zeroRow _ rfl q234 :)
   have q263 := Money.payLeaf 2000 2000 (log (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t))
   have q264 := Money.payRight _ _ _ (Money.scale 2000 (log (Nat.cast t ^ 16)⁻¹)) _ q263
   have q265 := Money.payRight _ _ _ (Money.scale 2000 (log (Nat.cast t ^ 16))) _ q264
   have q266 := Money.payLeft _ _ _ (Money.scale 2000 (log (Nat.cast (Nat.card (I × Fin b)))) + Money.scale 2000 (log ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t))) + (Money.scale 0 (log
     (Money.NormLemma.qp 1 0 * ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t)))) + Money.scale 28000 (log (Money.NormLemma.qp 255 0)))) _ q265
   have q273 := fun (q269 : 0 < Money.NormLemma.qp 1 0 * ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t))) => have q272 := (fun (q270 : (HPow.hPow (α := ℝ) (Nat.cast t) (nat_lit 16))⁻¹ * HMul.hMul (α := ℝ) (Nat.cast
     (Nat.card (I × Fin b))) (Nat.cast t) ≤ OfNat.ofNat (nat_lit 0)) => Money.absurdLe _ _ (@Money.DB.Same.np _ _ (@Money.DB.scaleSame 1 0 _) q270) q269 :); (Money.refuteLe _ _ q272 :)
   have q276 := Money.payLeaf 2000 2000 (log (Nat.cast (Nat.card (I × Fin b))))
   have q277 := Money.payLeft _ _ _ (Money.scale 2000 (log ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t)))) _ q276
   have q278 := Money.payLeft _ _ _ (Money.scale 0 (log (Money.NormLemma.qp 1 0 * ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t)))) + Money.scale 28000 (log (Money.NormLemma.qp 255 0))) _ q277
   have q279 := Money.payRight _ _ _ (Money.scale 2000 (log (Nat.cast t ^ 16)) + (Money.scale 2000 (log (Nat.cast t ^ 16)⁻¹) + Money.scale 2000 (log (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t)))) _ q278
   have q281 := Money.payRight _ _ _ (Money.scale 2000 (log (Nat.cast t ^ 8))) _ (Money.payLeaf 16000 2000 (log (Nat.cast t)))
   have q290 := fun (q285 : @LT.lt ℝ _ 0 ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t))) (q286 : OfNat.ofNat (nat_lit 0) ≤ (HPow.hPow (α := ℝ) (Nat.cast t) (nat_lit 16))⁻¹) => have q289 := (fun (q287 : HMul.hMul
     (α := ℝ) (Nat.cast (Nat.card (I × Fin b))) (Nat.cast t) ≤ OfNat.ofNat (nat_lit 0)) => Money.absurdLe _ _ (Money.DB.mulNB _ _ q286 q287) q285 :); (Money.refuteLe _ _ q289 :)
   have q291 := Money.DB.Same.nn (Money.DB.invSame (Nat.cast t ^ 16)) (Money.DB.evenNN (Nat.cast t) 8)
   have q294 := Money.payLeft _ _ _ (Money.scale 762412000 (log (Money.NormLemma.qp 1 0)) + Money.scale 14000 (log 1)) _ (Money.payLeaf 0 528502612 1)
   have q298 := Money.payLeaf 762412000 762520000 (log (Money.NormLemma.qp 1 0))
   have q299 := Money.payLeft _ _ _ (Money.scale 14000 (log 1)) _ q298
   have q305 := Money.payLeaf 762522000 762410000 (log (Money.NormLemma.qp 1 0))
   have q306 := Money.payLeft _ _ _ (Money.scale 14000 (log 1)) _ q305
   have q312 := Money.payRight _ _ _ (Money.scale 0 (log (Money.NormLemma.qp 1 0 * ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t))))) _ q94
   have q313 := Money.payRight _ _ _ (Money.scale 4000 (log (Nat.cast (Nat.card (I × Fin b)))) + Money.scale 2000 (log ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t)))) _ q312
   have q314 := Money.payRight _ _ _ (Money.scale 2000 (log (Nat.cast t ^ 16)) + (Money.scale 2000 (log (Nat.cast t ^ 16)⁻¹) + Money.scale 2000 (log (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t)))) _ q313
   have q316 := Money.payRight _ _ _ (Money.scale 2000 (log (Nat.cast t ^ 8))) _ (Money.payLeaf 18000 14000 (log (Nat.cast t)))
   have q320 := Money.Translate.n_le _ _ _ _ (Money.NormLemma.qp_nat 255) (Money.NormLemma.rr (Nat.cast t))
   have q321 := Money.DB.logPosLe _ _ (Money.NormLemma.qp_pos 255 0) (Money.Translate.yes _ _ q320 ht)
   have q332 := fun (q327 : @LT.lt ℝ _ 0 (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t)) (q328 : @LE.le ℝ _ 0 (Nat.cast t)) => have q331 := (fun (q329 : @LE.le ℝ _ (Nat.cast (Nat.card (I × Fin b))) 0) => Money.absurdLe _ _
     (Money.DB.mulBN _ _ q329 q328) q327 :); (Money.refuteLe _ _ q331 :)
   have q333 := Money.Translate.nn _ _ (Money.NormLemma.rr (Nat.cast t))
   have q340 := Money.payLeft _ _ _ (Money.scale 14000 (log (Money.NormLemma.qp 255 0))) _ q127
   have q341 := Money.payRight _ _ _ (Money.scale 2000 (log (Nat.cast (Nat.card (I × Fin b)))) + Money.scale 2000 (log ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t)))) _ q340
   have q342 := Money.payRight _ _ _ (Money.scale 2000 (log (Nat.cast t ^ 16)) + (Money.scale 2000 (log (Nat.cast t ^ 16)⁻¹) + Money.scale 2000 (log (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t)))) _ q341
   have q351 := Money.payLeaf 1 1 (Money.NormLemma.qp 1 0 * ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t)))
   have q366 := fun (q1 : Equiv.Perm (I × Fin b)) (q2 : Cuts t q1) => have q364 := (fun {q3 : I × Fin b → Fin t} {q4 : I × Fin b → Fin t} {q5 : Fin b → Fin t} (q6 : Sorted q3) (q7 : Sorted q4) (q8 : Monotone q5) (q9 : ∀ (i : I), Same
     (fun j => q4 (i, j)) fun j => q3 (DFunLike.coe q1 (i, j))) (q10 : Same q4 fun (p : I × Fin b) => q5 p.2) => have q51 := (@Nat.le_div_iff_mul_le _ (pop fun p => q4 p ≠ q5 p.2) (Nat.card (I × Fin b)) (Nat.lt_of_not_ge q50) :);
     have q52 := (@congrArg _ Prop _ _ (fun _a => _a) (propext q51) :); have q55 := (Money.payLeft _ _ _ (Money.scale 2000 (log (Nat.cast t ^ 8 * Nat.cast (pop fun p => q4 p ≠ q5 p.2))) + Money.scale 2000 (log (Nat.cast (pop fun p =>
     q4 p ≠ q5 p.2)))) _ q54 :); have q56 := (Money.payRight _ _ _ (Money.scale 528502612 1 + (Money.scale 762522000 (log (Money.NormLemma.qp 1 0)) + Money.scale 14000 (log 1))) _ q55 :); have q57 := (Money.payLeft _ _ _ (Money.scale 2000
     (log (Nat.cast t ^ 16)) + (Money.scale 2000 (log (Nat.cast t ^ 16)⁻¹) + Money.scale 2000 (log (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t))) + (Money.scale 2000 (log (Nat.cast (Nat.card (I × Fin b)))) + Money.scale 2000 (log
     ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t))) + (Money.scale 2000 (log (Money.NormLemma.qp 1 0 * ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t)))) + Money.scale 14000 (log
     (Money.NormLemma.qp 255 0))))) _ q56 :); have q59 := (Money.payLeft _ _ _ (Money.scale 2000 (log (Nat.cast t ^ 8 * Nat.cast (pop fun p => q4 p ≠ q5 p.2))) + Money.scale 2000 (log (Nat.cast (pop fun p => q4 p ≠ q5 p.2)))) _ q58 :);
     have q60 := (Money.payRight _ _ _ (Money.scale 528502612 1 + (Money.scale 762522000 (log (Money.NormLemma.qp 1 0)) + Money.scale 14000 (log 1))) _ q59 :); have q61 := (Money.payLeft _ _ _ (Money.scale 2000 (log
     (Nat.cast t ^ 16)) + (Money.scale 2000 (log (Nat.cast t ^ 16)⁻¹) + Money.scale 2000 (log (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t))) + (Money.scale 2000 (log (Nat.cast (Nat.card (I × Fin b)))) + Money.scale 2000 (log
     ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t))) + (Money.scale 2000 (log (Money.NormLemma.qp 1 0 * ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t)))) + Money.scale 14000 (log
     (Money.NormLemma.qp 255 0))))) _ q60 :); have q62 := (Money.payScale 2000 8 (Money.scale 528502612 1 + (Money.scale 762522000 (log (Money.NormLemma.qp 1 0)) + Money.scale 14000 (log 1)) + (Money.scale 0 (log
     (Nat.cast t ^ 8)) + Money.scale 32000 (log (Nat.cast t)) + (Money.scale 2000 (log (Nat.cast t ^ 8 * Nat.cast (pop fun p => q4 p ≠ q5 p.2))) + Money.scale 2000 (log (Nat.cast (pop fun p => q4 p ≠ q5 p.2))))) + (Money.scale 2000 (log
     (Nat.cast t ^ 16)) + (Money.scale 2000 (log (Nat.cast t ^ 16)⁻¹) + Money.scale 2000 (log (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t))) + (Money.scale 2000 (log (Nat.cast (Nat.card (I × Fin b)))) + Money.scale 2000 (log
     ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t))) + (Money.scale 2000 (log (Money.NormLemma.qp 1 0 * ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t)))) + Money.scale 14000 (log
     (Money.NormLemma.qp 255 0)))))) (Money.scale 528502612 1 + (Money.scale 762522000 (log (Money.NormLemma.qp 1 0)) + Money.scale 14000 (log 1)) + (Money.scale 0 (log (Nat.cast t ^ 8)) + Money.scale 48000 (log
     (Nat.cast t)) + (Money.scale 2000 (log (Nat.cast t ^ 8 * Nat.cast (pop fun p => q4 p ≠ q5 p.2))) + Money.scale 2000 (log (Nat.cast (pop fun p => q4 p ≠ q5 p.2))))) + (Money.scale 2000 (log (Nat.cast t ^ 16)) + (Money.scale 2000 (log
     (Nat.cast t ^ 16)⁻¹) + Money.scale 2000 (log (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t))) + (Money.scale 2000 (log (Nat.cast (Nat.card (I × Fin b)))) + Money.scale 2000 (log ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card
     (I × Fin b)) * Nat.cast t))) + (Money.scale 2000 (log (Money.NormLemma.qp 1 0 * ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t)))) + Money.scale 14000 (log (Money.NormLemma.qp 255 0)))))) (log
     (Nat.cast t)) q61 :); have q65 := (Money.payLeft _ _ _ (Money.scale 2000 (log (Nat.cast t ^ 8 * Nat.cast (pop fun p => q4 p ≠ q5 p.2))) + Money.scale 2000 (log (Nat.cast (pop fun p => q4 p ≠ q5 p.2)))) _ q64 :);
     have q66 := (Money.payRight _ _ _ (Money.scale 528502612 1 + (Money.scale 762522000 (log (Money.NormLemma.qp 1 0)) + Money.scale 14000 (log 1))) _ q65 :); have q67 := (Money.payLeft _ _ _ (Money.scale 2000 (log
     (Nat.cast t ^ 16)) + (Money.scale 2000 (log (Nat.cast t ^ 16)⁻¹) + Money.scale 2000 (log (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t))) + (Money.scale 2000 (log (Nat.cast (Nat.card (I × Fin b)))) + Money.scale 2000 (log
     ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t))) + (Money.scale 2000 (log (Money.NormLemma.qp 1 0 * ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t)))) + Money.scale 14000 (log
     (Money.NormLemma.qp 255 0))))) _ q66 :); have q68 := (Money.payScale 2000 16 (Money.scale 528502612 1 + (Money.scale 762522000 (log (Money.NormLemma.qp 1 0)) + Money.scale 14000 (log 1)) + (Money.scale 0 (log
     (Nat.cast t ^ 8)) + Money.scale 16000 (log (Nat.cast t)) + (Money.scale 2000 (log (Nat.cast t ^ 8 * Nat.cast (pop fun p => q4 p ≠ q5 p.2))) + Money.scale 2000 (log (Nat.cast (pop fun p => q4 p ≠ q5 p.2))))) + (Money.scale 2000 (log
     (Nat.cast t ^ 16)) + (Money.scale 2000 (log (Nat.cast t ^ 16)⁻¹) + Money.scale 2000 (log (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t))) + (Money.scale 2000 (log (Nat.cast (Nat.card (I × Fin b)))) + Money.scale 2000 (log
     ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t))) + (Money.scale 2000 (log (Money.NormLemma.qp 1 0 * ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t)))) + Money.scale 14000 (log
     (Money.NormLemma.qp 255 0)))))) (Money.scale 528502612 1 + (Money.scale 762522000 (log (Money.NormLemma.qp 1 0)) + Money.scale 14000 (log 1)) + (Money.scale 0 (log (Nat.cast t ^ 8)) + Money.scale 48000 (log
     (Nat.cast t)) + (Money.scale 2000 (log (Nat.cast t ^ 8 * Nat.cast (pop fun p => q4 p ≠ q5 p.2))) + Money.scale 2000 (log (Nat.cast (pop fun p => q4 p ≠ q5 p.2))))) + (Money.scale 2000 (log (Nat.cast t ^ 16)) + (Money.scale 2000 (log
     (Nat.cast t ^ 16)⁻¹) + Money.scale 2000 (log (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t))) + (Money.scale 2000 (log (Nat.cast (Nat.card (I × Fin b)))) + Money.scale 2000 (log ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card
     (I × Fin b)) * Nat.cast t))) + (Money.scale 2000 (log (Money.NormLemma.qp 1 0 * ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t)))) + Money.scale 14000 (log (Money.NormLemma.qp 255 0)))))) (log
     (Nat.cast t)) q67 :); have q71 := (Money.payRight _ _ _ (Money.scale 528502612 1 + (Money.scale 762522000 (log (Money.NormLemma.qp 1 0)) + Money.scale 14000 (log 1)) + (Money.scale 0 (log (Nat.cast t ^ 8)) + Money.scale 16000 (log
     (Nat.cast t)) + (Money.scale 2000 (log (Nat.cast t ^ 8 * Nat.cast (pop fun p => q4 p ≠ q5 p.2))) + Money.scale 2000 (log (Nat.cast (pop fun p => q4 p ≠ q5 p.2)))))) _ q70 :); have q76 := (Money.payRight _ _ _
     (Money.scale 528502612 1 + (Money.scale 762522000 (log (Money.NormLemma.qp 1 0)) + Money.scale 14000 (log 1)) + (Money.scale 0 (log (Nat.cast t ^ 8)) + Money.scale 16000 (log (Nat.cast t)) + (Money.scale 2000 (log
     (Nat.cast t ^ 8 * Nat.cast (pop fun p => q4 p ≠ q5 p.2))) + Money.scale 2000 (log (Nat.cast (pop fun p => q4 p ≠ q5 p.2)))))) _ q75 :); have q79 := (Money.payRight _ _ _ (Money.scale 528502612 1 + (Money.scale 762522000 (log
     (Money.NormLemma.qp 1 0)) + Money.scale 14000 (log 1)) + (Money.scale 0 (log (Nat.cast t ^ 8)) + Money.scale 16000 (log (Nat.cast t)) + (Money.scale 2000 (log (Nat.cast t ^ 8 * Nat.cast (pop fun p => q4 p ≠ q5 p.2))) + Money.scale 2000
     (log (Nat.cast (pop fun p => q4 p ≠ q5 p.2)))))) _ q78 :); have q80 := (Money.payLe _ _ _ _ _ _ q76 (Money.payNeg _ _ _ _ q79) (Money.weakenEq _ _ (log_inv (Nat.cast t ^ 16))) :); have q81 := (Money.stepLL _ _ _
     (Money.payLe _ _ _ _ _ _ q68 q71 q72) q80 :); have q82 := (Money.stepLL _ _ _ (Money.payLe _ _ _ _ _ _ q57 q62 q63) q81 :); have q85 := (Money.payLeft _ _ _ (Money.scale 0 (log (Nat.cast t ^ 8)) + Money.scale 16000 (log
     (Nat.cast t)) + (Money.scale 2000 (log (Nat.cast t ^ 8 * Nat.cast (pop fun p => q4 p ≠ q5 p.2))) + Money.scale 2000 (log (Nat.cast (pop fun p => q4 p ≠ q5 p.2))))) _ q84 :); have q86 := (Money.payLeft _ _ _ (Money.scale 2000 (log
     (Nat.cast t ^ 16)) + (Money.scale 0 (log (Nat.cast t ^ 16)⁻¹) + Money.scale 2000 (log (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t))) + (Money.scale 2000 (log (Nat.cast (Nat.card (I × Fin b)))) + Money.scale 2000 (log
     ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t))) + (Money.scale 2000 (log (Money.NormLemma.qp 1 0 * ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t)))) + Money.scale 14000 (log
     (Money.NormLemma.qp 255 0))))) _ q85 :); have q87 := (Money.payLe _ _ _ _ _ _ (@Money.payZero 14000 _) q86 (Money.flipEq _ _ log_one) :); have q91 := (Money.payLeft _ _ _ (Money.scale 0 (log (Nat.cast t ^ 8)) + Money.scale 16000 (log
     (Nat.cast t)) + (Money.scale 2000 (log (Nat.cast t ^ 8 * Nat.cast (pop fun p => q4 p ≠ q5 p.2))) + Money.scale 2000 (log (Nat.cast (pop fun p => q4 p ≠ q5 p.2))))) _ q90 :); have q92 := (Money.payLeft _ _ _ (Money.scale 2000 (log
     (Nat.cast t ^ 16)) + (Money.scale 0 (log (Nat.cast t ^ 16)⁻¹) + Money.scale 2000 (log (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t))) + (Money.scale 2000 (log (Nat.cast (Nat.card (I × Fin b)))) + Money.scale 2000 (log
     ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t))) + (Money.scale 2000 (log (Money.NormLemma.qp 1 0 * ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t)))) + Money.scale 14000 (log
     (Money.NormLemma.qp 255 0))))) _ q91 :); have q93 := (Money.payScale 14000 8 (Money.scale 528502612 1 + (Money.scale 762410000 (log (Money.NormLemma.qp 1 0)) + Money.scale 14000 (log 1)) + (Money.scale 0 (log
     (Nat.cast t ^ 8)) + Money.scale 16000 (log (Nat.cast t)) + (Money.scale 2000 (log (Nat.cast t ^ 8 * Nat.cast (pop fun p => q4 p ≠ q5 p.2))) + Money.scale 2000 (log (Nat.cast (pop fun p => q4 p ≠ q5 p.2))))) + (Money.scale 2000 (log
     (Nat.cast t ^ 16)) + (Money.scale 0 (log (Nat.cast t ^ 16)⁻¹) + Money.scale 2000 (log (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t))) + (Money.scale 2000 (log (Nat.cast (Nat.card (I × Fin b)))) + Money.scale 2000 (log
     ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t))) + (Money.scale 2000 (log (Money.NormLemma.qp 1 0 * ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t)))) + Money.scale 14000 (log
     (Money.NormLemma.qp 255 0)))))) (Money.scale 528502612 1 + (Money.scale 762522000 (log (Money.NormLemma.qp 1 0)) + Money.scale 14000 (log 1)) + (Money.scale 0 (log (Nat.cast t ^ 8)) + Money.scale 16000 (log
     (Nat.cast t)) + (Money.scale 2000 (log (Nat.cast t ^ 8 * Nat.cast (pop fun p => q4 p ≠ q5 p.2))) + Money.scale 2000 (log (Nat.cast (pop fun p => q4 p ≠ q5 p.2))))) + (Money.scale 2000 (log (Nat.cast t ^ 16)) + (Money.scale 0 (log
     (Nat.cast t ^ 16)⁻¹) + Money.scale 2000 (log (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t))) + (Money.scale 2000 (log (Nat.cast (Nat.card (I × Fin b)))) + Money.scale 2000 (log ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card
     (I × Fin b)) * Nat.cast t))) + (Money.scale 2000 (log (Money.NormLemma.qp 1 0 * ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t)))) + Money.scale 14000 (log (Money.NormLemma.qp 255 0)))))) (log
     (Money.NormLemma.qp 1 0)) q92 :); have q98 := (Money.payRight _ _ _ (Money.scale 528502612 1 + (Money.scale 762410000 (log (Money.NormLemma.qp 1 0)) + Money.scale 14000 (log 1)) + (Money.scale 0 (log
     (Nat.cast t ^ 8)) + Money.scale 16000 (log (Nat.cast t)) + (Money.scale 2000 (log (Nat.cast t ^ 8 * Nat.cast (pop fun p => q4 p ≠ q5 p.2))) + Money.scale 2000 (log (Nat.cast (pop fun p => q4 p ≠ q5 p.2)))))) _ q97 :);
     have q99 := (Money.payLe _ _ _ _ _ _ (Money.payPlus _ _ _ _ _ _ q93 q86) q98 (@Money.flipEq _ _ (@Money.LogConst.splitLog 255 1 8 0 (@Eq.refl Bool true))) :); have q100 := (Money.payLeaf 0 2000 (log (Nat.cast t ^ 8 * Nat.cast (pop
     fun p => q4 p ≠ q5 p.2))) :); have q101 := (Money.payLeft _ _ _ (Money.scale 2000 (log (Nat.cast (pop fun p => q4 p ≠ q5 p.2)))) _ q100 :); have q102 := (Money.payRight _ _ _ (Money.scale 0 (log (Nat.cast t ^ 8)) + Money.scale 16000
     (log (Nat.cast t))) _ q101 :); have q103 := (Money.payRight _ _ _ (Money.scale 528502612 1 + (Money.scale 762410000 (log (Money.NormLemma.qp 1 0)) + Money.scale 14000 (log 1))) _ q102 :); have q104 := (Money.payLeft _ _ _
     (Money.scale 2000 (log (Nat.cast t ^ 16)) + (Money.scale 0 (log (Nat.cast t ^ 16)⁻¹) + Money.scale 2000 (log (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t))) + (Money.scale 2000 (log (Nat.cast (Nat.card
     (I × Fin b)))) + Money.scale 2000 (log ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t))) + (Money.scale 2000 (log (Money.NormLemma.qp 1 0 * ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card
     (I × Fin b)) * Nat.cast t)))) + Money.scale 28000 (log (Money.NormLemma.qp 255 0))))) _ q103 :); have q106 := (Money.payLeft _ _ _ (Money.scale 0 (log (Nat.cast t ^ 8 * Nat.cast (pop fun p => q4 p ≠ q5 p.2))) + Money.scale 2000 (log
     (Nat.cast (pop fun p => q4 p ≠ q5 p.2)))) _ q105 :); have q107 := (Money.payRight _ _ _ (Money.scale 528502612 1 + (Money.scale 762410000 (log (Money.NormLemma.qp 1 0)) + Money.scale 14000 (log 1))) _ q106 :);
     have q108 := (Money.payLeft _ _ _ (Money.scale 2000 (log (Nat.cast t ^ 16)) + (Money.scale 0 (log (Nat.cast t ^ 16)⁻¹) + Money.scale 2000 (log (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t))) + (Money.scale 2000 (log (Nat.cast
     (Nat.card (I × Fin b)))) + Money.scale 2000 (log ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t))) + (Money.scale 2000 (log (Money.NormLemma.qp 1 0 * ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card
     (I × Fin b)) * Nat.cast t)))) + Money.scale 28000 (log (Money.NormLemma.qp 255 0))))) _ q107 :); have q109 := (Money.payLeaf 2000 2000 (log (Nat.cast (pop fun p => q4 p ≠ q5 p.2))) :); have q110 := (Money.payRight _ _ _ (Money.scale 0
     (log (Nat.cast t ^ 8 * Nat.cast (pop fun p => q4 p ≠ q5 p.2)))) _ q109 :); have q111 := (Money.payRight _ _ _ (Money.scale 2000 (log (Nat.cast t ^ 8)) + Money.scale 16000 (log (Nat.cast t))) _ q110 :);
     have q112 := (Money.payRight _ _ _ (Money.scale 528502612 1 + (Money.scale 762410000 (log (Money.NormLemma.qp 1 0)) + Money.scale 14000 (log 1))) _ q111 :); have q113 := (Money.payLeft _ _ _ (Money.scale 2000 (log
     (Nat.cast t ^ 16)) + (Money.scale 0 (log (Nat.cast t ^ 16)⁻¹) + Money.scale 2000 (log (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t))) + (Money.scale 2000 (log (Nat.cast (Nat.card (I × Fin b)))) + Money.scale 2000 (log
     ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t))) + (Money.scale 2000 (log (Money.NormLemma.qp 1 0 * ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t)))) + Money.scale 28000 (log
     (Money.NormLemma.qp 255 0))))) _ q112 :); have q115 := (Money.Translate.nmul (pop fun p => q4 p ≠ q5 p.2) (t ^ 8) :); have q116 := (Money.NormLemma.rr (Nat.cast (pop fun p => q4 p ≠ q5 p.2)) :); have q121 := (Money.NormLemma.ticomm
     (Nat.cast (pop fun p => q4 p ≠ q5 p.2)) (Nat.cast t ^ 8) :); have q122 := (Money.NormLemma.tr _ _ _ (Money.NormLemma.co₂ HMul.hMul _ _ _ _ q116 q120) q121 :); have q123 := (Money.Translate.n_le _ _ _ _
     (Money.NormLemma.tr _ _ _ q115 q122) q114 :); have q131 := (Money.payRight _ _ _ (Money.scale 528502612 1 + (Money.scale 762410000 (log (Money.NormLemma.qp 1 0)) + Money.scale 14000 (log 1)) + (Money.scale 2000 (log
     (Nat.cast t ^ 8)) + Money.scale 16000 (log (Nat.cast t)) + (Money.scale 0 (log (Nat.cast t ^ 8 * Nat.cast (pop fun p => q4 p ≠ q5 p.2))) + Money.scale 4000 (log (Nat.cast (pop fun p => q4 p ≠ q5 p.2)))))) _ q130 :);
     have q135 := (Money.payLeft _ _ _ (Money.scale 2000 (log (Nat.cast t ^ 8)) + Money.scale 16000 (log (Nat.cast t)) + (Money.scale 0 (log (Nat.cast t ^ 8 * Nat.cast (pop fun p => q4 p ≠ q5 p.2))) + Money.scale 4000 (log (Nat.cast (pop
     fun p => q4 p ≠ q5 p.2))))) _ q134 :); have q136 := (Money.payLeft _ _ _ (Money.scale 2000 (log (Nat.cast t ^ 16)) + (Money.scale 0 (log (Nat.cast t ^ 16)⁻¹) + Money.scale 2000 (log (Nat.cast (Nat.card
     (I × Fin b)) * Nat.cast t))) + (Money.scale 2000 (log (Nat.cast (Nat.card (I × Fin b)))) + Money.scale 2000 (log ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t))) + (Money.scale 0 (log
     (Money.NormLemma.qp 1 0 * ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t)))) + Money.scale 28000 (log (Money.NormLemma.qp 255 0))))) _ q135 :); have q141 := (Money.payRight _ _ _
     (Money.scale 528502612 1 + (Money.scale 762412000 (log (Money.NormLemma.qp 1 0)) + Money.scale 14000 (log 1)) + (Money.scale 2000 (log (Nat.cast t ^ 8)) + Money.scale 16000 (log (Nat.cast t)) + (Money.scale 0 (log
     (Nat.cast t ^ 8 * Nat.cast (pop fun p => q4 p ≠ q5 p.2))) + Money.scale 4000 (log (Nat.cast (pop fun p => q4 p ≠ q5 p.2)))))) _ q140 :); have q147 := (fun (q142 : OfNat.ofNat (nat_lit 0) < HPow.hPow (α := ℝ) (Nat.cast t)
     (nat_lit 8) * Nat.cast (pop fun (p : I × Fin b) => q4 p ≠ q5 p.2)) (q143 : OfNat.ofNat (nat_lit 0) ≤ HPow.hPow (α := ℝ) (Nat.cast t) (nat_lit 8)) => have q146 := (fun (q144 : @LE.le ℝ _ (Nat.cast (pop fun p => q4 p ≠ q5 p.2)) 0) =>
     Money.absurdLe _ _ (Money.DB.mulNB _ _ q143 q144) q142 :); (Money.refuteLe _ _ q146 :) :); have q157 := (fun (q153 : Fin t) => have q156 := (fun (q154 : I × Fin b) => have q155 := (propext (@eq_iff_iff (q4 q154 ≤ q153)
     (q5 q154.2 ≤ q153)) :); (@congrArg _ Prop _ _ Not q155 :) :); (funext q156 :) :); have q176 := (fun (q150 : I × Fin b) (q151 : q4 q150 ≠ q5 q150.2) => have q158 := (congrFun' (congrFun' (funext q157) (q4 q150)) q150 :);
     have q160 := (@congrArg _ (Prop → Prop) _ _ Iff (eq_true (@Std.le_refl _ _ q159 (q4 q150))) :); have q161 := (Eq.trans (congrFun' q160 (q5 q150.2 ≤ q4 q150)) (true_iff (q5 q150.2 ≤ q4 q150)) :); have q162 := (@not_le
     (Fin t) Fin.instLinearOrder (q5 q150.2) (q4 q150) :); have q163 := (Eq.trans (@congrArg _ Prop _ _ Not q161) (propext q162) :); have q166 := (fun (q152 : q4 q150 < q5 q150.2) => have q164 := (of_eq_true (Eq.trans q158 (Eq.trans q163
     (eq_true q152))) :); (@Exists.intro (Fin t) (fun i => (fun v ij => (q4 ij ≤ v) ≠ (q5 ij.2 ≤ v)) i q150) (q4 q150) q164 :) :); have q168 := (@congrArg _ Prop _ _ (Iff (q4 q150 ≤ q5 q150.2)) (eq_true (@Std.le_refl _ _ q159
     (q5 q150.2))) :); have q169 := (@congrArg _ Prop _ _ Not (Eq.trans q168 (iff_true (q4 q150 ≤ q5 q150.2))) :); have q170 := (@not_le (Fin t) Fin.instLinearOrder (q4 q150) (q5 q150.2) :); have q174 := (fun (q167 : q5 q150.2 < q4 q150) =>
     have q171 := (Eq.trans (Eq.trans q169 (propext q170)) (eq_true q167) :); have q172 := (Eq.trans (@congrFun' _ Prop _ _ (@congrFun' _ _ _ _ (funext q157) _) q150) q171 :); (@Exists.intro (Fin t) (fun i => (fun v ij =>
     (q4 ij ≤ v) ≠ (q5 ij.2 ≤ v)) i q150) (q5 q150.2) (of_eq_true q172) :) :); (@Or.casesOn _ _ (fun x => ∃ i, (fun v ij => (q4 ij ≤ v) ≠ (q5 ij.2 ≤ v)) i q150) (lt_or_gt_of_ne q151) q166 q174 :) :); have q177 := (le_trans
     (@pop_mono _ q149 _ _ q176) (@pop_ex _ _ q149 _ _) :); have q178 := (Money.Translate.yes _ _ (@Money.Translate.n_le _ _ _ _ q116 (@Money.NormLemma.rr _)) q177 :); have q193 := (Money.NormLemma.rr (Nat.cast (∑ v, pop fun ij =>
     (q4 ij ≤ v) ≠ (q5 ij.2 ≤ v))) :); have q194 := (Money.Translate.r_le _ _ _ _ q193 (Money.NormLemma.tr _ _ _ q187 q192) :); have q196 := (@Nat.cast_sum ℝ (Fin t) semiring.toNonAssocSemiring.toAddCommMonoidWithOne Finset.univ (fun v =>
     pop ((fun v ij => (q4 ij ≤ v) ≠ (q5 ij.2 ≤ v)) v)) :); have q197 := (@congrArg _ Prop _ _ (fun (_a : ℝ) => _a ≤ ∑ _v : Fin t, OfNat.ofNat (nat_lit 2) * (Nat.cast (Nat.card (I × Fin b)) / Nat.cast t ^ OfNat.ofNat (nat_lit 16))) q196 :);
     have q254 := (fun (q199 : Fin t) (q200 : q199 ∈ Finset.univ) => have q240 := (fun (q236 : I) (q237 : Fin b) (q238 : Fin b) (q239 : q237 ≤ q238) => @le_trans _ _ _ _ q199 (@q6 q236 _ _ q239) :); have q245 := (fun (q241 : I)
     (q242 : Fin b) (q243 : Fin b) (q244 : q242 ≤ q243) => @le_trans _ _ _ _ q199 (@q7 q241 _ _ q244) :); have q249 := (fun (q246 : Fin b) (q247 : Fin b) (q248 : q246 ≤ q247) => @le_trans _ _ _ _ q199 (@q8 _ _ q248) :); have q252 := (fun
     (q250 : I) => @Same.map _ _ _ Prop _ _ (q9 q250) (fun x => x ≤ q199) :); (@binary I b t qi1 qi2 (Nat.lt_of_not_ge q235) q1 q2 (fun ij => q3 ij ≤ q199) (fun ij => q4 ij ≤ q199) (fun j => q5 j ≤ q199) q240 q245 q249 q252 (Same.pop q10
     (fun x => x ≤ q199)) :) :); have q255 := (Eq.mpr (id q197) (@Finset.sum_le_sum _ _ _ _ _ _ _ q198 q254) :); have q256 := (Eq.mp (@congrArg ℝ Prop _ _ _ (@Finset.sum_const _ ℝ _ _ _)) q255 :); have q257 := (@congrArg _ Prop _ _ (fun
     (_a : ℕ) => Nat.cast (∑ v : Fin t, pop (I := I × Fin b) ((fun (v : Fin t) (ij : I × Fin b) => (q4 ij ≤ v) ≠ (q5 ij.2 ≤ v)) v)) ≤ _a • (OfNat.ofNat (nat_lit 2) * (Nat.cast (Nat.card (I × Fin b)) / HPow.hPow (α := ℝ) (Nat.cast t)
     (OfNat.ofNat (nat_lit 16))))) (@Finset.card_univ (Fin t) (Fin.fintype t)) :); have q258 := (@congrArg _ Prop _ _ (fun (_a : ℕ) => Nat.cast (∑ v : Fin t, pop (I := I × Fin b) ((fun (v : Fin t) (ij : I × Fin b) =>
     (q4 ij ≤ v) ≠ (q5 ij.2 ≤ v)) v)) ≤ _a • (OfNat.ofNat (nat_lit 2) * (Nat.cast (Nat.card (I × Fin b)) / HPow.hPow (α := ℝ) (Nat.cast t) (OfNat.ofNat (nat_lit 16))))) (Fintype.card_fin t) :); have q259 := (Eq.mp (@congrArg ℝ Prop _ _ _
     (@nsmul_eq_mul ℝ _ t _)) (Eq.mp q258 (Eq.mp q257 q256)) :); have q267 := (Money.payRight _ _ _ (Money.scale 528502612 1 + (Money.scale 762412000 (log (Money.NormLemma.qp 1 0)) + Money.scale 14000 (log 1)) + (Money.scale 2000 (log
     (Nat.cast t ^ 8)) + Money.scale 16000 (log (Nat.cast t)) + (Money.scale 0 (log (Nat.cast t ^ 8 * Nat.cast (pop fun p => q4 p ≠ q5 p.2))) + Money.scale 4000 (log (Nat.cast (pop fun p => q4 p ≠ q5 p.2)))))) _ q266 :);
     have q268 := (Money.payPlus _ _ _ _ _ _ (@Money.payRight 2000 _ _ _ _ (@Money.payLeft 2000 _ _ _ _ (@Money.payRight 2000 _ _ _ _ q73))) q267 :); have q280 := (Money.payRight _ _ _ (Money.scale 528502612 1 + (Money.scale 762412000 (log
     (Money.NormLemma.qp 1 0)) + Money.scale 14000 (log 1)) + (Money.scale 2000 (log (Nat.cast t ^ 8)) + Money.scale 16000 (log (Nat.cast t)) + (Money.scale 0 (log (Nat.cast t ^ 8 * Nat.cast (pop fun p => q4 p ≠ q5 p.2))) + Money.scale 4000
     (log (Nat.cast (pop fun p => q4 p ≠ q5 p.2)))))) _ q279 :); have q282 := (Money.payLeft _ _ _ (Money.scale 0 (log (Nat.cast t ^ 8 * Nat.cast (pop fun p => q4 p ≠ q5 p.2))) + Money.scale 4000 (log (Nat.cast (pop fun p =>
     q4 p ≠ q5 p.2)))) _ q281 :); have q283 := (Money.payRight _ _ _ (Money.scale 528502612 1 + (Money.scale 762412000 (log (Money.NormLemma.qp 1 0)) + Money.scale 14000 (log 1))) _ q282 :); have q284 := (Money.payLeft _ _ _
     (Money.scale 2000 (log (Nat.cast t ^ 16)) + (Money.scale 2000 (log (Nat.cast t ^ 16)⁻¹) + Money.scale 2000 (log (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t))) + (Money.scale 4000 (log (Nat.cast (Nat.card
     (I × Fin b)))) + Money.scale 2000 (log ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t))) + (Money.scale 0 (log (Money.NormLemma.qp 1 0 * ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card
     (I × Fin b)) * Nat.cast t)))) + Money.scale 28000 (log (Money.NormLemma.qp 255 0))))) _ q283 :); have q295 := (Money.payLeft _ _ _ (Money.scale 2000 (log (Nat.cast t ^ 8)) + Money.scale 18000 (log (Nat.cast t)) + (Money.scale 0 (log
     (Nat.cast t ^ 8 * Nat.cast (pop fun p => q4 p ≠ q5 p.2))) + Money.scale 4000 (log (Nat.cast (pop fun p => q4 p ≠ q5 p.2))))) _ q294 :); have q296 := (Money.payLeft _ _ _ (Money.scale 2000 (log (Nat.cast t ^ 16)) + (Money.scale 2000
     (log (Nat.cast t ^ 16)⁻¹) + Money.scale 2000 (log (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t))) + (Money.scale 4000 (log (Nat.cast (Nat.card (I × Fin b)))) + Money.scale 2000 (log ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card
     (I × Fin b)) * Nat.cast t))) + (Money.scale 0 (log (Money.NormLemma.qp 1 0 * ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t)))) + Money.scale 28000 (log (Money.NormLemma.qp 255 0))))) _ q295 :);
     have q297 := (Money.payScale 76252 6931 (Money.scale 0 1 + (Money.scale 762412000 (log (Money.NormLemma.qp 1 0)) + Money.scale 14000 (log 1)) + (Money.scale 2000 (log (Nat.cast t ^ 8)) + Money.scale 18000 (log
     (Nat.cast t)) + (Money.scale 0 (log (Nat.cast t ^ 8 * Nat.cast (pop fun p => q4 p ≠ q5 p.2))) + Money.scale 4000 (log (Nat.cast (pop fun p => q4 p ≠ q5 p.2))))) + (Money.scale 2000 (log (Nat.cast t ^ 16)) + (Money.scale 2000 (log
     (Nat.cast t ^ 16)⁻¹) + Money.scale 2000 (log (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t))) + (Money.scale 4000 (log (Nat.cast (Nat.card (I × Fin b)))) + Money.scale 2000 (log ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card
     (I × Fin b)) * Nat.cast t))) + (Money.scale 0 (log (Money.NormLemma.qp 1 0 * ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t)))) + Money.scale 28000 (log (Money.NormLemma.qp 255 0))))))
     (Money.scale 528502612 1 + (Money.scale 762412000 (log (Money.NormLemma.qp 1 0)) + Money.scale 14000 (log 1)) + (Money.scale 2000 (log (Nat.cast t ^ 8)) + Money.scale 18000 (log (Nat.cast t)) + (Money.scale 0 (log
     (Nat.cast t ^ 8 * Nat.cast (pop fun p => q4 p ≠ q5 p.2))) + Money.scale 4000 (log (Nat.cast (pop fun p => q4 p ≠ q5 p.2))))) + (Money.scale 2000 (log (Nat.cast t ^ 16)) + (Money.scale 2000 (log (Nat.cast t ^ 16)⁻¹) + Money.scale 2000
     (log (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t))) + (Money.scale 4000 (log (Nat.cast (Nat.card (I × Fin b)))) + Money.scale 2000 (log ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t))) + (Money.scale 0 (log
     (Money.NormLemma.qp 1 0 * ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t)))) + Money.scale 28000 (log (Money.NormLemma.qp 255 0)))))) 1 q296 :); have q300 := (Money.payLeft _ _ _ (Money.scale 2000 (log
     (Nat.cast t ^ 8)) + Money.scale 18000 (log (Nat.cast t)) + (Money.scale 0 (log (Nat.cast t ^ 8 * Nat.cast (pop fun p => q4 p ≠ q5 p.2))) + Money.scale 4000 (log (Nat.cast (pop fun p => q4 p ≠ q5 p.2))))) _ (Money.payRight _ _ _
     (Money.scale 0 1) _ q299) :); have q301 := (Money.payLeft _ _ _ (Money.scale 2000 (log (Nat.cast t ^ 16)) + (Money.scale 2000 (log (Nat.cast t ^ 16)⁻¹) + Money.scale 2000 (log (Nat.cast (Nat.card
     (I × Fin b)) * Nat.cast t))) + (Money.scale 4000 (log (Nat.cast (Nat.card (I × Fin b)))) + Money.scale 2000 (log ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t))) + (Money.scale 0 (log
     (Money.NormLemma.qp 1 0 * ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t)))) + Money.scale 28000 (log (Money.NormLemma.qp 255 0))))) _ q300 :); have q302 := (Money.payScale 76252 10000
     (Money.scale 0 1 + (Money.scale 762412000 (log (Money.NormLemma.qp 1 0)) + Money.scale 14000 (log 1)) + (Money.scale 2000 (log (Nat.cast t ^ 8)) + Money.scale 18000 (log (Nat.cast t)) + (Money.scale 0 (log (Nat.cast t ^ 8 * Nat.cast
     (pop fun p => q4 p ≠ q5 p.2))) + Money.scale 4000 (log (Nat.cast (pop fun p => q4 p ≠ q5 p.2))))) + (Money.scale 2000 (log (Nat.cast t ^ 16)) + (Money.scale 2000 (log (Nat.cast t ^ 16)⁻¹) + Money.scale 2000 (log (Nat.cast (Nat.card
     (I × Fin b)) * Nat.cast t))) + (Money.scale 4000 (log (Nat.cast (Nat.card (I × Fin b)))) + Money.scale 2000 (log ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t))) + (Money.scale 0 (log
     (Money.NormLemma.qp 1 0 * ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t)))) + Money.scale 28000 (log (Money.NormLemma.qp 255 0)))))) (Money.scale 0 1 + (Money.scale 1524932000 (log
     (Money.NormLemma.qp 1 0)) + Money.scale 14000 (log 1)) + (Money.scale 2000 (log (Nat.cast t ^ 8)) + Money.scale 18000 (log (Nat.cast t)) + (Money.scale 0 (log (Nat.cast t ^ 8 * Nat.cast (pop fun p => q4 p ≠ q5 p.2))) + Money.scale 4000
     (log (Nat.cast (pop fun p => q4 p ≠ q5 p.2))))) + (Money.scale 2000 (log (Nat.cast t ^ 16)) + (Money.scale 2000 (log (Nat.cast t ^ 16)⁻¹) + Money.scale 2000 (log (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t))) + (Money.scale 4000 (log
     (Nat.cast (Nat.card (I × Fin b)))) + Money.scale 2000 (log ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t))) + (Money.scale 0 (log (Money.NormLemma.qp 1 0 * ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card
     (I × Fin b)) * Nat.cast t)))) + Money.scale 28000 (log (Money.NormLemma.qp 255 0)))))) (log (Money.NormLemma.qp 1 0)) q301 :); have q303 := (Money.payLt _ _ _ _ _ _ q297 q302 Money.LogConst.lower :); have q307 := (Money.payLeft _ _ _
     (Money.scale 2000 (log (Nat.cast t ^ 8)) + Money.scale 18000 (log (Nat.cast t)) + (Money.scale 0 (log (Nat.cast t ^ 8 * Nat.cast (pop fun p => q4 p ≠ q5 p.2))) + Money.scale 4000 (log (Nat.cast (pop fun p => q4 p ≠ q5 p.2))))) _
     (Money.payRight _ _ _ (Money.scale 0 1) _ q306) :); have q308 := (Money.payLeft _ _ _ (Money.scale 2000 (log (Nat.cast t ^ 16)) + (Money.scale 2000 (log (Nat.cast t ^ 16)⁻¹) + Money.scale 2000 (log (Nat.cast (Nat.card
     (I × Fin b)) * Nat.cast t))) + (Money.scale 4000 (log (Nat.cast (Nat.card (I × Fin b)))) + Money.scale 2000 (log ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t))) + (Money.scale 0 (log
     (Money.NormLemma.qp 1 0 * ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t)))) + Money.scale 28000 (log (Money.NormLemma.qp 255 0))))) _ q307 :); have q309 := (Money.payScale 76241 10000
     (Money.scale 0 1 + (Money.scale 762522000 (log (Money.NormLemma.qp 1 0)) + Money.scale 14000 (log 1)) + (Money.scale 2000 (log (Nat.cast t ^ 8)) + Money.scale 18000 (log (Nat.cast t)) + (Money.scale 0 (log (Nat.cast t ^ 8 * Nat.cast
     (pop fun p => q4 p ≠ q5 p.2))) + Money.scale 4000 (log (Nat.cast (pop fun p => q4 p ≠ q5 p.2))))) + (Money.scale 2000 (log (Nat.cast t ^ 16)) + (Money.scale 2000 (log (Nat.cast t ^ 16)⁻¹) + Money.scale 2000 (log (Nat.cast (Nat.card
     (I × Fin b)) * Nat.cast t))) + (Money.scale 4000 (log (Nat.cast (Nat.card (I × Fin b)))) + Money.scale 2000 (log ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t))) + (Money.scale 0 (log
     (Money.NormLemma.qp 1 0 * ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t)))) + Money.scale 28000 (log (Money.NormLemma.qp 255 0)))))) (Money.scale 0 1 + (Money.scale 1524932000 (log
     (Money.NormLemma.qp 1 0)) + Money.scale 14000 (log 1)) + (Money.scale 2000 (log (Nat.cast t ^ 8)) + Money.scale 18000 (log (Nat.cast t)) + (Money.scale 0 (log (Nat.cast t ^ 8 * Nat.cast (pop fun p => q4 p ≠ q5 p.2))) + Money.scale 4000
     (log (Nat.cast (pop fun p => q4 p ≠ q5 p.2))))) + (Money.scale 2000 (log (Nat.cast t ^ 16)) + (Money.scale 2000 (log (Nat.cast t ^ 16)⁻¹) + Money.scale 2000 (log (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t))) + (Money.scale 4000 (log
     (Nat.cast (Nat.card (I × Fin b)))) + Money.scale 2000 (log ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t))) + (Money.scale 0 (log (Money.NormLemma.qp 1 0 * ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card
     (I × Fin b)) * Nat.cast t)))) + Money.scale 28000 (log (Money.NormLemma.qp 255 0)))))) (log (Money.NormLemma.qp 1 0)) q308 :); have q310 := (Money.payScale 76241 6932 (Money.scale 0 1 + (Money.scale 762522000 (log
     (Money.NormLemma.qp 1 0)) + Money.scale 14000 (log 1)) + (Money.scale 2000 (log (Nat.cast t ^ 8)) + Money.scale 18000 (log (Nat.cast t)) + (Money.scale 0 (log (Nat.cast t ^ 8 * Nat.cast (pop fun p => q4 p ≠ q5 p.2))) + Money.scale 4000
     (log (Nat.cast (pop fun p => q4 p ≠ q5 p.2))))) + (Money.scale 2000 (log (Nat.cast t ^ 16)) + (Money.scale 2000 (log (Nat.cast t ^ 16)⁻¹) + Money.scale 2000 (log (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t))) + (Money.scale 4000 (log
     (Nat.cast (Nat.card (I × Fin b)))) + Money.scale 2000 (log ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t))) + (Money.scale 0 (log (Money.NormLemma.qp 1 0 * ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card
     (I × Fin b)) * Nat.cast t)))) + Money.scale 28000 (log (Money.NormLemma.qp 255 0)))))) (Money.scale 528502612 1 + (Money.scale 762522000 (log (Money.NormLemma.qp 1 0)) + Money.scale 14000 (log 1)) + (Money.scale 2000 (log
     (Nat.cast t ^ 8)) + Money.scale 18000 (log (Nat.cast t)) + (Money.scale 0 (log (Nat.cast t ^ 8 * Nat.cast (pop fun p => q4 p ≠ q5 p.2))) + Money.scale 4000 (log (Nat.cast (pop fun p => q4 p ≠ q5 p.2))))) + (Money.scale 2000 (log
     (Nat.cast t ^ 16)) + (Money.scale 2000 (log (Nat.cast t ^ 16)⁻¹) + Money.scale 2000 (log (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t))) + (Money.scale 4000 (log (Nat.cast (Nat.card (I × Fin b)))) + Money.scale 2000 (log
     ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t))) + (Money.scale 0 (log (Money.NormLemma.qp 1 0 * ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t)))) + Money.scale 28000 (log
     (Money.NormLemma.qp 255 0)))))) 1 (@Money.payLeft 528502612 _ _ _ _ (@Money.payLeft 528502612 _ _ _ _ (@Money.payLeft 528502612 _ _ _ _ (Money.payLeaf 0 528502612 1)))) :);
     have q311 := (Money.payLt _ _ _ _ _ _ q309 q310 Money.LogConst.upper :); have q315 := (Money.payRight _ _ _ (Money.scale 528502612 1 + (Money.scale 762522000 (log (Money.NormLemma.qp 1 0)) + Money.scale 14000
     (log 1)) + (Money.scale 2000 (log (Nat.cast t ^ 8)) + Money.scale 18000 (log (Nat.cast t)) + (Money.scale 0 (log (Nat.cast t ^ 8 * Nat.cast (pop fun p => q4 p ≠ q5 p.2))) + Money.scale 4000 (log (Nat.cast (pop fun p =>
     q4 p ≠ q5 p.2)))))) _ q314 :); have q317 := (Money.payLeft _ _ _ (Money.scale 0 (log (Nat.cast t ^ 8 * Nat.cast (pop fun p => q4 p ≠ q5 p.2))) + Money.scale 4000 (log (Nat.cast (pop fun p => q4 p ≠ q5 p.2)))) _ q316 :);
     have q318 := (Money.payRight _ _ _ (Money.scale 528502612 1 + (Money.scale 762522000 (log (Money.NormLemma.qp 1 0)) + Money.scale 14000 (log 1))) _ q317 :); have q319 := (Money.payLeft _ _ _ (Money.scale 2000 (log
     (Nat.cast t ^ 16)) + (Money.scale 2000 (log (Nat.cast t ^ 16)⁻¹) + Money.scale 2000 (log (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t))) + (Money.scale 4000 (log (Nat.cast (Nat.card (I × Fin b)))) + Money.scale 2000 (log
     ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t))) + (Money.scale 0 (log (Money.NormLemma.qp 1 0 * ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t)))) + Money.scale 14000 (log
     (Money.NormLemma.qp 255 0))))) _ q318 :); have q322 := (Money.stepTL _ _ _ q311 (Money.payLe _ _ _ _ _ _ q315 q319 q321) :); have q323 := (Money.payLeft _ _ _ (Money.scale 4000 (log (Nat.cast (pop fun p => q4 p ≠ q5 p.2)))) _ q100 :);
     have q324 := (Money.payRight _ _ _ (Money.scale 2000 (log (Nat.cast t ^ 8)) + Money.scale 32000 (log (Nat.cast t))) _ q323 :); have q325 := (Money.payRight _ _ _ (Money.scale 528502612 1 + (Money.scale 762522000 (log
     (Money.NormLemma.qp 1 0)) + Money.scale 14000 (log 1))) _ q324 :); have q326 := (Money.payLeft _ _ _ (Money.scale 2000 (log (Nat.cast t ^ 16)) + (Money.scale 2000 (log (Nat.cast t ^ 16)⁻¹) + Money.scale 2000 (log (Nat.cast (Nat.card
     (I × Fin b)) * Nat.cast t))) + (Money.scale 2000 (log (Nat.cast (Nat.card (I × Fin b)))) + Money.scale 2000 (log ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t))) + (Money.scale 0 (log
     (Money.NormLemma.qp 1 0 * ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t)))) + Money.scale 14000 (log (Money.NormLemma.qp 255 0))))) _ q325 :); have q336 := (Money.payRight _ _ _ (Money.scale 2000 (log
     (Nat.cast t ^ 8 * Nat.cast (pop fun p => q4 p ≠ q5 p.2)))) _ q109 :); have q337 := (Money.payRight _ _ _ (Money.scale 2000 (log (Nat.cast t ^ 8)) + Money.scale 32000 (log (Nat.cast t))) _ q336 :); have q338 := (Money.payRight _ _ _
     (Money.scale 528502612 1 + (Money.scale 762522000 (log (Money.NormLemma.qp 1 0)) + Money.scale 14000 (log 1))) _ q337 :); have q339 := (Money.payLeft _ _ _ (Money.scale 2000 (log (Nat.cast t ^ 16)) + (Money.scale 2000 (log
     (Nat.cast t ^ 16)⁻¹) + Money.scale 2000 (log (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t))) + (Money.scale 2000 (log (Nat.cast (Nat.card (I × Fin b)))) + Money.scale 2000 (log ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card
     (I × Fin b)) * Nat.cast t))) + (Money.scale 0 (log (Money.NormLemma.qp 1 0 * ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t)))) + Money.scale 14000 (log (Money.NormLemma.qp 255 0))))) _ q338 :);
     have q343 := (Money.payRight _ _ _ (Money.scale 528502612 1 + (Money.scale 762522000 (log (Money.NormLemma.qp 1 0)) + Money.scale 14000 (log 1)) + (Money.scale 2000 (log (Nat.cast t ^ 8)) + Money.scale 32000 (log
     (Nat.cast t)) + (Money.scale 2000 (log (Nat.cast t ^ 8 * Nat.cast (pop fun p => q4 p ≠ q5 p.2))) + Money.scale 2000 (log (Nat.cast (pop fun p => q4 p ≠ q5 p.2)))))) _ q342 :); have q344 := (Money.Bridge.right (Nat.cast (pop fun p =>
     q4 p ≠ q5 p.2)) :); have q348 := (Money.payLeaf 0 1 (Nat.cast (∑ v, pop fun ij => (q4 ij ≤ v) ≠ (q5 ij.2 ≤ v))) :); have q349 := (Money.payLeft _ _ _ (Money.scale 1 (Money.NormLemma.qp 1 0 * ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card
     (I × Fin b)) * Nat.cast t)))) _ q348 :); have q350 := (Money.payRight _ _ _ (Money.scale 1 (Nat.cast (pop fun p => q4 p ≠ q5 p.2))) _ q349 :); have q352 := (Money.payRight _ _ _ (Money.scale 0 (Nat.cast (∑ v, pop fun ij =>
     (q4 ij ≤ v) ≠ (q5 ij.2 ≤ v)))) _ q351 :); have q353 := (Money.payRight _ _ _ (Money.scale 1 (Nat.cast (pop fun p => q4 p ≠ q5 p.2))) _ q352 :); have q357 := (fun (q345 : Nat.cast (∑ v, pop fun ij =>
     (q4 ij ≤ v) ≠ (q5 ij.2 ≤ v)) ≤ Money.NormLemma.qp 1 0 * ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t))) (q346 : LE.le (α := ℝ) (Nat.cast (pop fun (p : I × Fin b) => q4 p ≠ q5 p.2)) (Nat.cast (∑ v : Fin t, pop
     fun (ij : I × Fin b) => (q4 ij ≤ v) ≠ (q5 ij.2 ≤ v)))) => have q356 := (fun (q347 : Money.NormLemma.qp 1 0 * ((Nat.cast t ^ 16)⁻¹ * (Nat.cast (Nat.card (I × Fin b)) * Nat.cast t)) < Nat.cast (pop fun p => q4 p ≠ q5 p.2)) =>
     have q354 := (Money.stepTL _ _ _ (@Money.payLt 0 _ _ _ _ _ q353 (@Money.payLeft 1 _ _ _ _ (@Money.payLeaf 1 1 _)) q347) (@Money.payLe 1 _ _ _ _ _ (@Money.payLeft 1 _ _ _ _ (@Money.payLeaf 1 1 _)) q350 q346) :);
     have q355 := (Money.stepLT _ _ _ (Money.payLe _ _ _ _ _ _ q350 q353 q345) q354 :); (Money.crash _ q355 :) :); (Money.refuteLt _ _ q356 :) :); have q358 := (Money.protectCut _ q357 (Money.Translate.yes _ _ q194 q259) q178 :);
     have q363 := (fun (q53 : ¬(pop fun p => q4 p ≠ q5 p.2) * t ^ 8 ≤ Nat.card (I × Fin b)) => have q124 := (Money.refuteLe _ _ (Money.Translate.no _ _ q123 q53) :); have q125 := (Money.stepLT _ _ _ (Money.Translate.nn _ _ q114) q124 :);
     have q126 := (Money.payLe _ _ _ _ _ _ q104 (Money.payPlus _ _ _ _ _ _ q108 q113) (Money.weakenEq _ _ (Money.DB.mulLogP _ _ q125)) :); have q148 := (Money.protectCut _ q147 q125 (Money.DB.evenNN (Nat.cast t) 4) :);
     have q260 := (Money.stepTL _ _ _ (Money.stepTL _ _ _ q148 q178) (Money.Translate.yes _ _ q194 q259) :); have q261 := (Money.payLe _ _ _ _ _ _ q131 (Money.payPlus _ _ _ _ _ _ q136 q141) (Money.weakenEq _ _
     (Money.DB.mulLogP _ _ q260)) :); have q262 := (Money.stepLL _ _ _ (Money.stepLL _ _ _ q87 q99) (Money.stepLL _ _ _ q126 q261) :); have q274 := (Money.DB.mulLogP _ _ (Money.protectCut _ q273 q260) :);
     have q275 := (Money.payLe _ _ _ _ _ _ q141 q268 (Money.weakenEq _ _ q274) :); have q292 := (Money.protectCut _ q290 (Money.protectCut _ q273 q260) q291 :); have q293 := (Money.payLe _ _ _ _ _ _ q267
     (Money.payPlus _ _ _ _ _ _ q280 q284) (Money.weakenEq _ _ (Money.DB.mulLogP _ _ q292)) :); have q304 := (Money.stepLT _ _ _ q275 (Money.stepLT _ _ _ q293 q303) :); have q334 := (Money.DB.logPosLt _ _
     (Money.protectCut _ q332 q292 q333) q124 :); have q335 := (Money.payLt _ _ _ _ _ _ (@Money.payRight 2000 _ _ _ _ (@Money.payRight 2000 _ _ _ _ (@Money.payLeft 2000 _ _ _ _ q277))) q326 q334 :);
     have q359 := (Money.Bridge.cmpLe _ _ _ q344 _ _ _ (@Money.Bridge.right _) q148 q358 :); have q360 := (Money.stepTL _ _ _ q335 (Money.payLe _ _ _ _ _ _ q339 q343 q359) :); have q361 := (Money.stepTT _ _ _ q304
     (Money.stepTT _ _ _ q322 q360) :); have q362 := (Money.stepLT _ _ _ (Money.stepLL _ _ _ q82 q262) q361 :); (Money.crash _ q362 :) :); (Eq.mpr (id q52) (Classical.byContradiction q363) :) :);
     (@Exists.intro (Equiv.Perm (I × Fin b)) (fun σ => Mixer t σ) q1 @q364 :)
   exact @Exists.casesOn _ _ (fun (x : ∃ (σ : Equiv.Perm (I × Fin b)), Cuts t σ) => ∃ (σ : Equiv.Perm (I × Fin b)), Mixer t σ) (@cuts_exists _ _ _ qi1 qi2 ht hb) q366)

end OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix
