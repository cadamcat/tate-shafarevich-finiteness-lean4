-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Keys
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Check
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Ports

/-! Dictionary validator for metadata tests.

See `File` for issuing these jobs in bulk.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section

open Finset

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

variable {c : Scale} {A S I K : Type}
  [Fintype S] [Fintype I]

/-- Family of metadata verification jobs sharing a local test. -/
structure Validator (c : Scale) (A S K : Type) [Fintype S] where
  ports : Ports c S
  full : ports.live = univ
  key : A × Report c K → c.TaskKey

namespace Validator

variable (v : Validator c A S K)

/-- Job determined by local parameters (`a`), report and scratch addresses (`src`); key does
not need to encode addresses. -/
def job (a : A) (r : Report c K) (src : S → c.Inner) :=
  v.ports.job (v.key (a, r)) (inner ∘ src)

lemma uses (a r src p) :
    (v.job a r src).uses p = ∑ s, if (src s).1 = p then 1 else 0 := by
  rw [job, Ports.uses, v.full]; rfl

variable (test : A → I → (S → Bits c.q) → Mark K)

/-- Dictionary requirement: job verifies exactly the local tests and report. -/
def Need (d : c.Dictionary) : Prop :=
  ∀ a r src x u, (v.job a r src).eval d x u =
    bitSign (Claims (fun i => test a i (u ∘ src)) r)

/-- When each test lap fits a small query budget we can build a validator using one
dictionary slot (under size bounds). -/
lemma build [Finite A] [Nonempty S] [Finite K]
    (hf : ∀ a i (label : S → c.Size),
      Read (fun z => test a i (z ∘ label)) (fun _ => probe c))
    (hi : Nat.card I ≤ c.q / c.p ^ ⌜300⌝)
    (hk : Nat.card K ≤ c.p ^ ⌜32⌝)
    (ha : Nat.clog 2 (Nat.card A) ≤ c.p ^ ⌜400⌝)
    (hs : Nat.card S ≤ c.maxInputs)
    {n} (hn : n < c.p) :
    ∃ v : Validator c A S K, Reserved n (n + 1) (v.Need test) := by
  obtain ⟨p, full⟩ := Ports.full hs
  let P (t : A × Report c K) (r : c.Processor) := ∀ ar z, 1 ≤ ar →
    r.eval ar z = bitSign (Claims (fun i => test t.1 i (z ∘ p.number)) t.2)
  obtain ⟨key, le, d, hd⟩ := dedicate P (fun t =>
    scan_check t.2 _ (fun i => hf t.1 i p.number) hi hk) (by (set_option backward.isDefEq.respectTransparency false in
                                                              rename_i qi1
                                                              let q2 := Nat.clog 2 (Nat.card (A × (K → Fin (rad c))))
                                                              let q4 := Oom.V c.dS
                                                              let q5 := Oom.dot (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) q4 Oom.dotZ)
                                                              have q9 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 100000000000000000000000000000000000000)
                                                                (Int.ofNat 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                              have q10 := Oom.fuse_cancel _ _ _ _ _ _ q9 q4 (Int.negSucc 99999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q11 := @Eq.refl ℤ (Int.negSucc 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998)
                                                              have q12 := Oom.fuse_both _ _ _ _ _ _ q10 Oom.dotU (Int.ofNat 1) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q11
                                                              have q14 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 233999999999999999999999999999999999999)
                                                                (Int.ofNat 233999999999999999999999999999999999998999999999999999999999999999999999999999999999999999999999999999999999996)
                                                              have q15 := Oom.fuse_cancel _ _ _ _ _ _ q14 q4 (Int.negSucc 233999999999999999999999999999999999998) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q16 := @Eq.refl ℤ (Int.negSucc 233999999999999999999999999999999999998999999999999999999999999999999999999999999999999999999999999999999999995)
                                                              have q17 := Oom.fuse_both _ _ _ _ _ _ q15 Oom.dotU (Int.ofNat 4) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q16
                                                              have q19 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                                              have q20 := Oom.fuse_cancel _ _ _ _ _ _ q19 q4 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q21 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                              have q22 := Oom.fuse_both _ _ _ _ _ _ q20 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q21
                                                              have q26 := fun (q3 : Oom.Miss false q5 → False) (q6 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                                                (Int.negSucc 99999999999999999999999999999999999999) q4 Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot
                                                                (Int.negSucc 233999999999999999999999999999999999998) q4 Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q4 Oom.dotZ)) → False) =>
                                                                have q24 := (fun (q8 : Oom.Holds false q5) => have q13 := (Oom.fuse_pos _ _ _ _ _ _ q12 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true
                                                                (Int.negSucc 0) rfl) q8 :); have q18 := (Oom.fuse_pos _ _ _ _ _ _ q17 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true
                                                                (Int.negSucc 0) rfl) q8 :); have q23 := (Oom.fuse_pos _ _ _ _ _ _ q22 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true
                                                                (Int.negSucc 0) rfl) q8 :); (q6 q13 q18 q23 :) :); (Oom.pivot _ _ (fun (q7 : Oom.Miss false q5) => q3 q7) q24 :)
                                                              let q28 := Oom.V (shield 1000000000000000000 * c.R)
                                                              have q30 := fun (q27 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q4 (Oom.dot (Int.negSucc 0) q28 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dS_lower c)
                                                                (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q28 q4 _ _ rfl) q27)
                                                              have q31 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                              have q32 := Oom.fuse_left _ _ _ _ _ _ q31 q28 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q33 := Oom.fuse_cancel _ _ _ _ _ _ q32 q4 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q34 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                                              have q35 := Oom.fuse_both _ _ _ _ _ _ q33 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q34
                                                              have q36 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                                                              have q37 := Oom.fuse_left _ _ _ _ _ _ q36 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                              have q38 := Oom.fuse_cancel _ _ _ _ _ _ q37 q28 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q39 := Oom.fuse_both _ _ _ _ _ _ q38 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q34
                                                              let q41 := Oom.V (shield 1000000000000000000 * c.R0)
                                                              have q43 := fun (q40 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) q41 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                                (Scale.R_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q41 _ _ _ rfl) q40)
                                                              have q44 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                              have q45 := Oom.fuse_cancel _ _ _ _ _ _ q44 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                              have q46 := Oom.fuse_both _ _ _ _ _ _ q45 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                              let q48 := Oom.V (shield 1000000000000000000 * c.M)
                                                              have q50 := fun (q47 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) q48 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                                (Scale.R0_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q48 _ _ _ rfl) q47)
                                                              have q51 := Oom.fuse_cancel _ _ _ _ _ _ q44 (Oom.V c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                              have q52 := Oom.fuse_both _ _ _ _ _ _ q51 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                                              have q55 := fun (q53 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.M) (Oom.dot (Int.negSucc 0) (Oom.V
                                                                (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.M_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q53)
                                                              have q56 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                                                              have q57 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q56)
                                                              have q58 := Oom.fuse_cancel _ _ _ _ _ _ q44 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                              have q59 := Oom.fuse_both _ _ _ _ _ _ q58 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                                              have q60 := Oom.fuse_pos _ _ _ _ _ _ q59 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q57
                                                              have q61 := Oom.fuse_left _ _ _ _ _ _ q31 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q62 := Oom.fuse_cancel _ _ _ _ _ _ q61 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q63 := Oom.fuse_both _ _ _ _ _ _ q62 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
                                                              have q64 := Oom.fuse_neg _ _ _ _ _ _ q63 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q60
                                                              have q65 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q55 q64)
                                                              have q66 := Oom.fuse_pos _ _ _ _ _ _ q52 rfl rfl rfl true _ Oom.miss_zero q65
                                                              have q67 := Oom.fuse_left _ _ _ _ _ _ q36 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                              have q68 := Oom.fuse_cancel _ _ _ _ _ _ q67 q48 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q69 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000)
                                                              have q70 := Oom.fuse_both _ _ _ _ _ _ q68 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) q69
                                                              have q71 := Oom.fuse_neg _ _ _ _ _ _ q70 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q66
                                                              have q72 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q48 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.M) Oom.dotZ)))) _
                                                                (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q71
                                                              have q73 := Oom.fuse_cancel _ _ _ _ _ _ q44 q48 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                              have q74 := Oom.fuse_both _ _ _ _ _ _ q73 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                              have q75 := Oom.fuse_pos _ _ _ _ _ _ q74 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q72)
                                                              have q76 := Oom.fuse_left _ _ _ _ _ _ q31 q48 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q77 := Oom.fuse_cancel _ _ _ _ _ _ q76 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q78 := Oom.fuse_both _ _ _ _ _ _ q77 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q69
                                                              have q79 := Oom.fuse_neg _ _ _ _ _ _ q78 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q75
                                                              have q80 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q50 q79)
                                                              have q81 := Oom.fuse_pos _ _ _ _ _ _ q46 rfl rfl rfl true _ Oom.miss_zero q80
                                                              have q82 := Oom.fuse_left _ _ _ _ _ _ q36 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                              have q83 := Oom.fuse_cancel _ _ _ _ _ _ q82 q41 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q84 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                              have q85 := Oom.fuse_both _ _ _ _ _ _ q83 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                                (Int.ofNat 1000000000000000000000000000000000000) q84
                                                              have q86 := Oom.fuse_neg _ _ _ _ _ _ q85 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q81
                                                              have q87 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q41 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R0) Oom.dotZ)))) _
                                                                (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q86
                                                              have q88 := Oom.fuse_cancel _ _ _ _ _ _ q44 q41 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                              have q89 := Oom.fuse_both _ _ _ _ _ _ q88 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                                (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                              have q90 := Oom.fuse_pos _ _ _ _ _ _ q89 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q87)
                                                              have q91 := Oom.fuse_left _ _ _ _ _ _ q31 q41 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q92 := Oom.fuse_cancel _ _ _ _ _ _ q91 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q93 := Oom.fuse_both _ _ _ _ _ _ q92 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                                (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q84
                                                              have q94 := Oom.fuse_neg _ _ _ _ _ _ q93 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q90
                                                              have q95 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q43 q94)
                                                              have q96 := Oom.fuse_cancel _ _ _ _ _ _ q44 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                              have q97 := Oom.fuse_both _ _ _ _ _ _ q96 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                                (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                              have q98 := Oom.fuse_pos _ _ _ _ _ _ q97 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q95
                                                              have q99 := Oom.fuse_neg _ _ _ _ _ _ q39 rfl rfl rfl false false q98
                                                              have q100 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q28 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R) Oom.dotZ)))) _
                                                                (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q99
                                                              have q101 := Oom.fuse_cancel _ _ _ _ _ _ q44 q28 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                              have q102 := Oom.fuse_both _ _ _ _ _ _ q101 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                              have q103 := Oom.fuse_pos _ _ _ _ _ _ q102 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q100)
                                                              have q104 := Oom.fuse_neg _ _ _ _ _ _ q35 rfl rfl rfl false false q103
                                                              let q106 := Oom.V c.dp
                                                              let q107 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q106 (Oom.dot (Int.negSucc 999999999999999999999999999999999999) q4 Oom.dotZ))
                                                              let q109 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 233) q106 (Oom.dot (Int.ofNat 1) q4 Oom.dotZ))
                                                              let q110 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q106 Oom.dotZ)
                                                              have q116 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 100) (Int.ofNat 1)
                                                              have q117 := Oom.fuse_right _ _ _ _ _ _ q116 q4 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 99999999999999999999999999999999999999) rfl
                                                              have q118 := Oom.fuse_cancel _ _ _ _ _ _ q117 q106 (Int.negSucc 99) (Int.ofNat 1) rfl
                                                              have q119 := Oom.fuse_both _ _ _ _ _ _ q118 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                              have q121 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 234) (Int.ofNat 1)
                                                              have q122 := Oom.fuse_both _ _ _ _ _ _ q121 q4 (Int.ofNat 1) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 233999999999999999999999999999999999998) rfl
                                                              have q123 := Oom.fuse_cancel _ _ _ _ _ _ q122 q106 (Int.negSucc 233) (Int.ofNat 1) rfl
                                                              have q124 := Oom.fuse_both _ _ _ _ _ _ q123 Oom.dotU (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
                                                              have q126 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000)
                                                              have q127 := Oom.fuse_right _ _ _ _ _ _ q126 q4 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 0) rfl
                                                              have q128 := Oom.fuse_cancel _ _ _ _ _ _ q127 q106 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                              have q129 := Oom.fuse_both _ _ _ _ _ _ q128 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q133 := fun (q105 : Oom.Miss false q107 → False) (q108 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                                                (Int.negSucc 99) q106 Oom.dotZ)) → Oom.Miss true q109 → Oom.Miss true q110 → False) (q111 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                                                (Int.negSucc 99999999999999999999999999999999999999) q4 Oom.dotZ))) (q112 : Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot
                                                                (Int.negSucc 233999999999999999999999999999999999998) q4 Oom.dotZ))) (q113 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q4 Oom.dotZ))) =>
                                                                have q131 := (fun (q115 : Oom.Holds false q107) => have q120 := (Oom.fuse_pos _ _ _ _ _ _ q119 rfl rfl rfl true _ q111 q115 :);
                                                                have q125 := (Oom.fuse_pos _ _ _ _ _ _ q124 rfl rfl rfl true _ q112 q115 :); have q130 := (Oom.fuse_pos _ _ _ _ _ _ q129 rfl rfl rfl true _ q113 q115 :);
                                                                (q108 q120 q125 q130 :) :); (Oom.pivot _ _ (fun (q114 : Oom.Miss false q107) => q105 q114) q131 :)
                                                              let q135 := Oom.V (shield 1000000000000000000 * c.S)
                                                              have q137 := fun (q134 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q106 (Oom.dot (Int.negSucc 0) q135 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                                (Scale.dp_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q135 q106 _ _ rfl) q134)
                                                              have q138 := Oom.fuse_right _ _ _ _ _ _ q31 q4 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                                                              have q139 := Oom.fuse_left _ _ _ _ _ _ q138 q135 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q140 := Oom.fuse_cancel _ _ _ _ _ _ q139 q106 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q141 := Oom.fuse_both _ _ _ _ _ _ q140 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q142 := Oom.fuse_right _ _ _ _ _ _ q36 q4 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                              have q143 := Oom.fuse_left _ _ _ _ _ _ q142 (Oom.V c.S) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                              have q144 := Oom.fuse_cancel _ _ _ _ _ _ q143 q135 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q145 := Oom.fuse_both _ _ _ _ _ _ q144 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q148 := fun (q146 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.S) (Oom.dot (Int.negSucc 0) (Oom.V
                                                                (shield 1000000000000000000 * c.dS)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.S_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q146)
                                                              have q149 := Oom.fuse_right _ _ _ _ _ _ q31 q4 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                              have q150 := Oom.fuse_left _ _ _ _ _ _ q149 (Oom.V (shield 1000000000000000000 * c.dS)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q151 := Oom.fuse_cancel _ _ _ _ _ _ q150 (Oom.V c.S) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q152 := Oom.fuse_both _ _ _ _ _ _ q151 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q153 := Oom.fuse_cancel _ _ _ _ _ _ q44 q4 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                                              have q154 := Oom.fuse_cancel _ _ _ _ _ _ q153 (Oom.V (shield 1000000000000000000 * c.dS)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                              have q155 := Oom.fuse_both _ _ _ _ _ _ q154 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q156 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.dS)) (Oom.dot
                                                                (Int.negSucc 999999999999999999) q4 Oom.dotZ))) (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                                              have q157 := Oom.fuse_pos _ _ _ _ _ _ q155 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q156
                                                              have q158 := Oom.fuse_neg _ _ _ _ _ _ q152 rfl rfl rfl false false q157
                                                              have q159 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q148 q158)
                                                              have q160 := Oom.fuse_cancel _ _ _ _ _ _ q153 (Oom.V c.S) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                              have q161 := Oom.fuse_both _ _ _ _ _ _ q160 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q162 := Oom.fuse_pos _ _ _ _ _ _ q161 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q159
                                                              have q163 := Oom.fuse_neg _ _ _ _ _ _ q145 rfl rfl rfl false false q162
                                                              have q164 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q135 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.S) Oom.dotZ)))) _
                                                                (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q163
                                                              have q165 := Oom.fuse_cancel _ _ _ _ _ _ q44 q4 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
                                                              have q166 := Oom.fuse_cancel _ _ _ _ _ _ q165 q135 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                              have q167 := Oom.fuse_both _ _ _ _ _ _ q166 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q168 := Oom.fuse_pos _ _ _ _ _ _ q167 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q164)
                                                              have q169 := Oom.fuse_neg _ _ _ _ _ _ q141 rfl rfl rfl false false q168
                                                              let q171 := Oom.L (c.p ^ shield 400)
                                                              let q172 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q171 (Oom.dot (Int.ofNat 400) q106 Oom.dotZ))
                                                              let q174 := Oom.dot (Int.negSucc 499) q106 Oom.dotZ
                                                              have q180 := Oom.fuse_both _ _ _ _ _ _ q44 q106 (Int.negSucc 499) (Int.ofNat 400) (Int.negSucc 99) rfl
                                                              have q181 := Oom.fuse_cancel _ _ _ _ _ _ q180 q171 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q182 := Oom.fuse_both _ _ _ _ _ _ q181 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                                                              have q186 := fun (q170 : Oom.Miss false q172 → False) (q173 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                                                (Int.ofNat 1) q171 q174)) → Oom.Miss true q109 → Oom.Miss true q110 → False) (q175 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 99) q106 Oom.dotZ)))
                                                                (q176 : Oom.Miss true q109) (q177 : Oom.Miss true q110) => have q184 := (fun (q179 : Oom.Holds false q172) => have q183 := (Oom.fuse_pos _ _ _ _ _ _ q182 (@Eq.refl Bool true)
                                                                (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q175 q179 :); (q173 q183 q176 q177 :) :); (Oom.pivot _ _ (fun (q178 : Oom.Miss false q172) => q170 q178) q184 :)
                                                              have q187 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.p ^ shield 400 :)) _ (shield_eq 400) (@Eq.refl Bool true)
                                                              have q188 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 400)
                                                              have q189 := Oom.fuse_right _ _ _ _ _ _ q188 q106 (Int.ofNat 400) (Int.negSucc 0) rfl
                                                              let q190 := Oom.L c.p
                                                              have q191 := Oom.fuse_left _ _ _ _ _ _ q189 q190 (Int.ofNat 400) (Int.ofNat 1) rfl
                                                              have q192 := Oom.fuse_cancel _ _ _ _ _ _ q191 q171 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q193 := Oom.fuse_both _ _ _ _ _ _ q192 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                              have q194 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.p_eq c))
                                                              have q195 := Oom.fuse_right _ _ _ _ _ _ q31 q106 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              let q196 := Oom.L (2 ^ c.dp)
                                                              have q197 := Oom.fuse_left _ _ _ _ _ _ q195 q196 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q198 := Oom.fuse_cancel _ _ _ _ _ _ q197 q190 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q199 := Oom.fuse_both _ _ _ _ _ _ q198 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q200 := Oom.fuse_cancel _ _ _ _ _ _ q44 q106 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                              have q201 := Oom.fuse_cancel _ _ _ _ _ _ q200 q196 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q202 := Oom.fuse_both _ _ _ _ _ _ q201 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                              have q203 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dp :))
                                                              have q204 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q196 (Oom.dot (Int.ofNat 1) q106 Oom.dotZ))) q203
                                                              have q205 := Oom.fuse_pos _ _ _ _ _ _ q202 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q204
                                                              have q206 := Oom.fuse_neg _ _ _ _ _ _ q199 rfl rfl rfl false false q205
                                                              have q207 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q190 (Oom.dot (Int.ofNat 1) q196 Oom.dotZ)))) _ q194 q206
                                                              have q208 := Oom.fuse_cancel _ _ _ _ _ _ q200 q190 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q209 := Oom.fuse_both _ _ _ _ _ _ q208 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                              have q210 := Oom.fuse_pos _ _ _ _ _ _ q209 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q207)
                                                              have q211 := Oom.fuse_neg _ _ _ _ _ _ q193 rfl rfl rfl false false q210
                                                              have q212 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 400) (Int.ofNat 1)
                                                              have q213 := Oom.fuse_right _ _ _ _ _ _ q212 q4 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 399999999999999999999999999999999999999) rfl
                                                              have q214 := Oom.fuse_cancel _ _ _ _ _ _ q213 q106 (Int.negSucc 399) (Int.ofNat 1) rfl
                                                              have q215 := Oom.fuse_both _ _ _ _ _ _ q214 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                              have q216 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q30 q104)
                                                              have q217 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 400000000000000000000000000000000000000)
                                                                (Int.ofNat 400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                              have q218 := Oom.fuse_cancel _ _ _ _ _ _ q217 q4 (Int.negSucc 399999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q219 := @Eq.refl ℤ (Int.negSucc 400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                              have q220 := Oom.fuse_both _ _ _ _ _ _ q218 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q219
                                                              have q221 := Oom.fuse_pos _ _ _ _ _ _ q220 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q216
                                                              have q222 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q137 q169)
                                                              have q223 := Oom.fuse_pos _ _ _ _ _ _ q215 rfl rfl rfl true _ q221 q222
                                                              have q224 := Oom.fuse_right _ _ _ _ _ _ q31 q106 (Int.ofNat 400) (Int.negSucc 399) rfl
                                                              have q225 := Oom.fuse_cancel _ _ _ _ _ _ q224 q171 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q226 := Oom.fuse_both _ _ _ _ _ _ q225 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                              have q227 := Oom.fuse_neg _ _ _ _ _ _ q226 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q223
                                                              have q228 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q171 (Oom.dot (Int.ofNat 400) q190 Oom.dotZ)))) (Oom.Miss false
                                                                (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q171 Oom.dotZ))) _ q187 q211 q227
                                                              let q230 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 (Nat.card A))) (Oom.dot (Int.ofNat 1) q171 Oom.dotZ))
                                                              let q232 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 (Nat.card A))) q174)
                                                              have q238 := Oom.fuse_left _ _ _ _ _ _ q44 q106 (Int.negSucc 499) (Int.negSucc 499) rfl
                                                              have q239 := Oom.fuse_right _ _ _ _ _ _ q238 q171 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q240 := Oom.fuse_cancel _ _ _ _ _ _ q239 (Oom.L (Nat.clog 2 (Nat.card A))) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q241 := Oom.fuse_both _ _ _ _ _ _ q240 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                              have q245 := fun (q229 : Oom.Miss false q230 → False) (q231 : Oom.Miss true q232 → Oom.Miss true q109 → Oom.Miss true q110 → False) (q233 : Oom.Miss true (Oom.dot
                                                                (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q171 q174))) (q234 : Oom.Miss true q109) (q235 : Oom.Miss true q110) => have q243 := (fun (q237 : Oom.Holds false q230) =>
                                                                have q242 := (Oom.fuse_pos _ _ _ _ _ _ q241 rfl rfl rfl true _ q233 q237 :); (q231 q242 q234 q235 :) :); (Oom.pivot _ _ (fun (q236 : Oom.Miss false q230) => q229 q236) q243 :)
                                                              let q247 := Oom.L (Nat.clog 2 (rad c))
                                                              let q248 := Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.negSucc 0) q247 (Oom.dot (Int.ofNat 2) q4 Oom.dotZ))
                                                              have q255 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2)
                                                              have q256 := Oom.fuse_right _ _ _ _ _ _ q255 q4 (Int.ofNat 2) (Int.ofNat 1) rfl
                                                              have q257 := Oom.fuse_left _ _ _ _ _ _ q256 q106 (Int.negSucc 467) (Int.negSucc 233) rfl
                                                              have q258 := Oom.fuse_cancel _ _ _ _ _ _ q257 q247 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q259 := Oom.fuse_both _ _ _ _ _ _ q258 Oom.dotU (Int.ofNat 1) (Int.ofNat 7) (Int.ofNat 4) rfl
                                                              have q263 := fun (q246 : Oom.Miss false q248 → False) (q249 : Oom.Miss true q232 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q247 (Oom.dot
                                                                (Int.negSucc 467) q106 Oom.dotZ))) → Oom.Miss true q110 → False) (q250 : Oom.Miss true q232) (q251 : Oom.Miss true q109) (q252 : Oom.Miss true q110) => have q261 := (fun
                                                                (q254 : Oom.Holds false q248) => have q260 := (Oom.fuse_pos _ _ _ _ _ _ q259 rfl rfl rfl true _ q251 q254 :); (q249 q250 q260 q252 :) :);
                                                                (Oom.pivot _ _ (fun (q253 : Oom.Miss false q248) => q246 q253) q261 :)
                                                              have q264 := Oom.Push.cLog _ _ (Oom.eq_le (rad c) _ (@Eq.refl ℕ (c.H ^ 8 :)))
                                                              have q265 := Oom.fuse_right _ _ _ _ _ _ q31 q4 (Int.ofNat 2) (Int.negSucc 1) rfl
                                                              have q266 := Oom.fuse_left _ _ _ _ _ _ q265 (Oom.L (Nat.clog 2 (c.H ^ 8)) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q267 := Oom.fuse_cancel _ _ _ _ _ _ q266 q247 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q268 := Oom.fuse_both _ _ _ _ _ _ q267 Oom.dotU (Int.ofNat 0) (Int.ofNat 7) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
                                                              let q270 := Oom.L (Nat.clog 2 c.H * 8)
                                                              have q272 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (Nat.clog 2 c.H * 8))
                                                              have q274 := fun (q269 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q270 (Oom.dot (Int.ofNat 1) (Oom.L 8) (Oom.dot (Int.ofNat 1) (Oom.L
                                                                (Nat.clog 2 c.H)) Oom.dotZ))))) (q271 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q270 Oom.dotZ))) => And.left q272 (@Oom.Order.restore _ _ _ _
                                                                (@Oom.Order.ins _ q270 _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q269) q271
                                                              have q275 := Oom.fuse_left _ _ _ _ _ _ q265 (Oom.L (Nat.clog 2 c.H)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q276 := Oom.fuse_left _ _ _ _ _ _ q275 (Oom.L 8) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q277 := Oom.fuse_cancel _ _ _ _ _ _ q276 q270 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q278 := Oom.fuse_both _ _ _ _ _ _ q277 Oom.dotU (Int.ofNat 0) (Int.ofNat 7) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
                                                              have q279 := Oom.fuse_left _ _ _ _ _ _ q44 q4 (Int.negSucc 1) (Int.negSucc 1) rfl
                                                              have q280 := Oom.fuse_left _ _ _ _ _ _ q279 (Oom.L (Nat.clog 2 c.H)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q281 := Oom.fuse_cancel _ _ _ _ _ _ q280 (Oom.L 8) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q282 := Oom.fuse_both _ _ _ _ _ _ q281 Oom.dotU (Int.negSucc 6) (Int.ofNat 3) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                                                              have q283 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (Oom.eq_le _ _ (Scale.H_eq c)))
                                                              have q284 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.C.two c.dH))
                                                              have q285 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.dH_eq c))
                                                              let q287 := Oom.L (10 * c.dJ)
                                                              have q289 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (10 * c.dJ))
                                                              have q291 := fun (q286 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q287 (Oom.dot (Int.ofNat 1) (Oom.L c.dJ) (Oom.dot (Int.ofNat 1)
                                                                (Oom.L 10) Oom.dotZ))))) (q288 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q287 Oom.dotZ))) => And.left q289 (@Oom.Order.restore _ _ _ _
                                                                (@Oom.Order.ins _ q287 _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q286) q288
                                                              have q292 := Oom.fuse_left _ _ _ _ _ _ q265 (Oom.L 10) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q293 := Oom.fuse_left _ _ _ _ _ _ q292 (Oom.L c.dJ) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q294 := Oom.fuse_cancel _ _ _ _ _ _ q293 q287 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q295 := Oom.fuse_both _ _ _ _ _ _ q294 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                                                              have q296 := Oom.fuse_cancel _ _ _ _ _ _ q44 q4 (Int.negSucc 1) (Int.ofNat 2) rfl
                                                              have q297 := Oom.fuse_left _ _ _ _ _ _ q296 (Oom.L 10) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q298 := Oom.fuse_cancel _ _ _ _ _ _ q297 (Oom.L c.dJ) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q299 := Oom.fuse_both _ _ _ _ _ _ q298 Oom.dotU (Int.negSucc 3) (Int.ofNat 0) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                                                              have q300 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.dJ_eq c))
                                                              have q301 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.S ^ 2 :)) _ (@Eq.refl ℕ 2) (@Eq.refl Bool true)
                                                              have q302 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2)
                                                              have q303 := Oom.fuse_right _ _ _ _ _ _ q302 q4 (Int.ofNat 2) (Int.negSucc 0) rfl
                                                              have q304 := Oom.fuse_left _ _ _ _ _ _ q303 (Oom.L c.S) (Int.ofNat 2) (Int.ofNat 1) rfl
                                                              let q305 := Oom.L (c.S ^ 2)
                                                              have q306 := Oom.fuse_cancel _ _ _ _ _ _ q304 q305 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q307 := Oom.fuse_both _ _ _ _ _ _ q306 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                              have q308 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.S_eq c))
                                                              have q309 := Oom.fuse_right _ _ _ _ _ _ q31 q4 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q310 := Oom.fuse_left _ _ _ _ _ _ q309 (Oom.L (2 ^ c.dS) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q311 := Oom.fuse_cancel _ _ _ _ _ _ q310 (Oom.L c.S) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q312 := Oom.fuse_both _ _ _ _ _ _ q311 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q313 := Oom.fuse_cancel _ _ _ _ _ _ q44 q4 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                              have q314 := Oom.fuse_cancel _ _ _ _ _ _ q313 (Oom.L (2 ^ c.dS) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q315 := Oom.fuse_both _ _ _ _ _ _ q314 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                              have q316 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dS :))
                                                              have q317 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dS)) (Oom.dot (Int.ofNat 1) q4 Oom.dotZ)) :) q316
                                                              have q318 := Oom.fuse_pos _ _ _ _ _ _ q315 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q317
                                                              have q319 := Oom.fuse_neg _ _ _ _ _ _ q312 rfl rfl rfl false false q318
                                                              have q320 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.S) (Oom.dot (Int.ofNat 1) (Oom.L
                                                                (2 ^ c.dS)) Oom.dotZ))) :) _ q308 q319
                                                              have q321 := Oom.fuse_cancel _ _ _ _ _ _ q313 (Oom.L c.S) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q322 := Oom.fuse_both _ _ _ _ _ _ q321 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                              have q323 := Oom.fuse_pos _ _ _ _ _ _ q322 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q320)
                                                              have q324 := Oom.fuse_neg _ _ _ _ _ _ q307 rfl rfl rfl false false q323
                                                              have q325 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 2000000000000000000000000000000000000000000000000000000000000000000000001)
                                                              have q326 := Oom.fuse_cancel _ _ _ _ _ _ q325 q4 (Int.negSucc 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q327 := @Eq.refl ℤ (Int.negSucc 2000000000000000000000000000000000000000000000000000000000000000000000000)
                                                              have q328 := Oom.fuse_both _ _ _ _ _ _ q326 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q327
                                                              have q329 := Oom.fuse_pos _ _ _ _ _ _ q328 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q216
                                                              have q330 := Oom.fuse_cancel _ _ _ _ _ _ q265 q305 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q331 := Oom.fuse_both _ _ _ _ _ _ q330 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                              have q332 := Oom.fuse_neg _ _ _ _ _ _ q331 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q329
                                                              have q333 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q305 (Oom.dot (Int.ofNat 2) (Oom.L c.S) Oom.dotZ)))) (Oom.Miss false
                                                                (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q305 Oom.dotZ))) _ q301 q324 q332
                                                              have q334 := Oom.fuse_cancel _ _ _ _ _ _ q296 q305 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q335 := Oom.fuse_both _ _ _ _ _ _ q334 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                              have q336 := Oom.fuse_pos _ _ _ _ _ _ q335 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q333)
                                                              have q337 := Oom.fuse_left _ _ _ _ _ _ q265 q305 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q338 := Oom.fuse_cancel _ _ _ _ _ _ q337 (Oom.L c.dJ) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q339 := Oom.fuse_both _ _ _ _ _ _ q338 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q340 := Oom.fuse_neg _ _ _ _ _ _ q339 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q336
                                                              have q341 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.dJ) (Oom.dot (Int.ofNat 1) q305 Oom.dotZ)))) _ q300 q340
                                                              have q342 := Oom.fuse_pos _ _ _ _ _ _ q299 rfl rfl rfl true _ (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q44 _ _ _ (@Eq.refl ℤ
                                                                (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _
                                                                (@Oom.Laws.L_num_up _ 10 rfl 4 (@Eq.refl Bool true)))) (Oom.FM.Forward.toHolds _ _ q341)
                                                              have q343 := Oom.fuse_neg _ _ _ _ _ _ q295 rfl rfl rfl false false q342
                                                              have q344 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 2000000000000000000000000000000000000000000000000000000000000000000000005)
                                                              have q345 := Oom.fuse_cancel _ _ _ _ _ _ q344 q4 (Int.negSucc 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q346 := @Eq.refl ℤ (Int.negSucc 2000000000000000000000000000000000000000000000000000000000000000000000004)
                                                              have q347 := Oom.fuse_both _ _ _ _ _ _ q345 Oom.dotU (Int.negSucc 4) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q346
                                                              have q348 := Oom.fuse_pos _ _ _ _ _ _ q347 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q216
                                                              have q349 := Oom.fuse_cancel _ _ _ _ _ _ q265 q287 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q350 := Oom.fuse_both _ _ _ _ _ _ q349 Oom.dotU (Int.negSucc 0) (Int.ofNat 4) (Int.negSucc 4) rfl
                                                              have q351 := Oom.fuse_neg _ _ _ _ _ _ q350 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q348
                                                              have q352 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q291 q343 q351)
                                                              have q353 := Oom.fuse_cancel _ _ _ _ _ _ q296 q287 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q354 := Oom.fuse_both _ _ _ _ _ _ q353 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
                                                              have q355 := Oom.fuse_pos _ _ _ _ _ _ q354 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q352
                                                              have q356 := Oom.fuse_left _ _ _ _ _ _ q265 q287 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q357 := Oom.fuse_cancel _ _ _ _ _ _ q356 (Oom.L c.dH) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q358 := Oom.fuse_both _ _ _ _ _ _ q357 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                                                              have q359 := Oom.fuse_neg _ _ _ _ _ _ q358 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q355
                                                              have q360 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.dH) (Oom.dot (Int.ofNat 1) q287 Oom.dotZ)))) _ q285 q359
                                                              have q361 := Oom.fuse_cancel _ _ _ _ _ _ q296 (Oom.L c.dH) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q362 := Oom.fuse_both _ _ _ _ _ _ q361 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
                                                              have q363 := Oom.fuse_pos _ _ _ _ _ _ q362 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q360)
                                                              have q364 := Oom.fuse_left _ _ _ _ _ _ q265 (Oom.L c.dH) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q365 := Oom.fuse_cancel _ _ _ _ _ _ q364 (Oom.L (Nat.clog 2 (2 ^ c.dH)) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q366 := Oom.fuse_both _ _ _ _ _ _ q365 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                                                              have q367 := Oom.fuse_neg _ _ _ _ _ _ q366 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q363
                                                              have q368 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 (2 ^ c.dH))) (Oom.dot (Int.ofNat 1)
                                                                (Oom.L c.dH) Oom.dotZ))) :) _ q284 q367
                                                              have q369 := Oom.fuse_cancel _ _ _ _ _ _ q296 (Oom.L (Nat.clog 2 (2 ^ c.dH)) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q370 := Oom.fuse_both _ _ _ _ _ _ q369 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q371 := Oom.fuse_pos _ _ _ _ _ _ q370 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q368)
                                                              have q372 := Oom.fuse_left _ _ _ _ _ _ q265 (Oom.L (Nat.clog 2 (2 ^ c.dH)) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q373 := Oom.fuse_cancel _ _ _ _ _ _ q372 (Oom.L (Nat.clog 2 c.H)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q374 := Oom.fuse_both _ _ _ _ _ _ q373 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                                                              have q375 := Oom.fuse_neg _ _ _ _ _ _ q374 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q371
                                                              have q376 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 c.H)) (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2
                                                                (2 ^ c.dH))) Oom.dotZ))) :) _ q283 q375
                                                              have q377 := Oom.fuse_cancel _ _ _ _ _ _ q296 (Oom.L (Nat.clog 2 c.H)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q378 := Oom.fuse_both _ _ _ _ _ _ q377 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
                                                              have q379 := Oom.fuse_pos _ _ _ _ _ _ q378 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q376)
                                                              have q380 := Oom.fuse_pos _ _ _ _ _ _ q282 rfl rfl rfl true _ q379 (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 8 rfl 3 (@Eq.refl Bool true)))
                                                              have q381 := Oom.fuse_neg _ _ _ _ _ _ q278 rfl rfl rfl false false q380
                                                              have q382 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000004)
                                                              have q383 := Oom.fuse_cancel _ _ _ _ _ _ q382 q4 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q384 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000003)
                                                              have q385 := Oom.fuse_both _ _ _ _ _ _ q383 Oom.dotU (Int.negSucc 3) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q384
                                                              have q386 := Oom.fuse_pos _ _ _ _ _ _ q385 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q216
                                                              have q387 := Oom.fuse_cancel _ _ _ _ _ _ q303 q270 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q388 := Oom.fuse_both _ _ _ _ _ _ q387 Oom.dotU (Int.negSucc 0) (Int.ofNat 7) (Int.negSucc 3) rfl
                                                              have q389 := Oom.fuse_neg _ _ _ _ _ _ q388 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q386
                                                              have q390 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q274 q381 q389)
                                                              have q391 := Oom.fuse_cancel _ _ _ _ _ _ q296 q270 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q392 := Oom.fuse_both _ _ _ _ _ _ q391 Oom.dotU (Int.negSucc 6) (Int.ofNat 7) (Int.ofNat 0) rfl
                                                              have q393 := Oom.fuse_pos _ _ _ _ _ _ q392 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q390
                                                              have q394 := Oom.fuse_left _ _ _ _ _ _ q265 q270 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q395 := Oom.fuse_cancel _ _ _ _ _ _ q394 (Oom.L (Nat.clog 2 (c.H ^ 8)) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q396 := Oom.fuse_both _ _ _ _ _ _ q395 Oom.dotU (Int.ofNat 0) (Int.ofNat 7) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
                                                              have q397 := Oom.fuse_neg _ _ _ _ _ _ q396 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q393
                                                              have q398 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 (c.H ^ 8))) (Oom.dot
                                                                (Int.ofNat 1) q270 Oom.dotZ))) :) _ (Oom.Laws.L_leRow _ _ (Oom.C.pow c.H 8)) q397
                                                              have q399 := Oom.fuse_cancel _ _ _ _ _ _ q296 (Oom.L (Nat.clog 2 (c.H ^ 8)) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q400 := Oom.fuse_both _ _ _ _ _ _ q399 Oom.dotU (Int.negSucc 6) (Int.ofNat 7) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q401 := Oom.fuse_pos _ _ _ _ _ _ q400 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q398)
                                                              have q402 := Oom.fuse_neg _ _ _ _ _ _ q268 rfl rfl rfl false false q401
                                                              have q403 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q247 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2
                                                                (c.H ^ 8))) Oom.dotZ))) :) _ (Oom.Laws.L_leRow _ _ q264) q402
                                                              let q405 := Oom.L (Nat.clog 2 (Nat.card (Fin (rad c))))
                                                              let q406 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q405 (Oom.dot (Int.ofNat 1) q247 Oom.dotZ))
                                                              have q413 := Oom.fuse_left _ _ _ _ _ _ q44 q106 (Int.negSucc 467) (Int.negSucc 467) rfl
                                                              have q414 := Oom.fuse_right _ _ _ _ _ _ q413 q247 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q415 := Oom.fuse_cancel _ _ _ _ _ _ q414 q405 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q416 := Oom.fuse_both _ _ _ _ _ _ q415 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                              have q420 := fun (q404 : Oom.Miss false q406 → False) (q407 : Oom.Miss true q232 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q405 (Oom.dot
                                                                (Int.negSucc 467) q106 Oom.dotZ))) → Oom.Miss true q110 → False) (q408 : Oom.Miss true q232) (q409 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q247
                                                                (Oom.dot (Int.negSucc 467) q106 Oom.dotZ)))) (q410 : Oom.Miss true q110) => have q418 := (fun (q412 : Oom.Holds false q406) =>
                                                                have q417 := (Oom.fuse_pos _ _ _ _ _ _ q416 rfl rfl rfl true _ q409 q412 :); (q407 q408 q417 q410 :) :); (Oom.pivot _ _ (fun (q411 : Oom.Miss false q406) => q404 q411) q418 :)
                                                              have q421 := Oom.Push.cLog _ _ (Oom.eq_le _ _ (Nat.card_fin (rad c)))
                                                              let q423 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card K)) (Oom.dot (Int.ofNat 32) q106 Oom.dotZ))
                                                              have q430 := Oom.fuse_both _ _ _ _ _ _ q44 q106 (Int.negSucc 499) (Int.ofNat 32) (Int.negSucc 467) rfl
                                                              have q431 := Oom.fuse_left _ _ _ _ _ _ q430 q405 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q432 := Oom.fuse_cancel _ _ _ _ _ _ q431 (Oom.L (Nat.card K)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q433 := Oom.fuse_both _ _ _ _ _ _ q432 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                              have q437 := fun (q422 : Oom.Miss false q423 → False) (q424 : Oom.Miss true q232 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card K))
                                                                (Oom.dot (Int.ofNat 1) q405 q174))) → Oom.Miss true q110 → False) (q425 : Oom.Miss true q232) (q426 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q405
                                                                (Oom.dot (Int.negSucc 467) q106 Oom.dotZ)))) (q427 : Oom.Miss true q110) => have q435 := (fun (q429 : Oom.Holds false q423) =>
                                                                have q434 := (Oom.fuse_pos _ _ _ _ _ _ q433 rfl rfl rfl true _ q426 q429 :); (q424 q425 q434 q427 :) :); (Oom.pivot _ _ (fun (q428 : Oom.Miss false q423) => q422 q428) q435 :)
                                                              have q438 := Oom.fuse_right _ _ _ _ _ _ q31 q106 (Int.ofNat 32) (Int.negSucc 31) rfl
                                                              let q439 := Oom.L (c.p ^ shield 32)
                                                              have q440 := Oom.fuse_left _ _ _ _ _ _ q438 q439 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q441 := Oom.fuse_cancel _ _ _ _ _ _ q440 (Oom.L (Nat.card K)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q442 := Oom.fuse_both _ _ _ _ _ _ q441 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q443 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.p ^ shield 32 :)) _ (shield_eq 32) (@Eq.refl Bool true)
                                                              have q444 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 32)
                                                              have q445 := Oom.fuse_right _ _ _ _ _ _ q444 q106 (Int.ofNat 32) (Int.negSucc 0) rfl
                                                              have q446 := Oom.fuse_left _ _ _ _ _ _ q445 q190 (Int.ofNat 32) (Int.ofNat 1) rfl
                                                              have q447 := Oom.fuse_cancel _ _ _ _ _ _ q446 q439 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q448 := Oom.fuse_both _ _ _ _ _ _ q447 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                              have q449 := Oom.fuse_neg _ _ _ _ _ _ q448 rfl rfl rfl false false q210
                                                              have q450 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 32) (Int.ofNat 1)
                                                              have q451 := Oom.fuse_right _ _ _ _ _ _ q450 q4 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 31999999999999999999999999999999999999) rfl
                                                              have q452 := Oom.fuse_cancel _ _ _ _ _ _ q451 q106 (Int.negSucc 31) (Int.ofNat 1) rfl
                                                              have q453 := Oom.fuse_both _ _ _ _ _ _ q452 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                              have q454 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 32000000000000000000000000000000000000)
                                                                (Int.ofNat 32000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                              have q455 := Oom.fuse_cancel _ _ _ _ _ _ q454 q4 (Int.negSucc 31999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q456 := @Eq.refl ℤ (Int.negSucc 32000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                              have q457 := Oom.fuse_both _ _ _ _ _ _ q455 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q456
                                                              have q458 := Oom.fuse_pos _ _ _ _ _ _ q457 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q216
                                                              have q459 := Oom.fuse_pos _ _ _ _ _ _ q453 rfl rfl rfl true _ q458 q222
                                                              have q460 := Oom.fuse_cancel _ _ _ _ _ _ q438 q439 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q461 := Oom.fuse_both _ _ _ _ _ _ q460 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                              have q462 := Oom.fuse_neg _ _ _ _ _ _ q461 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q459
                                                              have q463 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q439 (Oom.dot (Int.ofNat 32) q190 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                                (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q439 Oom.dotZ))) _ q443 q449 q462
                                                              have q464 := Oom.fuse_cancel _ _ _ _ _ _ q44 q106 (Int.negSucc 31) (Int.ofNat 32) rfl
                                                              have q465 := Oom.fuse_cancel _ _ _ _ _ _ q464 q439 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q466 := Oom.fuse_both _ _ _ _ _ _ q465 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                              have q467 := Oom.fuse_pos _ _ _ _ _ _ q466 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q463)
                                                              have q468 := Oom.fuse_neg _ _ _ _ _ _ q442 rfl rfl rfl false false q467
                                                              have q469 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card K)) (Oom.dot (Int.ofNat 1) q439 Oom.dotZ)))) _
                                                                (Oom.Laws.L_leRow _ _ hk) q468
                                                              let q471 := Oom.L (Nat.clog 2 (Nat.card (Fin (rad c))) * Nat.card K)
                                                              let q472 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q471 q174)
                                                              have q480 := Oom.fuse_right _ _ _ _ _ _ q44 q106 (Int.negSucc 499) (Int.negSucc 499) rfl
                                                              have q481 := Oom.fuse_left _ _ _ _ _ _ q480 q405 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q482 := Oom.fuse_left _ _ _ _ _ _ q481 (Oom.L (Nat.card K)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q483 := Oom.fuse_cancel _ _ _ _ _ _ q482 q471 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q484 := Oom.fuse_both _ _ _ _ _ _ q483 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q486 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 500)
                                                              have q487 := Oom.fuse_right _ _ _ _ _ _ q486 q106 (Int.negSucc 499) (Int.negSucc 0) rfl
                                                              have q488 := Oom.fuse_cancel _ _ _ _ _ _ q487 q471 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                              have q489 := Oom.fuse_both _ _ _ _ _ _ q488 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                              have q492 := fun (q470 : Oom.Miss true q232 → Oom.Miss true q472 → False) (q473 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q471 (Oom.dot
                                                                (Int.ofNat 1) (Oom.L (Nat.card K)) (Oom.dot (Int.ofNat 1) q405 Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q471 Oom.dotZ)) → False)
                                                                (q474 : Oom.Miss true q232) (q475 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card K)) (Oom.dot (Int.ofNat 1) q405 q174))))
                                                                (q476 : Oom.Miss true q110) => have q478 := (fun (q477 : Oom.Miss true q472) => q470 q474 q477 :); have q491 := (fun (q479 : Oom.Holds true q472) =>
                                                                have q485 := (Oom.fuse_pos _ _ _ _ _ _ q484 rfl rfl rfl false _ q475 q479 :); have q490 := (Oom.fuse_pos _ _ _ _ _ _ q489 rfl rfl rfl false _ q476 q479 :);
                                                                (q473 q485 q490 :) :); (Oom.pivot _ _ q478 q491 :)
                                                              let q494 := Oom.L (Nat.clog 2 (Nat.card (Fin (rad c)) ^ Nat.card K))
                                                              let q495 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q494 (Oom.dot (Int.ofNat 1) q471 Oom.dotZ))
                                                              have q501 := Oom.fuse_right _ _ _ _ _ _ q238 q471 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q502 := Oom.fuse_cancel _ _ _ _ _ _ q501 q494 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q503 := Oom.fuse_both _ _ _ _ _ _ q502 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                              have q507 := fun (q493 : Oom.Miss false q495 → False) (q496 : Oom.Miss true q232 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q494 q174)) → False)
                                                                (q497 : Oom.Miss true q232) (q498 : Oom.Miss true q472) => have q505 := (fun (q500 : Oom.Holds false q495) => have q504 := (Oom.fuse_pos _ _ _ _ _ _ q503 (@Eq.refl Bool true)
                                                                (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q498 q500 :); (q496 q497 q504 :) :); (Oom.pivot _ _ (fun (q499 : Oom.Miss false q495) => q493 q499) q505 :)
                                                              let q509 := Nat.clog 2 (Nat.card (K → Fin (rad c)))
                                                              let q510 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q509) (Oom.dot (Int.ofNat 1) q494 Oom.dotZ))
                                                              have q516 := Oom.fuse_right _ _ _ _ _ _ q238 q494 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q517 := Oom.fuse_cancel _ _ _ _ _ _ q516 (Oom.L q509) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q518 := Oom.fuse_both _ _ _ _ _ _ q517 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                              have q522 := fun (q508 : Oom.Miss false q510 → False) (q511 : Oom.Miss true q232 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1)
                                                                (Oom.L q509) q174)) → False) (q512 : Oom.Miss true q232) (q513 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q494 q174))) => have q520 := (fun
                                                                (q515 : Oom.Holds false q510) => have q519 := (Oom.fuse_pos _ _ _ _ _ _ q518 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q513 q515 :);
                                                                (q511 q512 q519 :) :); (Oom.pivot _ _ (fun (q514 : Oom.Miss false q510) => q508 q514) q520 :)
                                                              have q523 := Oom.eq_le _ _ (@Nat.card_fun _ (Fin (rad c)) qi1)
                                                              let q525 := Oom.L (Nat.clog 2 (Nat.card A) + q509)
                                                              let q526 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q525 q174)
                                                              have q532 := Oom.fuse_left _ _ _ _ _ _ q480 (Oom.L (Nat.clog 2 (Nat.card A))) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q533 := Oom.fuse_cancel _ _ _ _ _ _ q532 q525 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                              have q534 := Oom.fuse_both _ _ _ _ _ _ q533 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                              have q536 := Oom.fuse_left _ _ _ _ _ _ q480 (Oom.L q509) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q537 := Oom.fuse_cancel _ _ _ _ _ _ q536 q525 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q538 := Oom.fuse_both _ _ _ _ _ _ q537 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                              have q542 := fun (q524 : Oom.Miss true q526 → False) (q527 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q525 (Oom.dot (Int.ofNat 1) (Oom.L
                                                                (Nat.clog 2 (Nat.card A))) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q525 (Oom.dot (Int.ofNat 1) (Oom.L q509) Oom.dotZ))) → False)
                                                                (q528 : Oom.Miss true q232) (q529 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q509) q174))) => have q540 := (fun
                                                                (q531 : Oom.Holds true q526) => have q535 := (Oom.fuse_pos _ _ _ _ _ _ q534 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q528 q531 :);
                                                                have q539 := (Oom.fuse_pos _ _ _ _ _ _ q538 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q529 q531 :); (q527 q535 q539 :) :);
                                                                (Oom.pivot _ _ (fun (q530 : Oom.Miss true q526) => q524 q530) q540 :)
                                                              let q544 := Oom.L q2
                                                              let q545 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q544 (Oom.dot (Int.ofNat 1) q525 Oom.dotZ))
                                                              have q550 := Oom.fuse_right _ _ _ _ _ _ q238 q525 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q551 := Oom.fuse_cancel _ _ _ _ _ _ q550 q544 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q552 := Oom.fuse_both _ _ _ _ _ _ q551 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q556 := fun (q543 : Oom.Miss false q545 → False) (q546 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q544 q174)) → False)
                                                                (q547 : Oom.Miss true q526) => have q554 := (fun (q549 : Oom.Holds false q545) => have q553 := (Oom.fuse_pos _ _ _ _ _ _ q552 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                                (@Eq.refl Bool true) true _ q547 q549 :); (q546 q553 :) :); (Oom.pivot _ _ (fun (q548 : Oom.Miss false q545) => q543 q548) q554 :)
                                                              have q557 := Oom.eq_le _ _ (Nat.card_prod A (K → Fin (rad c)))
                                                              have q558 := Oom.fuse_right _ _ _ _ _ _ q31 q525 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q559 := Oom.fuse_left _ _ _ _ _ _ q558 (Oom.L (Nat.clog 2 (Nat.card A * Nat.card (K → Fin (rad c))))) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q560 := Oom.fuse_cancel _ _ _ _ _ _ q559 q544 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q561 := Oom.fuse_both _ _ _ _ _ _ q560 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q562 := Oom.fuse_cancel _ _ _ _ _ _ q44 q525 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                              have q563 := Oom.fuse_cancel _ _ _ _ _ _ q562 (Oom.L (Nat.clog 2 (Nat.card A * Nat.card (K → Fin (rad c))))) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q564 := Oom.fuse_both _ _ _ _ _ _ q563 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q565 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 (Nat.card A * Nat.card (K → Fin (rad c))))) (Oom.dot
                                                                (Int.ofNat 1) q525 Oom.dotZ))) (@Oom.Laws.L_leRow _ _ (@Oom.C.mul _ _))
                                                              have q566 := Oom.fuse_pos _ _ _ _ _ _ q564 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q565
                                                              have q567 := Oom.fuse_neg _ _ _ _ _ _ q561 rfl rfl rfl false false q566
                                                              have q568 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q544 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 (Nat.card A * Nat.card
                                                                (K → Fin (rad c))))) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ q557)) q567
                                                              have q572 := Oom.fuse_right _ _ _ _ _ _ q31 q106 (Int.negSucc 499) (Int.ofNat 500) rfl
                                                              have q573 := Oom.fuse_left _ _ _ _ _ _ q572 (Oom.L (keyspace c)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q574 := Oom.fuse_cancel _ _ _ _ _ _ q573 q544 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q575 := Oom.fuse_both _ _ _ _ _ _ q574 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              let q577 := Oom.L (c.p ^ shield 500)
                                                              have q578 := Oom.eq_le _ (keyspace c) (@Eq.refl ℕ (c.p ^ shield 500 :))
                                                              have q580 := fun (q576 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (keyspace c)) (Oom.dot (Int.negSucc 0) q577 Oom.dotZ)))) =>
                                                                Oom.Laws.L_leRow _ _ q578 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q577 _ _ _ rfl) q576)
                                                              have q581 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.p ^ shield 500 :)) _ (shield_eq 500) (@Eq.refl Bool true)
                                                              have q582 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 500)
                                                              have q583 := Oom.fuse_right _ _ _ _ _ _ q582 q106 (Int.negSucc 499) (Int.ofNat 1) rfl
                                                              have q584 := Oom.fuse_left _ _ _ _ _ _ q583 q190 (Int.negSucc 499) (Int.negSucc 0) rfl
                                                              have q585 := Oom.fuse_cancel _ _ _ _ _ _ q584 q577 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q586 := Oom.fuse_both _ _ _ _ _ _ q585 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                              have q589 := fun (q587 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q190 (Oom.dot (Int.negSucc 0) q196 Oom.dotZ)))) => Oom.Laws.L_leRow _ _
                                                                (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.p_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q196 q190 _ _ rfl) q587)
                                                              have q590 := Oom.fuse_right _ _ _ _ _ _ q31 q106 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                              have q591 := Oom.fuse_left _ _ _ _ _ _ q590 q196 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q592 := Oom.fuse_cancel _ _ _ _ _ _ q591 q190 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q593 := Oom.fuse_both _ _ _ _ _ _ q592 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q594 := Oom.fuse_cancel _ _ _ _ _ _ q44 q106 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q595 := Oom.fuse_cancel _ _ _ _ _ _ q594 q196 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                              have q596 := Oom.fuse_both _ _ _ _ _ _ q595 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                              have q597 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dp :))
                                                              have q598 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q196 (Oom.dot (Int.negSucc 0) q106 Oom.dotZ))) q597
                                                              have q599 := Oom.fuse_pos _ _ _ _ _ _ q596 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q598
                                                              have q600 := Oom.fuse_neg _ _ _ _ _ _ q593 rfl rfl rfl false false q599
                                                              have q601 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q589 q600)
                                                              have q602 := Oom.fuse_cancel _ _ _ _ _ _ q594 q190 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                              have q603 := Oom.fuse_both _ _ _ _ _ _ q602 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                              have q604 := Oom.fuse_pos _ _ _ _ _ _ q603 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q601
                                                              have q605 := Oom.fuse_neg _ _ _ _ _ _ q586 rfl rfl rfl false false q604
                                                              have q606 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q577 (Oom.dot (Int.negSucc 499) q190 Oom.dotZ)))) _ q581 q605
                                                              have q607 := Oom.fuse_cancel _ _ _ _ _ _ q44 q106 (Int.ofNat 500) (Int.negSucc 499) rfl
                                                              have q608 := Oom.fuse_cancel _ _ _ _ _ _ q607 q577 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                              have q609 := Oom.fuse_both _ _ _ _ _ _ q608 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                              have q610 := Oom.fuse_pos _ _ _ _ _ _ q609 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q606)
                                                              have q611 := Oom.fuse_left _ _ _ _ _ _ q572 q577 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q612 := Oom.fuse_cancel _ _ _ _ _ _ q611 (Oom.L (keyspace c)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q613 := Oom.fuse_both _ _ _ _ _ _ q612 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q614 := Oom.fuse_neg _ _ _ _ _ _ q613 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q610
                                                              have q615 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q580 q614)
                                                              have q616 := Oom.fuse_cancel _ _ _ _ _ _ q607 (Oom.L (keyspace c)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                              have q617 := Oom.fuse_both _ _ _ _ _ _ q616 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                              have q618 := Oom.fuse_pos _ _ _ _ _ _ q617 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q615
                                                              have q619 := Oom.fuse_neg _ _ _ _ _ _ q575 rfl rfl rfl true true q618
                                                              have q621 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (Nat.clog 2 (Nat.card A) + q509))
                                                              have q627 := fun (q624 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q471 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card K)) (Oom.dot
                                                                (Int.ofNat 1) q405 Oom.dotZ))))) (q625 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q471 Oom.dotZ))) => And.left
                                                                (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q471 _ _ _ (@Oom.Order.step _ _ q405 _ _ _ rfl) rfl) q624) q625
                                                              have q633 := fun (q1 : Nat.lt (keyspace c) q2) => have q571 := (fun (q569 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q544 (Oom.dot (Int.negSucc 0)
                                                                (Oom.L (keyspace c)) Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q544 _ _ rfl) q569) :);
                                                                have q620 := (Oom.combine _ _ _ q556 q568 (Oom.FM.Forward.lift1 _ _ q571 q619) :); have q622 := (Oom.combine _ _ _ q522 (Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ q523))
                                                                (Oom.combine _ _ _ q542 q620 (And.left q621)) :); have q623 := (Oom.combine _ _ _ q507 (@Oom.Laws.L_leRow _ _ (@Oom.C.pow _ _)) q622 :);
                                                                have q628 := (Oom.combine _ _ _ q437 q469 (Oom.combine _ _ _ q492 q623 q627) :); have q629 := (Oom.combine _ _ _ q420 (Oom.Laws.L_leRow _ _ q421) q628 :);
                                                                have q630 := (Oom.combine _ _ _ q245 (Oom.Laws.L_leRow _ _ ha) (Oom.combine _ _ _ q263 q403 q629) :); have q631 := (Oom.combine _ _ _ q133 (Oom.FM.Forward.lift1 _ _ q137 q169)
                                                                (Oom.combine _ _ _ q186 q228 q630) :); (Oom.combine _ _ _ q26 (Oom.FM.Forward.lift1 _ _ q30 q104) q631 :)
                                                              exact Nat.le_of_not_gt q633)) hn
  let w : Validator c A S K := ⟨p, full, key⟩
  refine ⟨w, le, d, fun e he a r src x u => ?_⟩
  let j := w.job a r src
  have inp : j.input x u ∘ p.number = u ∘ src := by
    funext s
    exact (p.input _ _ _ _ (show s ∈ p.live by simp [full])).trans (inner_get ..)
  have h := hd e he (a, r) j.size (j.size.val + 1) (j.input x u) (by omega)
  rw [inp] at h
  exact h

end OAI.NumberTheory.HeckeWeil.Flats.Press.Validator
