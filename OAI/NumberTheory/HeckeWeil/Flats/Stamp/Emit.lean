-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.HeckeWeil.Flats.Stamp.Engine
public import OAI.NumberTheory.HeckeWeil.Flats.Stamp.Ribbon

/-!
# Compiled form
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Stamp

open scoped Classical

open Ribbon

namespace Engine

variable (E : Engine)

/-- Input split. -/
def pins (i) (x : E.Input) : Pins (E.T.req i).width :=
  fun j t => static (d := fun i => (E.T.req i).width j)
    (by simpa using congrFun E.T.width j) (x j t) i

lemma pins_rel {x x'} (i s) (h : E.r.layout.rel s x x') :
    (E.T.req i).layout.rel s (E.pins i x) (E.pins i x') := by
  rw [Request.rel] at *
  rw [E.T.edge]
  intro j t e
  unfold pins; rw [h j t e]

lemma pins_ask (x) : ∏ i, ask (E.pins i x) = ask x := by
  unfold ask
  by_cases h : ∀ j, x j false = x j true
  · simp [pins, h]
  rw [if_neg h]
  obtain ⟨j, ne⟩ := not_forall.mp h
  have fail : ¬ ∀ i, E.pins i x j false = E.pins i x j true := by
    intro g; exact ne (Equiv.injective _ (funext g))
  obtain ⟨i, d⟩ := not_forall.mp fail
  exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg (fun g => d (g j)))

lemma pins_wire (i) : Gates (E.pins i) 0 := by
  unfold pins
  (suffices q0 : (tally fun (i : E.D) => tally fun (i : Bool) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)) ≤ OfNat.ofNat (nat_lit 0) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q9 := fun (q1 : E.D) => have q3 := (@Cost.eval _ _ _ _ _ _ (fun s => s) (@Cost.own (Input E) instBusForall) q1 :); have q4 := (@Finset.sum_apply E.T.I E.D (fun a => ℕ) (fun i => Nat.instAddCommMonoid) q1 Finset.univ (fun c =>
        (E.T.req c).width) :); have q5 := (congrFun' (@congrArg _ (ℕ → Prop) _ _ Eq q4) (E.r.width q1) :); have q6 := (Eq.mp q5 (congrFun (@Train.width E.D E.M E.r E.T) q1) :); have q8 := (fun (q2 : Bool) => Cost.eval (Cost.map
        (Cost.eval q3 q2) (static_wire q6)) i :); (@Cost.lam _ _ _ Bool.instFinite _ _ _ _ q8 :)
      have q10 := @Cost.lam _ _ _ (@Finite.of_fintype E.D E.finite) _ _ _ _ q9
      exact Cost.le q10 q0)); (set_option backward.isDefEq.respectTransparency false in
                               have q2 := @Finite.of_fintype E.D E.finite
                               let q3 := tally fun (i : E.D) => tally fun (i : Bool) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)
                               have q4 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                               let q5 := @Oom.L (@Finset.sum E.D ℕ _ (@Finset.univ E.D (Fintype.ofFinite E.D)) (fun (i : E.D) => tally fun (i : Bool) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)))
                               have q6 := Oom.fuse_left _ _ _ _ _ _ q4 q5 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q7 := Oom.fuse_cancel _ _ _ _ _ _ q6 (Oom.L q3) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q8 := Oom.fuse_both _ _ _ _ _ _ q7 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                               let q9 := peak fun (i : E.D) => tally fun (i : Bool) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)
                               have q10 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (Nat.card E.D * q9))
                               have q12 := Nat.le_refl (tally fun (i : Bool) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0))
                               have q13 := Oom.Laws.L_leRow _ _ (peak_le (fun (q11 : E.D) => q12))
                               have q14 := @Eq.refl ℕ (Nat.card Bool * peak fun (i : Bool) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0))
                               have q15 := And.right (And.right (Oom.Laws.L_mulRow_up _ _ _ q14))
                               have q17 := peak_le (fun (q16 : Bool) => Nat.le_refl (0 + 0))
                               have q18 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0)))
                               have q19 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                               have q20 := Oom.fuse_cancel _ _ _ _ _ _ q19 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q21 := Oom.fuse_both _ _ _ _ _ _ q20 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                               have q22 := Oom.fuse_pos _ _ _ _ _ _ q21 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                               have q23 := Oom.fuse_left _ _ _ _ _ _ q4 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q24 := Oom.fuse_cancel _ _ _ _ _ _ q23 (Oom.L (0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q25 := Oom.fuse_both _ _ _ _ _ _ q24 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q26 := Oom.fuse_neg _ _ _ _ _ _ q25 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q22
                               have q27 := Oom.fuse_both _ _ _ _ _ _ q20 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q28 := Oom.fuse_pos _ _ _ _ _ _ q27 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                               have q29 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) Oom.dotZ))) _ q28
                               have q30 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _ (And.right q18) q26 q29
                               have q31 := Oom.fuse_cancel _ _ _ _ _ _ q19 (Oom.L (0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q32 := Oom.fuse_both _ _ _ _ _ _ q31 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                               have q33 := Oom.fuse_pos _ _ _ _ _ _ q32 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q30)
                               have q34 := Oom.fuse_left _ _ _ _ _ _ q4 (Oom.L (0 + 0)) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q35 := Oom.fuse_cancel _ _ _ _ _ _ q34 (Oom.L (peak fun (i : Bool) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0))) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q36 := Oom.fuse_both _ _ _ _ _ _ q35 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                               have q37 := Oom.fuse_neg _ _ _ _ _ _ q36 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q33
                               have q38 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) (Oom.L (peak fun (i : Bool) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)))
                                 (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0))) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q17) q37
                               have q39 := Oom.fuse_cancel _ _ _ _ _ _ q19 (Oom.L (peak fun (i : Bool) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0))) (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q40 := Oom.fuse_both _ _ _ _ _ _ q39 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q41 := Oom.fuse_pos _ _ _ _ _ _ q40 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q38)
                               have q42 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) (Oom.L (Nat.card Bool * peak fun (i : Bool) => OfNat.ofNat
                                 (nat_lit 0) + OfNat.ofNat (nat_lit 0))) Oom.dotZ))) _ q41
                               have q43 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.negSucc (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) (Oom.L (Nat.card Bool * peak fun (i : Bool) => OfNat.ofNat
                                 (nat_lit 0) + OfNat.ofNat (nat_lit 0))) Oom.dotZ))) _ _ q15 (@Oom.FM.Forward.trivialImp _) q42
                               have q44 := Oom.fuse_cancel _ _ _ _ _ _ q19 (Oom.L (Nat.card Bool * peak fun (i : Bool) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0))) (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q45 := Oom.fuse_both _ _ _ _ _ _ q44 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q46 := Oom.fuse_pos _ _ _ _ _ _ q45 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q43)
                               have q47 := Oom.fuse_left _ _ _ _ _ _ q4 (Oom.L (Nat.card Bool * peak fun (i : Bool) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0))) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q48 := Oom.fuse_cancel _ _ _ _ _ _ q47 (@Oom.L (@Finset.sum Bool ℕ _ (@Finset.univ Bool (Fintype.ofFinite Bool)) (fun i => 0 + 0))) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q49 := Oom.fuse_both _ _ _ _ _ _ q48 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                               have q50 := Oom.fuse_neg _ _ _ _ _ _ q49 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q46
                               have q51 := @Oom.sum_bound Bool (Fintype.ofFinite Bool) (fun i => 0 + 0)
                               have q52 := Oom.FM.Forward.lift1 (@Oom.Miss false (@Oom.dot (Int.ofNat 0) Oom.dotU (@Oom.dot (Int.negSucc 0) (@Oom.L (@Finset.sum Bool ℕ _ (@Finset.univ Bool (Fintype.ofFinite Bool)) (fun i => 0 + 0)))
                                 (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L (Nat.card Bool * peak fun (i : Bool) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0))) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q51) q50
                               have q53 := Oom.fuse_cancel _ _ _ _ _ _ q19 (@Oom.L (@Finset.sum Bool ℕ _ (@Finset.univ Bool (Fintype.ofFinite Bool)) (fun i => 0 + 0))) (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q54 := Oom.fuse_both _ _ _ _ _ _ q53 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q55 := Oom.fuse_pos _ _ _ _ _ _ q54 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q52)
                               have q56 := Oom.fuse_left _ _ _ _ _ _ q4 (@Oom.L (@Finset.sum Bool ℕ _ (@Finset.univ Bool (Fintype.ofFinite Bool)) (fun i => 0 + 0))) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q57 := Oom.fuse_cancel _ _ _ _ _ _ q56 (Oom.L (tally fun (i : Bool) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0))) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q58 := Oom.fuse_both _ _ _ _ _ _ q57 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                               have q59 := Oom.fuse_neg _ _ _ _ _ _ q58 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q55
                               have q60 := Oom.FM.Forward.lift1 (@Oom.Miss false (@Oom.dot (Int.ofNat 0) Oom.dotU (@Oom.dot (Int.negSucc 0) (Oom.L (tally fun (i : Bool) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0))) (@Oom.dot
                                 (Int.ofNat 1) (@Oom.L (@Finset.sum Bool ℕ _ (@Finset.univ Bool (Fintype.ofFinite Bool)) (fun i => 0 + 0))) Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) q59
                               have q61 := Oom.fuse_cancel _ _ _ _ _ _ q19 (Oom.L (tally fun (i : Bool) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0))) (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q62 := Oom.fuse_both _ _ _ _ _ _ q61 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q63 := Oom.fuse_pos _ _ _ _ _ _ q62 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q60)
                               have q64 := Oom.fuse_left _ _ _ _ _ _ q4 (Oom.L (tally fun (i : Bool) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0))) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q65 := Oom.fuse_cancel _ _ _ _ _ _ q64 (Oom.L q9) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q66 := Oom.fuse_both _ _ _ _ _ _ q65 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                               have q67 := Oom.fuse_neg _ _ _ _ _ _ q66 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q63
                               have q68 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) (Oom.L q9) (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L (tally fun (i : Bool) =>
                                 OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0))) Oom.dotZ)))) _ q13 q67
                               have q69 := Oom.fuse_cancel _ _ _ _ _ _ q19 (Oom.L q9) (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q70 := Oom.fuse_both _ _ _ _ _ _ q69 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q71 := Oom.fuse_pos _ _ _ _ _ _ q70 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q68)
                               let q72 := Oom.L (Nat.card E.D * q9)
                               let q73 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q72 Oom.dotZ)
                               have q74 := Oom.FM.Forward.constImp (Oom.Miss false q73) _ q71
                               have q75 := Oom.FM.Forward.lift2 (Oom.Miss false q73) _ _ (And.right (And.right q10)) (@Oom.FM.Forward.trivialImp _) q74
                               have q76 := Oom.fuse_cancel _ _ _ _ _ _ q19 q72 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q77 := Oom.fuse_both _ _ _ _ _ _ q76 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                               have q78 := Oom.fuse_pos _ _ _ _ _ _ q77 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q75)
                               have q79 := Oom.fuse_left _ _ _ _ _ _ q4 q72 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q80 := Oom.fuse_cancel _ _ _ _ _ _ q79 q5 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q81 := Oom.fuse_both _ _ _ _ _ _ q80 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                               have q82 := Oom.fuse_neg _ _ _ _ _ _ q81 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q78
                               have q83 := @Oom.sum_bound E.D (Fintype.ofFinite E.D) (fun (i : E.D) => tally fun (i : Bool) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0))
                               have q84 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q5 (Oom.dot (Int.ofNat 1) q72 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q83) q82
                               have q85 := Oom.fuse_cancel _ _ _ _ _ _ q19 q5 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q86 := Oom.fuse_both _ _ _ _ _ _ q85 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                               have q87 := Oom.fuse_pos _ _ _ _ _ _ q86 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q84)
                               have q88 := Oom.fuse_neg _ _ _ _ _ _ q8 rfl rfl rfl false false q87
                               have q90 := Oom.fuse_cancel _ _ _ _ _ _ q19 (Oom.L q3) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q91 := Oom.fuse_both _ _ _ _ _ _ q90 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q94 := fun (q1 : Nat.lt 0 q3) => have q89 := (Oom.FM.Forward.toHolds _ _ (And.right (Oom.Laws.L_ltRow _ _ q1)) :); have q92 := (Oom.fuse_pos _ _ _ _ _ _ q91 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                 (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q89 :);
                                 (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q3) (Oom.dot (Int.ofNat 1) q5 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q3 _ (@Oom.eq_le q3 _ rfl)) q88 q92 :)
                               exact Nat.le_of_not_gt q94)

/-- Sign on one small block, ignoring unused bits. -/
def cellSign (s i) (t : Bits (E.len i))
    (x : Pins (E.T.req i).width) (v : E.M.A → Bits E.s) :=
  (E.leaf i t).sign s x (fun a => take ((E.info i t).width a).is_le (v a))

/-- Payload edge's piece lengths. -/
def slots (t : E.Tag) (a : E.M.A) (i) := (E.info i (t i)).width a

/-- Product of signs of leaves chosen by tag. -/
def output (s : E.M.S) (t : E.Tag) (x : E.Input) (v : E.BusMap) : SignType :=
  let vv := fun a => gather (E.slots t a) (v a)
  ∏ i, E.cellSign s i (t i) (E.pins i x) (fun a => vv a i)

lemma output_local {s t x x'} {v v' : E.BusMap}
    (h : E.r.layout.rel s x x')
    (g : ∀ a, E.M.At s a → v a = v' a) :
    E.output s t x v = E.output s t x' v' := by
  refine Finset.prod_congr rfl fun i _ =>
    (E.leaf i (t i)).local_sign s (E.pins_rel i s h) ?_
  intro a e; simp only [g a e]

/-- Check metadata. -/
def checked (s) (k : E.Code) (t : E.Tag) (x : E.Input) (v : E.BusMap) :=
  keep (E.code t = k) (E.output s t x v)

/-- Tag decode. -/
def tags : Bits E.headLen ≃ E.Tag := static rfl

/-- Check header and emit. -/
def emit (s) (k : E.Code) (x : E.Input) (y : Stock E.head) (v : E.BusMap) :=
  let t := E.tags (Market.hear s y)
  keep (Market.audible s y) (E.checked s k t x v)

lemma emit_local {s k x x'} {y y' : Stock E.head} {v v' : E.BusMap}
    (h : E.r.layout.rel s x x')
    (g : E.M.Sees s y y')
    (p : ∀ a, E.M.At s a → v a = v' a) :
    E.emit s k x y v = E.emit s k x' y' v' := by
  simp only [emit, checked, g.audible_eq, g.hear_eq, E.output_local h p]

lemma emit_sum (k x v) :
    (∑ y, ∏ s, (E.emit s k x y v : ℚ)) =
      ∑ t, if E.code t = k then ∏ s, (E.output s t x v : ℚ) else 0 := by
  refine (Market.sum_broadcast (fun s z => E.checked s k (E.tags z) x v)).trans ?_
  refine Fintype.sum_equiv E.tags _ _ (fun z => ?_)
  split <;> simp [checked, keep, *]

/-- Compiled form. -/
def form : Form E.M.S E.M.A E.r.width E.w E.b where
  valid := E.valid
  sign s k x y :=
    E.emit s k x (fun a => take (E.head_le a) (y a)) (fun a => drop (E.head a) (y a))

lemma digit_local (s) (k : E.Code) (x x' : E.Input) (y y' : Load k)
    (h : ∀ i t, E.r.edge i t = s → x i t = x' i t)
    (g : ∀ a t, E.M.edge a t = s → y a = y' a) :
    E.form.digit k x y s = E.form.digit k x' y' s := by
  have p a (e : E.M.At s a) : pad y a = pad y' a := by
    obtain ⟨t, e⟩ := e; unfold pad; rw [g a t e]
  refine E.emit_local ((E.r.rel ..).mpr h) ?_ ?_ <;> intro a e <;> simp only [p a e]

end Engine

end OAI.NumberTheory.HeckeWeil.Flats.Stamp
