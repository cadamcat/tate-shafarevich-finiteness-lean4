-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Gate.Stage
public import OAI.NumberTheory.EllipticRank.Gate.Bound
public import OAI.NumberTheory.EllipticRank.Housing.Mass

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Wind Housing
open scoped Classical

/-!
Each row receives translation from the preceding row. The `fuelSite`
sector belongs to the output row. We also consider the wrap-around hop,
although that output is dropped.
-/

namespace Stage
variable (t : Stage)

abbrev Haxis : Axis t.d := .inr 0

def prev : t.Row ≃ t.Row := Equiv.subRight 1

theorem offset_prev (i) : t.offset (t.prev i) = -t.offset i := by
  change t.offset (i-1) = _
  have odd : i.val % 2 ≠ (i-1).val % 2 := by
    have hn := NeZero.ne t.N
    by_cases h : i = 0
    · have ho : (1 : t.Row).val = 1 := (Fin.val_one' _).trans (Nat.mod_eq_of_lt (by omega))
      rw [h,Fin.val_sub,ho,Fin.val_zero,Nat.mod_eq_of_lt (show 2*t.N-1+0 < _ by omega)]; omega
    rw [Fin.val_sub_one_of_ne_zero h]; have := Fin.val_ne_zero_iff.mpr h; omega
  unfold offset
  split <;> split <;> first | omega | rw [neg_neg] | rfl

theorem val_prev (i : t.Row) (h : i ≠ 0) : (t.prev i).val + 1 = i.val := by
  change (i-1).val + 1 = _
  rw [Fin.val_sub_one_of_ne_zero h]; have := Fin.val_ne_zero_iff.mpr h; omega

theorem offset_abs (i) : |t.offset i| = t.half := by
  unfold offset; split <;> simp [abs_of_pos t.half_range.1]

theorem offset_le (i) : |t.offset i| ≤ 1 := (t.offset_abs i).trans_le t.half_range.2

abbrev node (i : t.Row) (c : t.stock.C) := (t.stock.cell c).withH (t.offset i)

theorem goodNode (i c) : GoodCell t.toEnv (t.node i c) :=
  (t.fits.cells c).withH t.valid (t.offset_le i)

/-- Target momentum shift (horizontal component; vertical target v). -/
def hop (i : t.Row) (k : Axis t.d) := if k = t.Haxis then 2*t.offset i else 0

def cen (i : t.Row) (c : t.stock.C) := (t.node i c).center

def span (c : t.stock.C) := (t.stock.cell c).width t.toEnv 0

@[simp] theorem cen_H (i c) : t.cen i c t.Haxis = t.offset i := by
  simp [cen, node, Cell.center, Haxis]

@[simp] theorem span_tag (c k) : t.span c (.inr k) = t.eps := by simp [span,Cell.width]

@[simp] theorem span_H (c) : t.span c t.Haxis = t.eps := t.span_tag ..

theorem cen_off (i j c) {k} (h : k ≠ t.Haxis) : t.cen i c k = t.cen j c k := by
  cases k with
  | inl => rfl
  | inr a =>
    have : a ≠ 0 := fun e => h (by rw [e])
    simp [cen,node,Cell.center,this]

theorem cen_tag (i c a) : |t.cen i c (.inr a)| ≤ t.d :=
  (t.goodNode i c).tag_bdd _

theorem cen_prev (i c k) : t.cen i c k = t.cen (t.prev i) c k + t.hop i k := by
  unfold hop; split
  · subst k; rw [cen_H,cen_H,t.offset_prev]; ring
  · rw [add_zero]; exact t.cen_off _ _ _ (by assumption)

theorem cen_bdd (i c k) : |t.cen i c k| ≤ 2*t.M :=
  (t.goodNode i c).slope_all t.valid ((t.goodNode i c).center_mem t.valid) k

theorem span_bdd (c k) : t.eps ≤ t.span c k ∧ t.span c k ≤ 1 :=
  (t.fits.cells c).width_range t.valid k

theorem site_rect (i c) :
    (t.site i c : Set _) = rect (t.cen i c) (t.span c) :=
  (t.goodNode i c).sector t.valid

/-- Smaller cores, for crossing and activation geometry. -/
def trimSite (i : t.Row) (c : t.stock.C) :=
  cellSector t.toEnv ((t.node i c).core t.guard) t.guard

theorem trim_le (i c) : t.trimSite i c ≤ t.site i c :=
  ((t.goodNode i c).solid t.valid).core_le t.valid ⟨t.valid.guard_pos.le,t.valid.guard_lt⟩
    ⟨t.valid.guard_pos.le,t.valid.guard_lt⟩

theorem trim_tag (i c p) (h : p ∈ (t.trimSite i c).cone) :
    CellCone t.toEnv (t.node i c) p t.guard := by
  have S := (t.goodNode i c).solid t.valid
  have hp := ((S.core t.valid.guard_lt).cone t.valid t.valid.guard_lt).mp h
  exact hp.of_core S t.valid t.valid.guard_pos.le le_rfl

theorem trim_rect (i c) :
    (t.trimSite i c : Set _) =
    rect (t.cen i c) (fun k => (1-t.guard)*t.span c k) := by
  unfold trimSite
  have s := ((t.goodNode i c).solid t.valid).core t.valid.guard_lt
  rw [s.sector t.valid t.valid.guard_lt]
  congr 1
  ext (_|a)
  · rfl
  · rw [span_tag]; rfl

theorem trim_mass (i c) :
    (1 - t.s^3) * (t.site i c).mass ≤ (t.trimSite i c).mass :=
  (t.goodNode i c).core_mass t.valid ⟨t.valid.guard_pos.le,le_rfl⟩ ⟨t.valid.guard_pos.le,le_rfl⟩

theorem v_pos : 0 < t.v := by (set_option backward.isDefEq.respectTransparency false in
                               let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                               have q3 := @RankCircuits.Cash.Proof.epsL ℝ q2 RankCircuits.Cash.Proof.eps
                               have q4 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB t.eps _ _ _ 1 1 q3) rfl
                               have q5 := And.right (And.right (And.right (Dial.geo t.toDial)))
                               have q6 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
                                 (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (And.right (And.right (And.right q5)))
                               have q7 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre t.eps 2 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                               have q8 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre t.eps 2 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q9 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ _ 1 _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q4) q8
                               have q10 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q9 (@RankCircuits.Cash.Proof.azl ℝ _ _)
                               have q15 := fun (q1 : ¬0 < Dial.v t.toDial) => have q11 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q10 (RankCircuits.Cash.Proof.negLT _ _ _ q1) :);
                                 have q12 := (RankCircuits.Cash.L.negD _ _ 5 q7 (RankCircuits.Cash.L.packD _ _ q11) :); have q13 := (RankCircuits.Cash.L.intersect _ 5 6 (@RankCircuits.Cash.L.packD ℝ _ _ _
                                 (@RankCircuits.Cash.Proof.hsq ℝ _ _ _ q4)) q12 :); (RankCircuits.Cash.L.Product.conflict _ _ _ q4 1 1 _ (RankCircuits.Cash.L.packD _ _ q6) (RankCircuits.Cash.L.packD _ _ q6) q13 rfl :)
                               exact Classical.byContradiction q15)

/-- Around the target shift. -/
def fuelSite (i : t.Row) : Sector (Axis t.d) :=
  .ofRect (fun k => t.hop i k / t.v)
    (fun _ => t.eps*t.margin / t.v)
    (fun _ => by (set_option backward.isDefEq.respectTransparency false in
                  let q2 := t.eps
                  let q3 := q2 * Env.margin t.toEnv
                  let q4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                  let q5 := q2 ^ 2
                  let q6 := RankCircuits.Cash.Proof.pre q5⁻¹ 1 RankCircuits.Cash.Proof.eps
                  let q7 := t.s
                  have q8 := RankCircuits.Cash.Proof.preL q7 _ _ _ 100 (@RankCircuits.Cash.Proof.epsL ℝ q4 q6)
                  have q9 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q2 _ _ _ 1 q8) (@Eq.refl Bool true)
                  let q11 := RankCircuits.Cash.Proof.pre q7 100 RankCircuits.Cash.Proof.eps
                  have q12 := And.right (And.right (And.right (Dial.geo t.toDial)))
                  have q13 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q2) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
                    (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (And.right (And.right (And.right q12)))
                  have q15 := @RankCircuits.Cash.Proof.epsL ℝ q4 RankCircuits.Cash.Proof.eps
                  have q16 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 50 50 q15) rfl
                  have q18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 25 25 q15) rfl
                  have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 24 1 q15) rfl
                  have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 12 12 q15) rfl
                  have q24 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 6 6 q15) rfl
                  have q26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 3 3 q15) rfl
                  have q28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 2 1 q15) rfl
                  have q30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 1 1 q15) rfl
                  have q31 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q7 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q7) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
                    (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (And.left (And.right (Dial.geo t.toDial)))
                  have q33 := fun (q29 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q7 2 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q30 1 1 _
                    (RankCircuits.Cash.L.packD _ _ q31) (RankCircuits.Cash.L.packD _ _ q31) q29 rfl
                  have q35 := fun (q27 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q7 3 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q28 _ 1 _
                    (RankCircuits.Cash.L.refute _ _ q33) (RankCircuits.Cash.L.packD _ _ q31) q27 rfl
                  have q37 := fun (q25 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q7 6 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q26 _ _ _
                    (RankCircuits.Cash.L.refute _ _ q35) (RankCircuits.Cash.L.refute _ _ q35) q25 rfl
                  have q39 := fun (q23 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q7 12 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q24 _ _ _
                    (RankCircuits.Cash.L.refute _ _ q37) (RankCircuits.Cash.L.refute _ _ q37) q23 rfl
                  have q41 := fun (q21 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q7 24 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q22 _ _ _
                    (RankCircuits.Cash.L.refute _ _ q39) (RankCircuits.Cash.L.refute _ _ q39) q21 rfl
                  have q43 := fun (q19 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q7 25 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q20 _ 1 _
                    (RankCircuits.Cash.L.refute _ _ q41) (RankCircuits.Cash.L.packD _ _ q31) q19 rfl
                  have q45 := fun (q17 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q7 50 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q18 _ _ _
                    (RankCircuits.Cash.L.refute _ _ q43) (RankCircuits.Cash.L.refute _ _ q43) q17 rfl
                  have q47 := fun (q14 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q11) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q16 _ _ _ (RankCircuits.Cash.L.refute _ _ q45)
                    (RankCircuits.Cash.L.refute _ _ q45) q14 rfl
                  have q48 := RankCircuits.Cash.Proof.preL q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q4 q11)
                  have q49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q48 rfl
                  have q51 := fun (q10 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 1 q11)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q49 1 _ _ (RankCircuits.Cash.L.packD _ _ q13)
                    (RankCircuits.Cash.L.refute _ _ q47) q10 (@Eq.refl Bool true)
                  have q53 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q4 q5)
                  have q59 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre q2 2 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q60 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 1 q15) rfl
                  have q61 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q2 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q2)) q60
                  have q62 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) (RankCircuits.Cash.Proof.normNeg _ _ _ q61 q59) (@RankCircuits.Cash.Proof.azl ℝ _ _)
                  have q66 := fun (q64 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 2 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q60 1 1 _
                    (RankCircuits.Cash.L.packD _ _ q13) (RankCircuits.Cash.L.packD _ _ q13) q64 rfl
                  have q67 := RankCircuits.Cash.L.negD _ _ _ q59 (RankCircuits.Cash.L.refute _ _ q66)
                  have q69 := fun (q58 : q5 ≤ 0) => have q63 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q62 q58 :); have q68 := (RankCircuits.Cash.L.intersect _ 5 2 (RankCircuits.Cash.L.packD _ _ q63) q67 :);
                    (RankCircuits.Cash.L.botD _ q68 :)
                  have q70 := fun (q52 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q6) 6) => have q57 := (fun (q54 : 0 < q5⁻¹) => have q55 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _
                    (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _))
                    (@RankCircuits.Cash.Proof.azr ℝ _ _)) q54 :); have q56 := (RankCircuits.Cash.L.intersect _ 1 _ (RankCircuits.Cash.L.packD _ _ q55) q52 :); (RankCircuits.Cash.L.botD _ q56 :) :);
                    (Or.elim (And.left (And.right q53)) q57 q69 :)
                  have q71 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q7 1 _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q7 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q7)) q30)
                    (@RankCircuits.Cash.Proof.normAtom ℝ q4 q7) q28
                  have q72 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q71 q26
                  have q73 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q72 q24
                  have q74 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q73 q22
                  have q75 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q74 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q7) q20
                  have q76 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q75 q18
                  have q77 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q76 q16
                  have q78 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) q77 q49
                  have q79 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q78 (@RankCircuits.Cash.Proof.normAtom ℝ _ _) q9
                  let q80 := RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q7 100 q6)
                  have q81 := @Eq.trans ℝ (q3 / q5) (q3 * q5⁻¹) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q80) (@RankCircuits.Cash.Rules.div_rule ℝ q4 q3 q5) q79
                  have q82 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q80 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q83 := @RankCircuits.Cash.Proof.normNeg ℝ _ (q3 / q5) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q80) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q80) q81 q82
                  have q84 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) q83 (@RankCircuits.Cash.Proof.azl ℝ _ _)
                  have q86 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q80 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                  have q89 := fun (q1 : ¬0 < q3 / Dial.v t.toDial) => have q85 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q84 (@RankCircuits.Cash.Proof.negLT ℝ _ _ _ q1) :);
                    have q87 := (RankCircuits.Cash.L.negD _ _ 5 q86 (RankCircuits.Cash.L.packD _ _ q85) :);
                    (RankCircuits.Cash.L.Product.conflict _ _ _ q9 _ _ 6 (RankCircuits.Cash.L.refute _ _ q51) (RankCircuits.Cash.L.refute _ _ q70) q87 rfl :)
                  exact Classical.byContradiction q89))

theorem fuel_cone {q} {i} (h : q ∈ (t.fuelSite i).cone) :
    0 ≤ q none / t.v ∧
    ∀ k, |q (some k) - q none / t.v * t.hop i k| ≤ q none / t.v * t.eps * t.margin / 2 := by
  obtain ⟨h,g⟩ := (Sector.cone_rect (Sector.coe_ofRect ..)).mp h
  refine ⟨div_nonneg h t.v_pos.le, fun k => ?_⟩
  convert g k using 1
  · congr 2; ring
  · ring
