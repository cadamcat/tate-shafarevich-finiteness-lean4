-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaFiniteness.Jets.MatrixKit
public import OAI.NumberTheory.ShaFiniteness.Arch.Control
public import OAI.NumberTheory.ShaFiniteness.Op.Inverse
public import OAI.NumberTheory.ShaFiniteness.Op.PortCoeff

@[expose] public section
noncomputable section

open OAI.NumberTheory.RankCircuits EC NSA Pas

namespace OAI.NumberTheory.ShaFiniteness.Arch
open Jets

variable {E : Geo} {u : Param}

structure Frame (D : ActData E u) (d : ℕ) where
  point : D.S ⟶ᵢ fixed (Grid d)
  raw : Op D.S D.K Gate

variable {D : ActData E u} {d : ℕ}

namespace Frame

variable (F : Frame D d) (g : Grid d → Gate)

structure Valid (c : ℝ) : Prop where
  nonneg : 0 ≤ c
  unit : IsUnit F.raw
  pure : F.raw.Pure
  int : F.raw.Integral
  bdd : F.raw.Bdd (D.n * std c)

def gates : D.S ⟶ᵢ fixed Gate := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → Grid d)) (fun ρ => (delta% (delta% ρ.1).2) → Gate) (fun ρ => g ∘ (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
  (delta% ρ.2) → Grid d) (Arr D.S (fixed (Grid d))) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (delta% D.toSpectator.1)) (delta% F.1)) (Arr D.S (fixed Gate)) (by
                                     (set_option backward.isDefEq.respectTransparency false in
                                      have q20 := fun (q1 : ShelfModel.Stage) => have q18 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 D.S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                        (GermKit.U.standard Type) _ D.S _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed (Grid d)) _ (fun i => Grid d) q4
                                        (@Transfer.tr_std q1 Type (Grid d)) :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q16 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2
                                        (q7.run i) → Grid d) (q9 : Rep q7.stage F.point q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q2 (q7.run i))
                                        (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Gate) _ (fun i => Gate) q10
                                        (@Transfer.tr_std q7.stage Type Gate) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                        (GermKit.U.standard Type) _ D.S _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Grid d) (Arr D.S (fixed
                                        (Grid d))) _ F.point _ q8 q13 q9 :); have q15 := (@Transfer.Prog.fits q7.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Grid d)) (fun ρ => ρ.1.2 → Gate) (fun ρ => g ∘ ρ.2) (Transfer.Prog.push
                                        ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Grid d) (Arr D.S (fixed (Grid d))) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty D.S) F.point) (Arr D.S
                                        (fixed Gate)) (fun i => ⟨⟨PUnit.unit, q2 (q7.run i)⟩, q8 i⟩) q14 q12 :); (Transfer.doneBase q7.stage _ q15 :) :); (Transfer.discharge _ _ (Arr D.S (fixed (Grid d))) _ _ q6 q16 :) :);
                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q18 :)
                                      exact Transfer.doneClose _ _ q20))

def bend : Op D.S D.K Gate := Op.control (F.gates g)

def test := F.bend g⁻¹ * F.raw * F.bend g

lemma bend_supported {s : Set Gate} (h : ∀ q, g q ∈ s) :
    (F.bend g).Supported s := by
  unfold bend gates
  rw [Op.supported_control_iff]
  (suffices q0 : ∀ (capture : Type) (capture_1 : capture → Grid d) (i : capture), (g ∘ capture_1) i ∈ s from (by
      set_option backward.isDefEq.respectTransparency false in
      let q10 := Arr D.S (fixed (Grid d))
      let q24 := Arr D.S (fixed Gate)
      let q27 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Grid d) q10 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty D.S) F.point
      have q32 := fun (q12 : ShelfModel.Stage) => have q30 := (fun (q13 : ShelfModel.Sample → Type) (q14 : Rep q12 D.S q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ q13
        (@Transfer.Prog.models_empty q12) q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed (Grid d)) _ (fun i => Grid d) q15 (@Transfer.tr_std q12 Type (Grid d)) :);
        have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q16 :); have q29 := (fun (q18 : Reidx q12) (q19 : (i : ShelfModel.Sample) → q13 (q18.run i) → Grid d) (q20 : Rep q18.stage F.point q19) =>
        have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q13 (q18.run i)) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx q14 q18) :); have q22 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) (GermKit.U.standard Type) _ (fixed Gate) _ (fun i => Gate) q21 (@Transfer.tr_std q18.stage Type Gate) :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q22 :); have q25 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q13 (q18.run i)) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx q14 q18) :); have q26 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.2 → Grid d) q10 _ F.point _ q19 q25 q20 :); have q28 := (@Transfer.Prog.fits q18.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Grid d)) (fun ρ => ρ.1.2 → Gate) (fun ρ => g ∘ ρ.2) q27 q24 (fun i => ⟨⟨PUnit.unit, q13
        (q18.run i)⟩, q19 i⟩) q26 q23 :); (Transfer.doneBase q18.stage _ q28 :) :); (Transfer.discharge _ _ q10 _ _ q17 q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 (Type 1) Type) q30 :)
      have q34 := Transfer.doneClose _ _ q32
      have q43 := fun (q1 : ShelfModel.Stage) => have q41 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 D.S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed (Grid d)) _ (fun i => Grid d) q4 (@Transfer.tr_std q1 Type (Grid d)) :);
        have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q40 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → Grid d) (q9 : Rep q7.stage F.point q8) =>
        have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q32) _ (@Transfer.Prog.models_push _ _ _ q10 _ F.point _ q8 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7)) q9) :);
        have q35 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Gate) q24 _ (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Grid d)) (fun ρ => ρ.1.2 → Gate) (fun ρ => g ∘ ρ.2) q27 q24 q34) _ (fun i => g ∘ q8 i) q11 q33 :);
        have q36 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i : ρ.1.2), ρ.2 i ∈ s) _ _ q35 :); have q38 := (fun (q37 : ShelfModel.Sample) => q0 (q2 (q7.run q37)) (q8 q37) :); (Transfer.doneBase q7.stage _
        (Transfer.finish _ _ q36 q38) :) :); (Transfer.discharge _ _ q10 _ _ q6 q40 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q41 :)
      exact Transfer.doneClose _ _ q43); intro capture capture)
  exact fun _ => h _

lemma bend_unit : IsUnit (F.bend g) := Op.unit_control _

lemma bend_cost : (F.bend g).cost D.n = 0 := Op.cost_control ..

lemma bend_inverse : Ring.inverse (F.bend g) = F.bend g⁻¹ := by
  rw [bend, Op.inverse_control, bend]
  congr 1
  unfold gates
  (suffices q0 : ∀ (capture : Type), ∀ (x9 : capture → Grid d), @Eq (capture → Gate) (fun (i : capture) => @Inv.inv Gate DivisionMonoid.toDivInvOneMonoid.toInvOneClass.toInv ((g ∘ x9) i)) (g⁻¹ ∘ x9) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q5 := D.S
      let q12 := Arr q5 (fixed (Grid d))
      let q17 := fixed Gate
      let q23 := Arr q5 q17
      let q24 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Grid d) q12 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q5) F.point
      have q43 := fun (q25 : ShelfModel.Stage) => have q41 := (fun (q26 : ShelfModel.Sample → Type) (q27 : Rep q25 q5 q26) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ q26 (@Transfer.Prog.models_empty q25) q27 :);
        have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed (Grid d)) _ (fun i => Grid d) q28 (@Transfer.tr_std q25 Type (Grid d)) :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q29 :);
        have q40 := (fun (q31 : Reidx q25) (q32 : (i : ShelfModel.Sample) → q26 (q31.run i) → Grid d) (q33 : Rep q31.stage F.point q32) => have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q26 (q31.run i))
        (@Transfer.Prog.models_empty q31.stage) (Rep.reidx q27 q31) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q17 _ (fun i => Gate) q34 (@Transfer.tr_std q31.stage Type Gate) :);
        have q36 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ (fun i => q26 (q31.run i)) (@Transfer.Prog.models_empty q31.stage)
        (Rep.reidx q27 q31) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Grid d) q12 _ F.point _ q32 q37 q33 :); have q39 := (@Transfer.Prog.fits q31.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Grid d)) (fun ρ =>
        ρ.1.2 → Gate) (fun ρ => g ∘ ρ.2) q24 q23 (fun i => ⟨⟨PUnit.unit, q26 (q31.run i)⟩, q32 i⟩) q38 q36 :); (Transfer.doneBase q31.stage _ q39 :) :); (Transfer.discharge _ _ q12 _ _ q30 q40 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25 (Type 1) Type) q41 :)
      have q44 := Transfer.doneClose _ _ q43
      let q45 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Grid d)) (fun ρ => ρ.1.2 → Gate) (fun ρ => g ∘ ρ.2) q24 q23 q44
      have q54 := fun (q13 : ShelfModel.Stage) => have q52 := (fun (q14 : ShelfModel.Sample → Type) (q15 : Rep q13 q5 q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ q14 (@Transfer.Prog.models_empty q13) q15 :);
        have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q17 _ (fun i => Gate) q16 (@Transfer.tr_std q13 Type Gate) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q18 :); have q51 := (fun
        (q20 : Reidx q13) (q21 : (i : ShelfModel.Sample) → q14 (q20.run i) → Gate) (q22 : Rep q20.stage q45 q21) => have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q14 (q20.run i))
        (@Transfer.Prog.models_empty q20.stage) (Rep.reidx q15 q20) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q17 _ (fun i => Gate) q46 (@Transfer.tr_std q20.stage Type Gate) :);
        have q48 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Gate) q23 _ q45 _ q21 q46 q22 :); have q50 := (@Transfer.Prog.fits q20.stage
        ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Gate)) (fun ρ => ρ.1.2 → Gate) (fun ρ i => (ρ.2 i)⁻¹) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Gate) q23 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty q5) q45) q23 (fun i => ⟨⟨PUnit.unit, q14 (q20.run i)⟩, q21 i⟩) q49 q48 :); (Transfer.doneBase q20.stage _ q50 :) :); (Transfer.discharge _ _ q23 _ _ q19 q51 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13 (Type 1) Type) q52 :)
      have q76 := fun (q58 : ShelfModel.Stage) => have q74 := (fun (q59 : ShelfModel.Sample → Type) (q60 : Rep q58 q5 q59) => have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ q59 (@Transfer.Prog.models_empty q58) q60 :);
        have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed (Grid d)) _ (fun i => Grid d) q61 (@Transfer.tr_std q58 Type (Grid d)) :); have q63 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q62 :);
        have q73 := (fun (q64 : Reidx q58) (q65 : (i : ShelfModel.Sample) → q59 (q64.run i) → Grid d) (q66 : Rep q64.stage F.point q65) => have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q59 (q64.run i))
        (@Transfer.Prog.models_empty q64.stage) (Rep.reidx q60 q64) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q17 _ (fun i => Gate) q67 (@Transfer.tr_std q64.stage Type Gate) :);
        have q69 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ (fun i => q59 (q64.run i)) (@Transfer.Prog.models_empty q64.stage)
        (Rep.reidx q60 q64) :); have q71 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Grid d) q12 _ F.point _ q65 q70 q66 :); have q72 := (@Transfer.Prog.fits q64.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Grid d)) (fun ρ =>
        ρ.1.2 → Gate) (fun ρ => g⁻¹ ∘ ρ.2) q24 q23 (fun i => ⟨⟨PUnit.unit, q59 (q64.run i)⟩, q65 i⟩) q71 q69 :); (Transfer.doneBase q64.stage _ q72 :) :); (Transfer.discharge _ _ q12 _ _ q63 q73 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q58 (Type 1) Type) q74 :)
      have q84 := fun (q1 : ShelfModel.Stage) => have q82 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q5 q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed (Grid d)) _ (fun i => Grid d) q6 (@Transfer.tr_std q1 Type (Grid d)) :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q81 := (fun
        (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q2 (q9.run i) → Grid d) (q11 : Rep q9.stage F.point q10) => have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q9.run i))
        (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Gate) q23 _ q45 _ (fun i => g ∘ q10 i) q55 (@Transfer.Prog.rep_read _ _ _ _ q24 q23 q44 _
        (@Transfer.Prog.models_push _ _ _ q12 _ F.point _ q10 (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9)) q11)) :); have q57 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q54) _ q56 :); have q77 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q76) _ (@Transfer.Prog.models_push _ _ _ q12 _ F.point _ q10 (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _
        (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9)) q11) :); have q79 := (fun (q78 : ShelfModel.Sample) => q0 (q2 (q9.run q78)) (q10 q78) :); have q80 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q57 q77) q79 :);
        (Transfer.doneBase q9.stage _ q80 :) :); (Transfer.discharge _ _ q12 _ _ q8 q81 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q82 :)
      exact Transfer.doneClose _ _ q84); intro capture capture); rfl

lemma bend_commute (p : IPred D.S) : Commute (F.bend g) (Op.mask p) :=
  Op.control_mask_commute _ _

lemma coeff_test (x y : D.S) (a : Hy Gate) :
    (F.test g).coeff x y a =
    F.raw.coeff x y ((F.gates g⁻¹ x)⁻¹ * (a * (F.gates g y)⁻¹)) := by
  rw [test,bend,bend,Op.coeff_mul_control,Op.coeff_control_mul]

lemma bend_good [NeZero d] : (F.bend g).Good D.n := by
  apply (Op.binary_control _).good
  exact ⟨_, Set.finite_range g, F.bend_supported g (Set.mem_range_self (f := g))⟩

lemma bend_twoWay [NeZero d] : TwoWay D.n (F.bend g) :=
  ⟨F.bend_unit g, (F.bend_good g).rat, by rw [bend_inverse]; exact (F.bend_good _).rat⟩

namespace Valid

variable {F} {c : ℝ} (h : F.Valid c)
include h

private lemma aux : F.raw.Good D.n ∧ F.raw.cost D.n ≤ c := by
  apply h.bdd.good h.pure.supp h.int _ h.nonneg
  rw [mul_comm, mul_div_cancel_right₀ _ (Op.cast_pos D.large).ne']
  exact HasSt.of_std _

lemma good : F.raw.Good D.n := h.aux.1

lemma cost : F.raw.cost D.n ≤ c := h.aux.2

lemma test_supported {H : Subgroup Gate} {g : Grid d → Gate}
    (hg : ∀ q, g q ∈ H) : (F.test g).Supported H := by
  have hi : (F.bend g⁻¹).Supported H := F.bend_supported _ fun q => H.inv_mem (hg q)
  exact (hi.mul_subgroup (h.pure.supported_subgroup H)).mul_subgroup (F.bend_supported _ hg)

variable [NeZero d]

lemma test_good : (F.test g).Good D.n :=
  ((F.bend_good _).mul h.good).mul (F.bend_good g)

lemma test_cost : (F.test g).cost D.n ≤ c := by
  refine (((F.bend_good _).mul h.good).cost_mul_le (F.bend_good g)).trans ?_
  rw [bend_cost, add_zero]
  refine ((F.bend_good _).cost_mul_le h.good).trans ?_
  rw [bend_cost, zero_add]
  exact h.cost

lemma eligible {H : Subgroup Gate} {g : Grid d → Gate}
    (hg : ∀ q, g q ∈ H) : Eligible D.n H (F.test g) where
  unit := ((F.bend_unit _).mul h.unit).mul (F.bend_unit g)
  rat := (h.test_good g).rat
  supp := h.test_supported hg
  inv_supp := (h.test_supported hg).inverse
  factor := ⟨_,_,_, F.bend_twoWay _, F.bend_twoWay _, h.good.rat, h.pure, h.unit, rfl⟩

end Valid

variable (J : ArchKit D.arena) {j k : ℕˢ}

def readPoint {S : Obj.{0}} (p : HP S (HCoord d j)) : S ⟶ᵢ fixed (Grid d) :=
  Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Port (delta% (delta% ρ.1).2) (Grid d × Fin (delta% ρ.2))) (fun ρ => (delta% (delta% (delta% ρ.1).1).2) → Grid d) (fun ρ i => (delta% ((delta% ρ.2).get i).1)) (Transfer.Prog.push
    ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => Port (delta% (delta% ρ.1).2) (Grid d × Fin (delta% ρ.2))) (HP S (HCoord d j)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty S) j) p) (Arr S (fixed (Grid d))) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q29 := fun (q1 : ShelfModel.Stage) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed (Grid d)) _ (fun i => Grid d) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type
         (Grid d)) :); have q27 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :);
         have q25 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 j q4) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ =>
         Fin ρ.2) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin j) _ (fun i => Fin (q4 i)) q7 q9 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q10 :);
         have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HCoord d j) _ (fun i => Grid d × Fin (q4 i)) q6 q11 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q12 :);
         have q23 := (fun (q14 : Reidx q1) (q15 : (i : ShelfModel.Sample) → Port (q2 (q14.run i)) (Grid d × Fin (q4 (q14.run i)))) (q16 : Rep q14.stage p q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type)
         (GermKit.U.standard Type) _ S _ (fun i => q2 (q14.run i)) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx q3 q14) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ (fun i => q4 (q14.run i)) q17
         (Rep.reidx q5 q14) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 (Grid d × Fin ρ.2)) (HP S (HCoord d j)) _ p _ q15 q18 q16 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
         (fixed (Grid d)) _ (fun i => Grid d) q17 (@Transfer.tr_std q14.stage Type (Grid d)) :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q20 :); have q22 := (@Transfer.Prog.fits q14.stage
         ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Port ρ.1.2 (Grid d × Fin ρ.2)) (fun ρ => ρ.1.1.2 → Grid d) (fun ρ i => (ρ.2.get i).1) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => Port ρ.1.2 (Grid d × Fin ρ.2)) (HP S
         (HCoord d j)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) j) p) (Arr S (fixed (Grid d))) (fun i =>
         ⟨⟨⟨PUnit.unit, q2 (q14.run i)⟩, q4 (q14.run i)⟩, q15 i⟩) q19 q21 :); (Transfer.doneBase q14.stage _ q22 :) :); (Transfer.discharge _ _ (HP S (HCoord d j)) _ _ q13 q23 :) :); (Transfer.dischargeFixed _ _ _ _ _
         (@Transfer.tr_std q1 Type ℕ) q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q27 :)
       exact Transfer.doneClose _ _ q29))

def tor (p : HP D.S (HCoord d j)) (t : u.Γ) : Frame D d where
  point := readPoint p
  raw := Op.inflate p (J.torOp d j t)

def formal (p : HP D.S (HCoord d j ×ᵢ HFin k)) : Frame D d where
  point := readPoint (hpSub p hpFst)
  raw := Op.inflate p (J.formalOp d j k)

variable [NeZero d]

lemma inflate_twist (p : HP D.S (HCoord d j)) (hp : F.point = readPoint p) :
    Op.inflate p (twist d j g) = F.bend g := by
  rw [bend, gates, twist, Op.inflate_control]
  congr 1
  (suffices q0 : ∀ (capture : Type) (capture_1 : capture → Grid d) {j : ℕ} (p : Port capture (Grid d × Fin j)), (capture_1 = fun i => (p.get i).1) → (fun c => g c.1) ∘ p.get = g ∘ capture_1 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q5 := D.S
      let q12 := Arr q5 (fixed (Grid d))
      let q21 := HCoord d j
      let q27 := HP q5 q21
      have q55 := fun (q28 : ShelfModel.Stage) => have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed (Grid d)) _ (fun i => Grid d) (@Transfer.Prog.models_empty q28) (@Transfer.tr_std q28 Type (Grid d)) :); have q53 := (fun
        (q29 : ShelfModel.Sample → Type) (q30 : Rep q28 q5 q29) => have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ q29 (@Transfer.Prog.models_empty q28) q30 :); have q51 := (fun (q31 : ShelfModel.Sample → ℕ)
        (q32 : Rep q28 j q31) => have q35 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ q31 (@Transfer.Prog.models_empty q28) q32 :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q35 :);
        have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin j) _ (fun i => Fin (q31 i)) q34 q36 :); have q38 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q37 :); have q39 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ q21 _ (fun i => Grid d × Fin (q31 i)) q33 q38 :); have q40 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q39 :); have q50 := (fun (q41 : Reidx q28) (q42 : (i : ShelfModel.Sample) → Port (q29
        (q41.run i)) (Grid d × Fin (q31 (q41.run i)))) (q43 : Rep q41.stage p q42) => have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q29 (q41.run i)) (@Transfer.Prog.models_empty q41.stage)
        (Rep.reidx q30 q41) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ (fun i => q31 (q41.run i)) q44 (Rep.reidx q32 q41) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2
        (Grid d × Fin ρ.2)) q27 _ p _ q42 q45 q43 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed (Grid d)) _ (fun i => Grid d) q44 (@Transfer.tr_std q41.stage Type (Grid d)) :);
        have q48 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q47 :); have q49 := (@Transfer.Prog.fits q41.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Port ρ.1.2 (Grid d × Fin ρ.2)) (fun ρ => ρ.1.1.2 → Grid d) (fun ρ i =>
        (ρ.2.get i).1) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => Port ρ.1.2 (Grid d × Fin ρ.2)) q27 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty q5) j) p) q12 (fun i => ⟨⟨⟨PUnit.unit, q29 (q41.run i)⟩, q31 (q41.run i)⟩, q42 i⟩) q46 q48 :); (Transfer.doneBase q41.stage _ q49 :) :); (Transfer.discharge _ _ q27 _ _ q40 q50 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q28 Type ℕ) q51 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q28 (Type 1) Type) q53 :)
      let q63 := fixed Gate
      have q64 := twist._proof_1 d j g
      let q65 := Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => Grid d × Fin ρ.2 → Gate) (fun ρ c => g c.1) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty j) (Arr q21 q63) q64
      have q94 := fun (q76 : ShelfModel.Stage) => have q92 := (fun (q77 : ShelfModel.Sample → Type) (q78 : Rep q76 q5 q77) => have q79 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ q77 (@Transfer.Prog.models_empty q76) q78 :);
        have q80 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed (Grid d)) _ (fun i => Grid d) q79 (@Transfer.tr_std q76 Type (Grid d)) :); have q81 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q80 :);
        have q91 := (fun (q82 : Reidx q76) (q83 : (i : ShelfModel.Sample) → q77 (q82.run i) → Grid d) (q84 : Rep q82.stage F.point q83) => have q85 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q77 (q82.run i))
        (@Transfer.Prog.models_empty q82.stage) (Rep.reidx q78 q82) :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q63 _ (fun i => Gate) q85 (@Transfer.tr_std q82.stage Type Gate) :);
        have q87 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q86 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ (fun i => q77 (q82.run i)) (@Transfer.Prog.models_empty q82.stage)
        (Rep.reidx q78 q82) :); have q89 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Grid d) q12 _ F.point _ q83 q88 q84 :); have q90 := (@Transfer.Prog.fits q82.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Grid d)) (fun ρ =>
        ρ.1.2 → Gate) (fun ρ => g ∘ ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Grid d) q12 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q5) F.point) (Arr q5 q63) (fun i => ⟨⟨PUnit.unit, q77
        (q82.run i)⟩, q83 i⟩) q89 q87 :); (Transfer.doneBase q82.stage _ q90 :) :); (Transfer.discharge _ _ q12 _ _ q81 q91 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q76 (Type 1) Type) q92 :)
      have q107 := fun (q1 : ShelfModel.Stage) => have q105 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q5 q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed (Grid d)) _ (fun i => Grid d) q6 (@Transfer.tr_std q1 Type (Grid d)) :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :);
        have q104 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q2 (q9.run i) → Grid d) (q11 : Rep q9.stage F.point q10) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q9.run i))
        (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed (Grid d)) _ (fun i => Grid d) (@Transfer.Prog.models_empty q9.stage) (@Transfer.tr_std q9.stage Type
        (Grid d)) :); have q102 := (fun (q13 : ShelfModel.Sample → ℕ) (q14 : Rep q9.stage j q13) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ q13 (@Transfer.Prog.models_empty q9.stage) q14 :);
        have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin j) _ (fun i => Fin (q13 i)) q16 q18 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q19 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q21 _ (fun i => Grid d × Fin (q13 i)) q15 q20 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q22 :);
        have q101 := (fun (q24 : Reidx q9.stage) (q25 : (i : ShelfModel.Sample) → Port (q2 (q9.run (q24.run i))) (Grid d × Fin (q13 (q24.run i)))) (q26 : Rep q24.stage p q25) => have q56 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q5 _ (fun i => q2 (q9.run (q24.run i))) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx (Rep.reidx q3 q9) q24) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ (fun i => q13 (q24.run i)) q56
        (Rep.reidx q14 q24) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 (Grid d × Fin ρ.2)) q27 _ p _ q25 q57 q26 :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q55) _ q58 :);
        have q60 := (Transfer.tr_eq _ _ _ (readPoint p) _ _ (Rep.reidx q11 q24) q59 :); have q100 := (fun (q61 : Reidx q24.stage) (q62 : ∀ (i : ShelfModel.Sample), q10 (q24.run (q61.run i)) = fun i_1 => ((q25 (q61.run i)).get i_1).1) =>
        have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q9.run (q24.run (q61.run i)))) (@Transfer.Prog.models_empty q61.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q24) q61) :);
        have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed (Grid d)) _ (fun i => Grid d) (@Transfer.Prog.models_empty q61.stage) (@Transfer.tr_std q61.stage Type (Grid d)) :); have q68 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ (HFin j) _ (fun i => Fin (q13 (q24.run (q61.run i)))) q67 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ j _ _ (@Transfer.Prog.models_empty q61.stage)
        (@Rep.reidx _ _ _ j _ (Rep.reidx q14 q24) q61))) :); have q69 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q21 _ (fun i => Grid d × Fin (q13
        (q24.run (q61.run i)))) q66 q69 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q63 _ (fun i => Gate) q70 (@Transfer.tr_std q61.stage Type Gate) :); have q72 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2)
        (Arr q21 q63) _ q65 _ (fun i c => g c.1) q71 (@Transfer.Prog.rep_read _ _ _ _ _ _ q64 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ j _ _ (@Transfer.Prog.models_empty q61.stage) (@Rep.reidx _ _ _ j _
        (Rep.reidx q14 q24) q61))) :); have q73 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 q5 q21 p) _ (@Transfer.Prog.models_push _ _ _ q27 _ p _ _ q70 (@Rep.reidx _ q27 _ p q25 q26 q61)) :);
        have q74 := (@Transfer.Prog.models_push q61.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) (Arr q5 q21) (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q21 q63) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q5) q21) q63) q65) (hpGet p) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q9.run (q24.run (q61.run i)))⟩, Grid d × Fin (q13 (q24.run (q61.run i)))⟩, Gate⟩, fun c => g c.1⟩)
        (fun i => (q25 (q61.run i)).get) q72 q73 :); have q75 := (Transfer.Prog.rep_read _ _ _ _ _ (@icomp._proof_1 q5 q21 q63 q65 (hpGet p)) _ q74 :); have q95 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q94) _
        (@Transfer.Prog.models_push _ _ _ q12 _ F.point _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q61.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q24) q61)) (@Rep.reidx _ q12 _ F.point _
        (Rep.reidx q11 q24) q61)) :); have q96 := (Transfer.tr_eq _ _ (icomp q65 (hpGet p)) _ _ _ q75 q95 :); have q98 := (fun (q97 : ShelfModel.Sample) => q0 _ _ _ (q62 q97) :); (Transfer.doneBase q61.stage _
        (Transfer.finish _ _ q96 q98) :) :); (Transfer.dischargeProof _ _ _ hp _ q60 q100 :) :); (Transfer.discharge _ _ q27 _ _ q23 q101 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9.stage Type ℕ) q102 :) :);
        (Transfer.discharge _ _ q12 _ _ q8 q104 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q105 :)
      exact Transfer.doneClose _ _ q107); clear j inflate_twist p hp; intro capture capture j p hp)
  rw [hp]
  rfl

lemma tor_eq (p : HP D.S (HCoord d j)) (t : u.Γ) :
    Op.inflate p (J.torTest d j t g) = (tor J p t).test g := by
  rw [ArchKit.torTest, Op.inflate_mul, Op.inflate_mul,
    inflate_twist (tor J p t) _ _ rfl, inflate_twist (tor J p t) _ _ rfl]
  rfl

lemma formal_eq (p : HP D.S (HCoord d j ×ᵢ HFin k)) :
    Op.inflate p (J.formalTest d j k g) = (formal J p).test g := by
  rw [ArchKit.formalTest, Op.inflate_mul, Op.inflate_mul, ← Op.inflate_subport,
    ← Op.inflate_subport, inflate_twist (formal J p) _ _ rfl,
    inflate_twist (formal J p) _ _ rfl]
  rfl

end Frame
end OAI.NumberTheory.ShaFiniteness.Arch
