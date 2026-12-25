-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.SF.Jets.MatrixKit
public import OAI.NumberTheory.ShaFiniteness.Arch.Control
public import OAI.NumberTheory.ShaFiniteness.Op.Inverse
public import OAI.NumberTheory.ShaFiniteness.Op.PortCoeff

/- Modified from ShaFiniteness.Arch.Frame; see also credits in ShaFiniteness. -/

@[expose] public section
noncomputable section

open OAI.NumberTheory.RankCircuits NSA Pas

namespace OAI.NumberTheory.ShaFiniteness.Arch
open Jets

variable {u : ParamV}

structure FrameV (D : ActDataV u) (d : ℕ) where
  point : D.S ⟶ᵢ fixed (u.Grid d)
  raw : Op D.S D.K Gate

variable {D : ActDataV u} {d : ℕ}

namespace FrameV

variable (F : FrameV D d) (g : u.Grid d → Gate)

structure Valid (c : ℝ) : Prop where
  nonneg : 0 ≤ c
  unit : IsUnit F.raw
  pure : F.raw.Pure
  int : F.raw.Integral
  bdd : F.raw.Bdd (D.n * std c)

def gates : D.S ⟶ᵢ fixed Gate := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → ParamV.Grid u d)) (fun ρ => (delta% (delta% ρ.1).2) → Gate) (fun ρ => g ∘ (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
  (fun ρ => (delta% ρ.2) → ParamV.Grid u d) (Arr D.S (fixed (ParamV.Grid u d))) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (delta% D.toSpectator.1)) (delta% F.1)) (Arr D.S (fixed Gate)) (by
                                     (set_option backward.isDefEq.respectTransparency false in
                                      have q20 := fun (q1 : ShelfModel.Stage) => have q18 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 D.S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                        (GermKit.U.standard Type) _ D.S _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed (ParamV.Grid u d)) _ (fun i =>
                                        ParamV.Grid u d) q4 (@Transfer.tr_std q1 Type (ParamV.Grid u d)) :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q16 := (fun (q7 : Reidx q1)
                                        (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → ParamV.Grid u d) (q9 : Rep q7.stage F.point q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i =>
                                        q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Gate) _ (fun i => Gate) q10
                                        (@Transfer.tr_std q7.stage Type Gate) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                        (GermKit.U.standard Type) _ D.S _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ParamV.Grid u d)
                                        (Arr D.S (fixed (ParamV.Grid u d))) _ F.point _ q8 q13 q9 :); have q15 := (@Transfer.Prog.fits q7.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ParamV.Grid u d)) (fun ρ => ρ.1.2 → Gate) (fun ρ =>
                                        g ∘ ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ParamV.Grid u d) (Arr D.S (fixed (ParamV.Grid u d))) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                        (GermKit.U.standard Type) Transfer.Prog.empty D.S) F.point) (Arr D.S (fixed Gate)) (fun i => ⟨⟨PUnit.unit, q2 (q7.run i)⟩, q8 i⟩) q14 q12 :); (Transfer.doneBase q7.stage _ q15 :) :);
                                        (Transfer.discharge _ _ (Arr D.S (fixed (ParamV.Grid u d))) _ _ q6 q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q18 :)
                                      exact Transfer.doneClose _ _ q20))

def bend : Op D.S D.K Gate := Op.control (F.gates g)

def test := F.bend g⁻¹ * F.raw * F.bend g

lemma bend_supported {s : Set Gate} (h : ∀ q, g q ∈ s) :
    (F.bend g).Supported s := by
  unfold bend gates
  rw [Op.supported_control_iff]
  (suffices q0 : ∀ (capture : Type) (capture_1 : capture → ParamV.Grid u d) (i : capture), (g ∘ capture_1) i ∈ s from (by
      set_option backward.isDefEq.respectTransparency false in
      let q10 := Arr D.S (fixed (ParamV.Grid u d))
      let q24 := Arr D.S (fixed Gate)
      let q27 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ParamV.Grid u d) q10 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty D.S) F.point
      have q32 := fun (q12 : ShelfModel.Stage) => have q30 := (fun (q13 : ShelfModel.Sample → Type) (q14 : Rep q12 D.S q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ q13
        (@Transfer.Prog.models_empty q12) q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed (ParamV.Grid u d)) _ (fun i => ParamV.Grid u d) q15 (@Transfer.tr_std q12 Type
        (ParamV.Grid u d)) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q16 :); have q29 := (fun (q18 : Reidx q12) (q19 : (i : ShelfModel.Sample) → q13 (q18.run i) → ParamV.Grid u d)
        (q20 : Rep q18.stage F.point q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q13 (q18.run i)) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx q14 q18) :);
        have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Gate) _ (fun i => Gate) q21 (@Transfer.tr_std q18.stage Type Gate) :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q22 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q13 (q18.run i)) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx q14 q18) :);
        have q26 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ParamV.Grid u d) q10 _ F.point _ q19 q25 q20 :); have q28 := (@Transfer.Prog.fits q18.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ParamV.Grid u d)) (fun ρ => ρ.1.2 → Gate)
        (fun ρ => g ∘ ρ.2) q27 q24 (fun i => ⟨⟨PUnit.unit, q13 (q18.run i)⟩, q19 i⟩) q26 q23 :); (Transfer.doneBase q18.stage _ q28 :) :); (Transfer.discharge _ _ q10 _ _ q17 q29 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 (Type 1) Type) q30 :)
      have q34 := Transfer.doneClose _ _ q32
      have q43 := fun (q1 : ShelfModel.Stage) => have q41 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 D.S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed (ParamV.Grid u d)) _ (fun i => ParamV.Grid u d) q4 (@Transfer.tr_std q1 Type (ParamV.Grid u d)) :);
        have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q40 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → ParamV.Grid u d) (q9 : Rep q7.stage F.point q8) =>
        have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q32) _ (@Transfer.Prog.models_push _ _ _ q10 _ F.point _ q8 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7)) q9) :);
        have q35 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Gate) q24 _ (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ParamV.Grid u d)) (fun ρ => ρ.1.2 → Gate) (fun ρ => g ∘ ρ.2) q27 q24 q34) _ (fun i =>
        g ∘ q8 i) q11 q33 :); have q36 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i : ρ.1.2), ρ.2 i ∈ s) _ _ q35 :); have q38 := (fun (q37 : ShelfModel.Sample) => q0 (q2 (q7.run q37)) (q8 q37) :); (Transfer.doneBase q7.stage _
        (Transfer.finish _ _ q36 q38) :) :); (Transfer.discharge _ _ q10 _ _ q6 q40 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q41 :)
      exact Transfer.doneClose _ _ q43); intro capture capture)
  exact fun _ => h _

lemma bend_unit : IsUnit (F.bend g) := Op.unit_control _

lemma bend_cost : (F.bend g).cost D.n = 0 := Op.cost_control ..

lemma bend_inverse : Ring.inverse (F.bend g) = F.bend g⁻¹ := by
  rw [bend, Op.inverse_control, bend]
  congr 1
  unfold gates
  (suffices q0 : ∀ (capture : Type), ∀ (x8 : capture → ParamV.Grid u d), @Eq (capture → Gate) (fun (i : capture) => @Inv.inv Gate DivisionMonoid.toDivInvOneMonoid.toInvOneClass.toInv ((g ∘ x8) i)) (g⁻¹ ∘ x8) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q5 := D.S
      let q7 := fixed (ParamV.Grid u d)
      let q13 := Arr q5 q7
      let q18 := fixed Gate
      let q24 := Arr q5 q18
      let q25 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ParamV.Grid u d) q13 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q5) F.point
      have q44 := fun (q26 : ShelfModel.Stage) => have q42 := (fun (q27 : ShelfModel.Sample → Type) (q28 : Rep q26 q5 q27) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ q27 (@Transfer.Prog.models_empty q26) q28 :);
        have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ (fun i => ParamV.Grid u d) q29 (@Transfer.tr_std q26 Type (ParamV.Grid u d)) :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q30 :);
        have q41 := (fun (q32 : Reidx q26) (q33 : (i : ShelfModel.Sample) → q27 (q32.run i) → ParamV.Grid u d) (q34 : Rep q32.stage F.point q33) => have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q27
        (q32.run i)) (@Transfer.Prog.models_empty q32.stage) (Rep.reidx q28 q32) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q18 _ (fun i => Gate) q35 (@Transfer.tr_std q32.stage Type Gate) :);
        have q37 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ (fun i => q27 (q32.run i)) (@Transfer.Prog.models_empty q32.stage)
        (Rep.reidx q28 q32) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ParamV.Grid u d) q13 _ F.point _ q33 q38 q34 :); have q40 := (@Transfer.Prog.fits q32.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ParamV.Grid u d))
        (fun ρ => ρ.1.2 → Gate) (fun ρ => g ∘ ρ.2) q25 q24 (fun i => ⟨⟨PUnit.unit, q27 (q32.run i)⟩, q33 i⟩) q39 q37 :); (Transfer.doneBase q32.stage _ q40 :) :); (Transfer.discharge _ _ q13 _ _ q31 q41 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 (Type 1) Type) q42 :)
      have q45 := Transfer.doneClose _ _ q44
      let q46 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ParamV.Grid u d)) (fun ρ => ρ.1.2 → Gate) (fun ρ => g ∘ ρ.2) q25 q24 q45
      have q55 := fun (q14 : ShelfModel.Stage) => have q53 := (fun (q15 : ShelfModel.Sample → Type) (q16 : Rep q14 q5 q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ q15 (@Transfer.Prog.models_empty q14) q16 :);
        have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q18 _ (fun i => Gate) q17 (@Transfer.tr_std q14 Type Gate) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q19 :); have q52 := (fun
        (q21 : Reidx q14) (q22 : (i : ShelfModel.Sample) → q15 (q21.run i) → Gate) (q23 : Rep q21.stage q46 q22) => have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q15 (q21.run i))
        (@Transfer.Prog.models_empty q21.stage) (Rep.reidx q16 q21) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q18 _ (fun i => Gate) q47 (@Transfer.tr_std q21.stage Type Gate) :);
        have q49 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Gate) q24 _ q46 _ q22 q47 q23 :); have q51 := (@Transfer.Prog.fits q21.stage
        ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Gate)) (fun ρ => ρ.1.2 → Gate) (fun ρ i => (ρ.2 i)⁻¹) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Gate) q24 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty q5) q46) q24 (fun i => ⟨⟨PUnit.unit, q15 (q21.run i)⟩, q22 i⟩) q50 q49 :); (Transfer.doneBase q21.stage _ q51 :) :); (Transfer.discharge _ _ q24 _ _ q20 q52 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14 (Type 1) Type) q53 :)
      have q77 := fun (q59 : ShelfModel.Stage) => have q75 := (fun (q60 : ShelfModel.Sample → Type) (q61 : Rep q59 q5 q60) => have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ q60 (@Transfer.Prog.models_empty q59) q61 :);
        have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ (fun i => ParamV.Grid u d) q62 (@Transfer.tr_std q59 Type (ParamV.Grid u d)) :); have q64 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q63 :);
        have q74 := (fun (q65 : Reidx q59) (q66 : (i : ShelfModel.Sample) → q60 (q65.run i) → ParamV.Grid u d) (q67 : Rep q65.stage F.point q66) => have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q60
        (q65.run i)) (@Transfer.Prog.models_empty q65.stage) (Rep.reidx q61 q65) :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q18 _ (fun i => Gate) q68 (@Transfer.tr_std q65.stage Type Gate) :);
        have q70 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q69 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ (fun i => q60 (q65.run i)) (@Transfer.Prog.models_empty q65.stage)
        (Rep.reidx q61 q65) :); have q72 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ParamV.Grid u d) q13 _ F.point _ q66 q71 q67 :); have q73 := (@Transfer.Prog.fits q65.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ParamV.Grid u d))
        (fun ρ => ρ.1.2 → Gate) (fun ρ => g⁻¹ ∘ ρ.2) q25 q24 (fun i => ⟨⟨PUnit.unit, q60 (q65.run i)⟩, q66 i⟩) q72 q70 :); (Transfer.doneBase q65.stage _ q73 :) :); (Transfer.discharge _ _ q13 _ _ q64 q74 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q59 (Type 1) Type) q75 :)
      have q85 := fun (q1 : ShelfModel.Stage) => have q83 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q5 q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ (fun i => ParamV.Grid u d) q6 (@Transfer.tr_std q1 Type (ParamV.Grid u d)) :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :);
        have q82 := (fun (q10 : Reidx q1) (q11 : (i : ShelfModel.Sample) → q2 (q10.run i) → ParamV.Grid u d) (q12 : Rep q10.stage F.point q11) => have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q10.run i))
        (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q3 q10) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Gate) q24 _ q46 _ (fun i => g ∘ q11 i) q56 (@Transfer.Prog.rep_read _ _ _ _ q25 q24 q45 _
        (@Transfer.Prog.models_push _ _ _ q13 _ F.point _ q11 (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q3 q10)) q12)) :); have q58 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q55) _ q57 :); have q78 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q77) _ (@Transfer.Prog.models_push _ _ _ q13 _ F.point _ q11 (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _
        (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q3 q10)) q12) :); have q80 := (fun (q79 : ShelfModel.Sample) => q0 (q2 (q10.run q79)) (q11 q79) :); have q81 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q58 q78) q80 :);
        (Transfer.doneBase q10.stage _ q81 :) :); (Transfer.discharge _ _ q13 _ _ q9 q82 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q83 :)
      exact Transfer.doneClose _ _ q85); intro capture capture); rfl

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

lemma test_supported {H : Subgroup Gate} {g : u.Grid d → Gate}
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

lemma eligible {H : Subgroup Gate} {g : u.Grid d → Gate}
    (hg : ∀ q, g q ∈ H) : Eligible D.n H (F.test g) where
  unit := ((F.bend_unit _).mul h.unit).mul (F.bend_unit g)
  rat := (h.test_good g).rat
  supp := h.test_supported hg
  inv_supp := (h.test_supported hg).inverse
  factor := ⟨_,_,_, F.bend_twoWay _, F.bend_twoWay _, h.good.rat, h.pure, h.unit, rfl⟩

end Valid

variable (J : ArchKitV D.arena) {j k : ℕˢ}

def readPoint {S : Obj.{0}} (p : HP S (HCoordV u d j)) : S ⟶ᵢ fixed (u.Grid d) :=
  Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Port (delta% (delta% ρ.1).2) (ParamV.Grid u d × Fin ((delta% ρ.2) ^ (u.dim + 1)) × Fin (delta% ρ.2))) (fun ρ => (delta% (delta% (delta% ρ.1).1).2) → ParamV.Grid u d) (fun ρ i =>
    (delta% ((delta% ρ.2).get i).1)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => Port (delta% (delta% ρ.1).2) (ParamV.Grid u d × Fin ((delta% ρ.2) ^ (u.dim + 1)) × Fin (delta% ρ.2))) (HP S (HCoordV u d j))
    (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) j) p) (Arr S (fixed (ParamV.Grid u d))) (by
      (set_option backward.isDefEq.respectTransparency false in
       let q8 := u.dim + 1
       have q9 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow q8 j
       have q36 := fun (q1 : ShelfModel.Stage) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed (ParamV.Grid u d)) _ (fun i => ParamV.Grid u d) (@Transfer.Prog.models_empty q1)
         (@Transfer.tr_std q1 Type (ParamV.Grid u d)) :); have q34 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q32 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 j q4) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ q4 (@Transfer.Prog.models_empty q1) q5 :);
         have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (j ^ q8 :) _ (fun i => q4 i ^ q8 :) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q9 _ q10) :); have q12 := (Transfer.Prog.rep_readType _
         (fun ρ => Fin ρ.2) _ _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin (j ^ q8) :) _ (fun i => Fin (q4 i ^ q8) :) (@Transfer.Prog.models_empty q1) q12 :);
         have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q10 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin j) _ (fun i => Fin (q4 i)) q13 q14 :);
         have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HPadV u.dim j) _ (fun i => Fin (q4 i ^ q8) × Fin
         (q4 i) :) q7 q16 :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HCoordV u d j) _ (fun i =>
         ParamV.Grid u d × Fin (q4 i ^ q8) × Fin (q4 i) :) q6 q18 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q19 :); have q30 := (fun (q21 : Reidx q1) (q22 : ((i : ShelfModel.Sample) → Port (q2 (q21.run i))
         (ParamV.Grid u d × Fin (q4 (q21.run i) ^ q8) × Fin (q4 (q21.run i))) :)) (q23 : Rep q21.stage p q22) => have q24 := (Transfer.Prog.models_push _ ((fun ρ => Port ρ.1.2 (ParamV.Grid u d × Fin
         (ρ.2 ^ q8) × Fin ρ.2) : ((_ : (_ : PUnit.{1}) × Type) × ℕ → Type)) :) (HP S (HCoordV u d j)) _ p _ q22 (@Transfer.Prog.models_push _ _ _ _ _ j _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ S _ _
         (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ S q2 q3 q21)) (@Rep.reidx q1 _ _ j q4 q5 q21)) q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q21.run i))
         (@Transfer.Prog.models_empty q21.stage) (Rep.reidx q3 q21) :); have q26 := (@Transfer.tr_std q21.stage Type (ParamV.Grid u d) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed
         (ParamV.Grid u d)) _ (fun i => ParamV.Grid u d) q25 q26 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q27 :); have q29 := (@Transfer.Prog.fits q21.stage
         ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Port ρ.1.2 (ParamV.Grid u d × Fin (ρ.2 ^ q8) × Fin ρ.2) :) (fun ρ => ρ.1.1.2 → ParamV.Grid u d) (fun ρ i => (ρ.2.get i).1) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ =>
         Port ρ.1.2 (ParamV.Grid u d × Fin (ρ.2 ^ q8) × Fin ρ.2)) (HP S (HCoordV u d j)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
         (GermKit.U.standard Type) Transfer.Prog.empty S) j) p :) (Arr S (fixed (ParamV.Grid u d))) (fun i => ⟨⟨⟨PUnit.unit, q2 (q21.run i)⟩, q4 (q21.run i)⟩, q22 i⟩) q24 q28 :); (Transfer.doneBase q21.stage _ q29 :) :);
         (Transfer.discharge _ _ (HP S (HCoordV u d j)) _ _ q20 q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q32 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q34 :)
       exact Transfer.doneClose _ _ q36))

def tor (p : HP D.S (HCoordV u d j)) (t : u.Γ) : FrameV D d where
  point := readPoint p
  raw := Op.inflate p (J.torOp d j t)

def formal (p : HP D.S (HCoordV u d j ×ᵢ HFin k)) (axis : Fin u.dim) : FrameV D d where
  point := readPoint (hpSub p hpFst)
  raw := Op.inflate p (J.formalOp d j k axis)

variable [NeZero d]

lemma inflate_twist (p : HP D.S (HCoordV u d j)) (hp : F.point = readPoint p) :
    Op.inflate p (twistV u d j g) = F.bend g := by
  rw [bend, gates, twistV, Op.inflate_control]
  congr 1
  (suffices q0 : ∀ (capture : Type) (capture_1 : capture → ParamV.Grid u d) {j : ℕ} (p : Port capture (ParamV.Grid u d × Fin (j ^ (u.dim + 1)) × Fin j)), (capture_1 = fun i => (p.get i).1) → (fun c => g c.1) ∘ p.get = g ∘ capture_1 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q5 := D.S
      let q7 := fixed (ParamV.Grid u d)
      let q13 := Arr q5 q7
      have q19 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow (u.dim + 1) j
      let q21 := j ^ (u.dim + 1)
      let q24 := HFin q21
      let q31 := HCoordV u d j
      let q37 := HP q5 q31
      have q70 := fun (q38 : ShelfModel.Stage) => have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ (fun i => ParamV.Grid u d) (@Transfer.Prog.models_empty q38) (@Transfer.tr_std q38 Type (ParamV.Grid u d)) :);
        have q68 := (fun (q39 : ShelfModel.Sample → Type) (q40 : Rep q38 q5 q39) => have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ q39 (@Transfer.Prog.models_empty q38) q40 :); have q66 := (fun
        (q41 : ShelfModel.Sample → ℕ) (q42 : Rep q38 j q41) => have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q21 _ (fun i => q41 i ^ (u.dim + 1) :) (@Transfer.Prog.models_empty q38)
        (@Transfer.Prog.rep_read q38 _ _ _ _ _ q19 _ (@Transfer.Prog.models_push q38 (PUnit.{1}) _ _ _ j _ q41 (@Transfer.Prog.models_empty q38) q42)) :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q45 :);
        have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q24 _ (fun i => Fin (q41 i ^ (u.dim + 1)) :) (@Transfer.Prog.models_empty q38) q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ q41
        (@Transfer.Prog.models_empty q38) q42 :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin j) _ (fun i => Fin (q41 i)) q47 q49 :);
        have q51 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPadV u.dim j) _ (fun i => Fin (q41 i ^ (u.dim + 1)) × Fin (q41 i) :) q44 q51 :);
        have q53 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q31 _ (fun i => ParamV.Grid u d × Fin (q41 i ^ (u.dim + 1)) × Fin (q41 i) :) q43 q53 :);
        have q55 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q54 :); have q65 := (fun (q56 : Reidx q38) (q57 : ((i : ShelfModel.Sample) → Port (q39 (q56.run i)) (ParamV.Grid u d × Fin (q41 (q56.run i) ^ (u.dim + 1)) × Fin
        (q41 (q56.run i))) :)) (q58 : Rep q56.stage p q57) => have q59 := (Transfer.Prog.models_push _ ((fun ρ => Port ρ.1.2 (ParamV.Grid u d × Fin (ρ.2 ^ (u.dim + 1)) × Fin ρ.2) : ((_ : (_ : PUnit.{1}) × Type) × ℕ → Type)) :) q37 _ p _ q57
        (@Transfer.Prog.models_push _ _ _ _ _ j _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q38 q4 _ q5 q39 q40 q56)) (@Rep.reidx q38 _ _ j q41 q42 q56)) q58 :);
        have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q39 (q56.run i)) (@Transfer.Prog.models_empty q56.stage) (Rep.reidx q40 q56) :); have q61 := (@Transfer.tr_std q56.stage Type (ParamV.Grid u d) :);
        have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ (fun i => ParamV.Grid u d) q60 q61 :); have q63 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q62 :); have q64 := (@Transfer.Prog.fits q56.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × Port ρ.1.2 (ParamV.Grid u d × Fin (ρ.2 ^ (u.dim + 1)) × Fin ρ.2) :) (fun ρ => ρ.1.1.2 → ParamV.Grid u d) (fun ρ i => (ρ.2.get i).1) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ)
        (fun ρ => Port ρ.1.2 (ParamV.Grid u d × Fin (ρ.2 ^ (u.dim + 1)) × Fin ρ.2)) q37 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q5) j) p :) q13
        (fun i => ⟨⟨⟨PUnit.unit, q39 (q56.run i)⟩, q41 (q56.run i)⟩, q57 i⟩) q59 q63 :); (Transfer.doneBase q56.stage _ q64 :) :); (Transfer.discharge _ _ q37 _ _ q55 q65 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q38 Type ℕ) q66 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q38 (Type 1) Type) q68 :)
      let q76 := fixed Gate
      have q77 := twistV._proof_1 u d j g
      let q78 := Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => ParamV.Grid u d × Fin (ρ.2 ^ (u.dim + 1)) × Fin ρ.2 → Gate) (fun ρ c => g c.1) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty j) (Arr q31 q76) q77
      have q114 := fun (q96 : ShelfModel.Stage) => have q112 := (fun (q97 : ShelfModel.Sample → Type) (q98 : Rep q96 q5 q97) => have q99 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ q97 (@Transfer.Prog.models_empty q96) q98 :);
        have q100 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ (fun i => ParamV.Grid u d) q99 (@Transfer.tr_std q96 Type (ParamV.Grid u d)) :); have q101 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q100 :);
        have q111 := (fun (q102 : Reidx q96) (q103 : (i : ShelfModel.Sample) → q97 (q102.run i) → ParamV.Grid u d) (q104 : Rep q102.stage F.point q103) => have q105 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q97
        (q102.run i)) (@Transfer.Prog.models_empty q102.stage) (Rep.reidx q98 q102) :); have q106 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q76 _ (fun i => Gate) q105 (@Transfer.tr_std q102.stage Type Gate) :);
        have q107 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q106 :); have q108 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ (fun i => q97 (q102.run i)) (@Transfer.Prog.models_empty q102.stage)
        (Rep.reidx q98 q102) :); have q109 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ParamV.Grid u d) q13 _ F.point _ q103 q108 q104 :); have q110 := (@Transfer.Prog.fits q102.stage
        ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ParamV.Grid u d)) (fun ρ => ρ.1.2 → Gate) (fun ρ => g ∘ ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ParamV.Grid u d) q13 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty q5) F.point) (Arr q5 q76) (fun i => ⟨⟨PUnit.unit, q97 (q102.run i)⟩, q103 i⟩) q109 q107 :); (Transfer.doneBase q102.stage _ q110 :) :); (Transfer.discharge _ _ q13 _ _ q101 q111 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q96 (Type 1) Type) q112 :)
      have q127 := fun (q1 : ShelfModel.Stage) => have q125 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q5 q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ (fun i => ParamV.Grid u d) q6 (@Transfer.tr_std q1 Type (ParamV.Grid u d)) :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :);
        have q124 := (fun (q10 : Reidx q1) (q11 : (i : ShelfModel.Sample) → q2 (q10.run i) → ParamV.Grid u d) (q12 : Rep q10.stage F.point q11) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q10.run i))
        (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q3 q10) :); have q17 := (@Transfer.tr_std q10.stage Type (ParamV.Grid u d) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ (fun i => ParamV.Grid u d)
        (@Transfer.Prog.models_empty q10.stage) q17 :); have q122 := (fun (q14 : ShelfModel.Sample → ℕ) (q15 : Rep q10.stage j q14) => have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ q14
        (@Transfer.Prog.models_empty q10.stage) q15 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q21 _ (fun i => q14 i ^ (u.dim + 1) :) (@Transfer.Prog.models_empty q10.stage)
        (Transfer.Prog.rep_read _ _ _ _ _ q19 _ q20) :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q22 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q24 _ (fun i => Fin (q14 i ^ (u.dim + 1)) :)
        (@Transfer.Prog.models_empty q10.stage) q23 :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q20 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin j) _ (fun i => Fin (q14 i)) q25 q26 :);
        have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPadV u.dim j) _ (fun i => Fin (q14 i ^ (u.dim + 1)) × Fin (q14 i) :) q18 q28 :);
        have q30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q29 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q31 _ (fun i => ParamV.Grid u d × Fin (q14 i ^ (u.dim + 1)) × Fin (q14 i) :) q16 q30 :);
        have q33 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q32 :); have q121 := (fun (q34 : Reidx q10.stage) (q35 : ((i : ShelfModel.Sample) → Port (q2 (q10.run (q34.run i))) (ParamV.Grid u d × Fin (q14
        (q34.run i) ^ (u.dim + 1)) × Fin (q14 (q34.run i))) :)) (q36 : Rep q34.stage p q35) => have q71 := (Transfer.Prog.models_push _ ((fun ρ => Port ρ.1.2 (ParamV.Grid u d × Fin
        (ρ.2 ^ (u.dim + 1)) × Fin ρ.2) : ((_ : (_ : PUnit.{1}) × Type) × ℕ → Type)) :) q37 _ p _ q35 (@Transfer.Prog.models_push _ _ _ _ _ j _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx _ q4 _ _ _ (Rep.reidx q3 q10) q34)) (@Rep.reidx _ _ _ j q14 q15 q34)) q36 :); have q72 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q70) _ q71 :); have q73 := (Transfer.tr_eq _ _ _ (readPoint p) _ _
        (Rep.reidx q12 q34) q72 :); have q120 := (fun (q74 : Reidx q34.stage) (q75 : ∀ (i : ShelfModel.Sample), q11 (q34.run (q74.run i)) = fun i_1 => ((q35 (q74.run i)).get i_1).1) => have q79 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q5 _ (fun i => q2 (q10.run (q34.run (q74.run i)))) (@Transfer.Prog.models_empty q74.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q10) q34) q74) :); have q80 := (@Transfer.tr_std q74.stage Type (ParamV.Grid u d) :);
        have q81 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ (fun i => ParamV.Grid u d) (@Transfer.Prog.models_empty q74.stage) q80 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ (fun i => q14
        (q34.run (q74.run i))) (@Transfer.Prog.models_empty q74.stage) (Rep.reidx (Rep.reidx q15 q34) q74) :); have q83 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q21 _ (fun i => q14 (q34.run (q74.run i)) ^ (u.dim + 1) :)
        (@Transfer.Prog.models_empty q74.stage) (Transfer.Prog.rep_read _ _ _ _ _ q19 _ q82) :); have q84 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q83 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q24 _
        (fun i => Fin (q14 (q34.run (q74.run i)) ^ (u.dim + 1)) :) (@Transfer.Prog.models_empty q74.stage) q84 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin j) _ (fun i => Fin (q14 (q34.run (q74.run i)))) q85
        (@Transfer.Prog.rep_readType _ _ _ _ _ q82) :); have q87 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q86 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPadV u.dim j) _ (fun i => Fin (q14 (q34.run
        (q74.run i)) ^ (u.dim + 1)) × Fin (q14 (q34.run (q74.run i))) :) q81 q87 :); have q89 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q88 :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q31 _ (fun i =>
        ParamV.Grid u d × Fin (q14 (q34.run (q74.run i)) ^ (u.dim + 1)) × Fin (q14 (q34.run (q74.run i))) :) q79 q89 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q76 _ (fun i => Gate) q90
        (@Transfer.tr_std q74.stage Type Gate) :); have q92 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q31 q76) _ q78 _ (fun i c => g c.1) q91 (@Transfer.Prog.rep_read _ _ _ _ _ _ q77 _ q82) :);
        have q93 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 q5 q31 p) _ (@Transfer.Prog.models_push _ _ _ q37 _ p _ _ q90 (@Rep.reidx _ q37 _ p q35 q36 q74)) :); have q94 := (@Transfer.Prog.models_push q74.stage
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) (Arr q5 q31) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q31 q76)
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q5) q31) q76) q78)
        (hpGet p) ((fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q10.run (q34.run (q74.run i)))⟩, ParamV.Grid u d × Fin (q14 (q34.run (q74.run i)) ^ (u.dim + 1)) × Fin (q14 (q34.run (q74.run i)))⟩, Gate⟩, fun c =>
        g c.1⟩ : (ShelfModel.Sample → (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.2 → ρ.2))) :) (fun i => (q35 (q74.run i)).get) q92 q93 :); have q95 := (Transfer.Prog.rep_read _ _ _ _ _ (@icomp._proof_1 q5 q31 q76 q78
        (hpGet p)) _ q94 :); have q115 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q114) _ (@Transfer.Prog.models_push _ _ _ q13 _ F.point _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _
        (@Transfer.Prog.models_empty q74.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q10) q34) q74)) (@Rep.reidx _ q13 _ F.point _ (Rep.reidx q12 q34) q74)) :); have q116 := (Transfer.tr_eq _ _ (icomp q78 (hpGet p)) _ _ _ q95 q115 :);
        have q118 := (fun (q117 : ShelfModel.Sample) => q0 _ _ _ (q75 q117) :); (Transfer.doneBase q74.stage _ (Transfer.finish _ _ q116 q118) :) :); (Transfer.dischargeProof _ _ _ hp _ q73 q120 :) :);
        (Transfer.discharge _ _ q37 _ _ q33 q121 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10.stage Type ℕ) q122 :) :); (Transfer.discharge _ _ q13 _ _ q9 q124 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q125 :)
      exact Transfer.doneClose _ _ q127); clear j inflate_twist p hp; intro capture capture j p hp)
  rw [hp]
  rfl

lemma tor_eq (p : HP D.S (HCoordV u d j)) (t : u.Γ) :
    Op.inflate p (J.torTest d j t g) = (tor J p t).test g := by
  rw [ArchKitV.torTest, Op.inflate_mul, Op.inflate_mul,
    inflate_twist (tor J p t) _ _ rfl, inflate_twist (tor J p t) _ _ rfl]
  rfl

lemma formal_eq (p : HP D.S (HCoordV u d j ×ᵢ HFin k)) (axis : Fin u.dim) :
    Op.inflate p (J.formalTest d j k axis g) = (formal J p axis).test g := by
  rw [ArchKitV.formalTest, Op.inflate_mul, Op.inflate_mul, ← Op.inflate_subport,
    ← Op.inflate_subport, inflate_twist (formal J p axis) _ _ rfl,
    inflate_twist (formal J p axis) _ _ rfl]
  rfl

end FrameV
end OAI.NumberTheory.ShaFiniteness.Arch
