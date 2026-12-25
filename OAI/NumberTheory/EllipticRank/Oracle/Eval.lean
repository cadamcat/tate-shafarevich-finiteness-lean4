-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Oracle.Realize
public import OAI.NumberTheory.RankCircuits.Grid.Array

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Growth

namespace Oracle
variable {full : Prop} (ω : Observer full)

/-! The master oracle evaluates linearly. -/

@[simp] theorem Observer.eval_const (x : ℝˢ) : ω.eval (iconst _ x) = x := by
  obtain ⟨σ,h,e⟩ := (ω.normal.and (ω.see (iconst _ x))).exists
  rw [e]
  (suffices q0 : ∀ (σ : Form), (Supports σ fun x => True) → ∀ (x : ℝ), (DFunLike.coe σ fun x_1 => x) = x from (by
      set_option backward.isDefEq.respectTransparency false in
      have q25 := fun (q1 : ShelfModel.Stage) => have q23 := (fun (q2 : ShelfModel.Sample → Form) (q3 : Rep q1 σ q2) => have q21 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), Supports (q2 (q4.run i)) fun x => True) =>
        have q8 := (Transfer.Prog.models_push _ (fun ρ => Form) (fixed Form) _ σ _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q4.stage) (@Transfer.tr_std q4.stage Type World) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _
        (fun i => ℝ) q9 (@Transfer.tr_std q4.stage Type ℝ) :); have q19 := (fun (q6 : ShelfModel.Sample → ℝ) (q7 : Rep q4.stage x q6) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) (fixed ℝ) _ x _ q6 q10 q7 :);
        have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@iconst._proof_1 (fixed ℝ) Worlds x) _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => World → ℝ) Read _ (iconst Worlds x) _ (fun i x => q6 i) q8 q12 :);
        have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (applyForm._proof_1 σ (iconst Worlds x)) _ q13 :); have q15 := (Transfer.tr_eq _ _ (applyForm σ (iconst Worlds x)) _ _ _ q14 q7 :); have q17 := (fun (q16 : ShelfModel.Sample) => q0 _
        (q5 q16) (q6 q16) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q15 q17) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage Type ℝ) q19 :) :); (Transfer.dischargeProof _ _ _ h _
        (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ σ _ q2 (@Transfer.Prog.models_empty q1) q3)) q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Form) q23 :)
      exact Transfer.doneClose _ _ q25); clear x σ h e; intro σ h x)
  exact h.const x

@[simp] theorem Observer.eval_add (f g : Read) : ω.eval (f + g) = ω.eval f + ω.eval g := by
  obtain ⟨σ,h,a,b⟩ := ((ω.see (f+g)).and ((ω.see f).and (ω.see g))).exists
  rw [h,a,b]
  (suffices q0 : ∀ (σ : Form) (f g : World → ℝ), DFunLike.coe σ (f + g) = DFunLike.coe σ f + DFunLike.coe σ g from (by
      set_option backward.isDefEq.respectTransparency false in
      have q12 := @instAddElArrFixed._proof_1 Worlds ℝ Real.instAdd f g
      have q16 := @instAddHy._proof_1 ℝ Real.instAdd (applyForm σ f) (applyForm σ g)
      have q29 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type World) :);
        have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q4 (@Transfer.tr_std q1 Type ℝ) :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :);
        have q27 := (fun (q2 : ShelfModel.Sample → Form) (q3 : Rep q1 σ q2) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Form) (fixed Form) _ σ _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q26 := (fun
        (q7 : ShelfModel.Sample → World → ℝ) (q8 : Rep q1 f q7) => have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (applyForm._proof_1 σ f) _ (@Transfer.Prog.models_push q1 _ _ _ _ f _ q7 q11 q8) :); have q18 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) (fixed ℝ) _ (applyForm σ f) _ (fun i => DFunLike.coe (q2 i) (q7 i)) (@Transfer.Prog.models_empty q1) q17 :); have q25 := (fun (q9 : ShelfModel.Sample → World → ℝ) (q10 : Rep q1 g q9) =>
        have q13 := (Transfer.Prog.rep_read _ _ _ _ _ q12 _ (@Transfer.Prog.models_push q1 _ _ _ _ g _ q9 (@Transfer.Prog.models_push q1 _ _ _ _ f _ q7 q4 q8) q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => World → ℝ) Read _
        (f + g) _ (fun i => q7 i + q9 i) q11 q13 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (applyForm._proof_1 σ (f + g)) _ q14 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (applyForm._proof_1 σ g) _
        (@Transfer.Prog.models_push q1 _ _ _ _ g _ q9 q11 q10) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (applyForm σ g) _ (fun i => DFunLike.coe (q2 i) (q9 i)) q18 q19 :); have q21 := (Transfer.tr_eq _ _
        (applyForm σ (f + g)) _ _ _ q15 (Transfer.Prog.rep_read _ _ _ _ _ q16 _ q20) :); have q23 := (fun (q22 : ShelfModel.Sample) => q0 (q2 q22) (q7 q22) (q9 q22) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q21 q23) :) :);
        (Transfer.dischargeFixed _ _ Read _ _ q6 q25 :) :); (Transfer.dischargeFixed _ _ Read _ _ q6 q26 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Form) q27 :)
      exact Transfer.doneClose _ _ q29); clear f g σ h a b; intro σ f g)
  exact σ.map_add _ _

@[simp] theorem Observer.eval_smul (x : ℝˢ) (f : Read) : ω.eval (x • f) = x * ω.eval f := by
  obtain ⟨σ,h,e⟩ := ((ω.see (x • f)).and (ω.see f)).exists
  rw [h,e]
  (suffices q0 : ∀ (σ : Form) (x : ℝ) (f : World → ℝ), DFunLike.coe σ (x • f) = x * DFunLike.coe σ f from (by
      set_option backward.isDefEq.respectTransparency false in
      have q12 := @instSMulHyElArrFixed._proof_1 Worlds ℝ ℝ instSMulOfMul x f
      have q16 := @instMulHy._proof_1 ℝ Real.instMul x (applyForm σ f)
      have q29 := fun (q1 : ShelfModel.Stage) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type World) :);
        have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q6 (@Transfer.tr_std q1 Type ℝ) :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :);
        have q27 := (fun (q2 : ShelfModel.Sample → Form) (q3 : Rep q1 σ q2) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Form) (fixed Form) _ σ _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q25 := (fun
        (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 x q4) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q24 := (fun (q9 : ShelfModel.Sample → World → ℝ)
        (q10 : Rep q1 f q9) => have q13 := (Transfer.Prog.rep_read _ _ _ _ _ q12 _ (@Transfer.Prog.models_push q1 _ _ _ _ f _ q9 (@Transfer.Prog.models_push q1 _ _ _ _ x _ q4 q6 q5) q10) :); have q14 := (Transfer.Prog.models_push _
        (fun ρ => World → ℝ) Read _ (x • f) _ (fun i => q4 i • q9 i) q11 q13 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (applyForm._proof_1 σ (x • f)) _ q14 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (applyForm._proof_1 σ f) _
        (@Transfer.Prog.models_push q1 _ _ _ _ f _ q9 q11 q10) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (applyForm σ f) _ (fun i => DFunLike.coe (q2 i) (q9 i)) q17 q18 :); have q20 := (Transfer.tr_eq _ _
        (applyForm σ (x • f)) _ _ _ q15 (Transfer.Prog.rep_read _ _ _ _ _ q16 _ q19) :); have q22 := (fun (q21 : ShelfModel.Sample) => q0 (q2 q21) (q4 q21) (q9 q21) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q20 q22) :) :);
        (Transfer.dischargeFixed _ _ Read _ _ q8 q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Form) q27 :)
      exact Transfer.doneClose _ _ q29); clear x f σ h e; intro σ x f)
  exact σ.map_smul _ _

def Observer.functional : Read →ₗ[ℝˢ] ℝˢ where
  toFun := ω.eval
  map_add' := ω.eval_add
  map_smul' := ω.eval_smul

@[simp] theorem Observer.functional_apply (f : Read) : ω.functional f = ω.eval f := rfl

@[simp] theorem Observer.eval_zero : ω.eval 0 = 0 := ω.functional.map_zero
@[simp] theorem Observer.eval_neg (f : Read) : ω.eval (-f) = -ω.eval f := map_neg ω.functional f
@[simp] theorem Observer.eval_sub (f g : Read) : ω.eval (f-g) = ω.eval f - ω.eval g := map_sub ω.functional f g

/-! ### Positivity -/

def Bounded (f : Read) := ∃ b, ∀ w, |f w| ≤ b

theorem bounded_const (x : ℝˢ) : Bounded (iconst _ x) :=
  ⟨|x|, fun _ => by simp⟩

variable {f g : Read}

theorem Bounded.neg (hf : Bounded f) : Bounded (-f) :=
  hf.imp fun _ h w => by rw [Arr.neg_apply,abs_neg]; exact h w

theorem Bounded.add (hf : Bounded f) (hg : Bounded g) : Bounded (f+g) :=
  let ⟨a,ha⟩ := hf
  let ⟨b,hb⟩ := hg
  ⟨a+b,fun w => by
    rw [Arr.add_apply]
    exact (abs_add_le ..).trans (add_le_add (ha w) (hb w))⟩

theorem Bounded.sub (hf : Bounded f) (hg : Bounded g) : Bounded (f-g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

theorem Bounded.smul (hf : Bounded f) (x : ℝˢ) : Bounded (x • f) :=
  let ⟨a,ha⟩ := hf
  ⟨|x| * a,fun w => by
    rw [Arr.smul_apply,abs_mul]
    exact mul_le_mul_of_nonneg_left (ha w) (abs_nonneg _)⟩

theorem Observer.eval_nonneg (hf : Bounded f) (h : ∀ w, 0 ≤ f w) : 0 ≤ ω.eval f := by
  obtain ⟨σ,n,e⟩ := (ω.normal.and (ω.see f)).exists
  rw [e]
  (suffices q0 : ∀ (x9 : Form), (Supports x9 fun x => True) → ∀ {x11 : World → ℝ}, (@Exists ℝ (fun (b : ℝ) => ∀ (w : World), @LE.le ℝ _ (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _
     (x11 w)) b)) → (∀ (w : World), 0 ≤ x11 w) → 0 ≤ DFunLike.coe x9 x11 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q7 := fixed ℝ
      have q78 := fun (q1 : ShelfModel.Stage) => have q76 := (fun (q2 : ShelfModel.Sample → Form) (q3 : Rep q1 σ q2) => have q74 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), Supports (q2 (q4.run i)) fun x => True) =>
        have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q4.stage) (@Transfer.tr_std q4.stage Type World) :); have q8 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ q7 _ (fun i => ℝ) q6 (@Transfer.tr_std q4.stage Type ℝ) :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :); have q73 := (fun
        (q10 : ShelfModel.Sample → World → ℝ) (q11 : Rep q4.stage f q10) => have q41 := (fun (q12 : Obj.El q7) (q13 : Reidx q4.stage) (q14 : ShelfModel.Sample → ℝ) (q15 : Rep q13.stage q12 q14) => have q39 := (fun (q16 : Obj.El Worlds)
        (q17 : Reidx q13.stage) (q18 : ShelfModel.Sample → World) (q19 : Rep q17.stage q16 q18) => have q20 := (@internal_abs ℝ Real.linearOrder Real.instAddGroup (ieval f q16) :); have q28 := (fun (q21 : ShelfModel.Stage) =>
        have q26 := (fun (q22 : ShelfModel.Sample → ℝ) (q23 : Rep q21 (ieval f q16) q22) => have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ (ieval f q16) _ q22 (@Transfer.Prog.models_empty q21) q23 :);
        have q25 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ q7 _ q24 (@Transfer.tr_std q21 Type ℝ) :); (Transfer.doneBase q21 _ q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q21 Type ℝ) q26 :) :);
        have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q17.stage) (@Transfer.tr_std q17.stage Type World) :);
        have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q7 _ (fun i => ℝ) q29 (@Transfer.tr_std q17.stage Type ℝ) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr Worlds q7) _ f _
        (fun i => q10 (q13.run (q17.run i))) q30 (Rep.reidx (Rep.reidx q11 q13) q17) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Worlds _ q16 _ q18 q31 q19 :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 Worlds q7 f q16) _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ (ieval f q16) _ (fun i => q10 (q13.run (q17.run i)) (q18 i)) (@Transfer.Prog.models_empty q17.stage) q33 :);
        have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q28) _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ (|ieval f q16|) _ (fun i => |q10 (q13.run (q17.run i)) (q18 i)|)
        (@Transfer.Prog.models_empty q17.stage) (Transfer.rep_rewrite _ _ _ q20 _ _ q35) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ q12 _ (fun i => q14 (q17.run i)) q36 (Rep.reidx q15 q17) :);
        (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q37 :) :); (@Transfer.tr_all q13.stage Worlds (fun i => World) (fun w => |ieval f w| ≤ q12) (fun i w => |q10 (q13.run i) w| ≤ q14 i)
        (@Transfer.tr_std q13.stage Type World) q39 :) :); have q42 := (Transfer.tr_ex _ _ (fun b => ∀ (w : Obj.El Worlds), |ieval f w| ≤ b) (fun i b => ∀ (w : World), |q10 i w| ≤ b) (@Transfer.tr_std q4.stage Type ℝ) q41 :);
        have q72 := (fun (q43 : Reidx q4.stage) (q44 : ∀ (i : ShelfModel.Sample), ∃ b, ∀ (w : World), |q10 (q43.run i) w| ≤ b) => have q57 := (fun (q45 : Obj.El Worlds) (q46 : Reidx q43.stage) (q47 : ShelfModel.Sample → World)
        (q48 : Rep q46.stage q45 q47) => have q49 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q46.stage) (@Transfer.tr_std q46.stage ℝ 0) :); have q50 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q46.stage) (@Transfer.tr_std q46.stage Type World) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q7 _ (fun i => ℝ) q50 (@Transfer.tr_std q46.stage Type ℝ) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr Worlds q7) _ f _ (fun i => q10 (q43.run (q46.run i))) q51 (Rep.reidx
        (Rep.reidx q11 q43) q46) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Worlds _ q45 _ q47 q52 q48 :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Worlds q7 f q45) _ q53 :);
        have q55 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ (ieval f q45) _ (fun i => q10 (q43.run (q46.run i)) (q47 i)) q49 q54 :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q55 :) :);
        have q58 := (@Transfer.tr_all q43.stage Worlds (fun i => World) (fun w => 0 ≤ ieval f w) (fun i w => 0 ≤ q10 (q43.run i) w) (@Transfer.tr_std q43.stage Type World) q57 :); have q71 := (fun (q59 : Reidx q43.stage)
        (q60 : ∀ (i : ShelfModel.Sample) (w : World), 0 ≤ q10 (q43.run (q59.run i)) w) => have q61 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q59.stage)
        (@Transfer.tr_std q59.stage ℝ 0) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Form) (fixed Form) _ σ _ (fun i => q2 (q4.run (q43.run (q59.run i)))) (@Transfer.Prog.models_empty q59.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q4) q43) q59) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => World → ℝ) Read _ f _ (fun i => q10 (q43.run (q59.run i))) q62 (Rep.reidx (Rep.reidx q11 q43) q59) :); have q64 := (Transfer.Prog.rep_read _ _ _ _ _
        (applyForm._proof_1 σ f) _ q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ (applyForm σ f) _ (fun i => DFunLike.coe (q2 (q4.run (q43.run (q59.run i)))) (q10 (q43.run (q59.run i)))) q61 q64 :);
        have q66 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q65 :); have q69 := (fun (q67 : ShelfModel.Sample) => q0 _ (q5 (q43.run (q59.run q67))) (q44 (q59.run q67)) (q60 q67) :); (Transfer.doneBase q59.stage _
        (Transfer.finish _ _ q66 q69) :) :); (Transfer.dischargeProof _ _ _ h _ q58 q71 :) :); (Transfer.dischargeProof _ _ _ hf _ q42 q72 :) :); (Transfer.dischargeFixed _ _ Read _ _ q9 q73 :) :); (Transfer.dischargeProof _ _ _ n _
        (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ σ _ q2 (@Transfer.Prog.models_empty q1) q3)) q74 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Form) q76 :)
      exact Transfer.doneClose _ _ q78); clear f eval_nonneg hf h σ n e; intro σ n f hf h)
  obtain ⟨b,hb⟩ := hf
  exact n.positive _ b hb (fun w _ => h w)

theorem Observer.eval_mono (hf : Bounded f) (hg : Bounded g)
    (h : ∀ w, f w ≤ g w) : ω.eval f ≤ ω.eval g :=
  sub_nonneg.mp ((ω.eval_sub ..) ▸ ω.eval_nonneg (hg.sub hf)
    (fun w => by rw [Arr.sub_apply,sub_nonneg]; exact h w))

theorem Observer.abs_eval_le {b : ℝˢ} (h : ∀ w, |f w| ≤ b) : |ω.eval f| ≤ b := by
  have hf : Bounded f := ⟨b,h⟩
  rw [abs_le]
  exact ⟨(ω.eval_const (-b)).symm.le.trans (ω.eval_mono (bounded_const _) hf
      (fun w => by rw [iconst_apply]; exact (abs_le.mp (h w)).1)),
    (ω.eval_mono hf (bounded_const b)
      (fun w => by rw [iconst_apply]; exact (abs_le.mp (h w)).2)).trans (ω.eval_const b).le⟩

/-- A world including the given tickets, within the size budget. -/
def Good (t w : Worlds) := rcard w ≤ width ∧ (Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × World) × World) (fun ρ => (delta% (delta% ρ.1).2) ⊆ (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × World) (fun ρ => World) Worlds
  (Transfer.Prog.push PUnit.{1} (fun ρ => World) Worlds Transfer.Prog.empty t) w))

variable {t : Worlds}

theorem Observer.eval_nonneg_on (ready : full) (ht : Fits t) (hf : Bounded f)
    (h : ∀ w, Good t w → 0 ≤ f w) : 0 ≤ ω.eval f := by
  obtain ⟨σ,n,e⟩ := ((ω.honors ready ht).and (ω.see f)).exists
  rw [e]
  unfold Honors at n
  (suffices q0 : ∀ (x12 : Form), ∀ (capture : ℝ), ∀ {x14 : World}, (Supports x12 fun w => Nat.cast (Finset.card w) ≤ capture ∧ x14 ⊆ w) → ∀ {x16 : World → ℝ}, (@Exists ℝ (fun (b : ℝ) => ∀ (w : World), @LE.le ℝ _
     (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ (x16 w)) b)) → (∀ (w : World), Nat.cast (Finset.card w) ≤ capture ∧ x14 ⊆ w → 0 ≤ x16 w) → 0 ≤ DFunLike.coe x12 x16 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q6 := fixed ℝ
      have q98 := fun (q1 : ShelfModel.Stage) => have q96 := (fun (q2 : ShelfModel.Sample → Form) (q3 : Rep q1 σ q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Form) (fixed Form) _ σ _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q94 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 width q4) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ width _ q4 q9 q5 :); have q92 := (fun (q7 : ShelfModel.Sample → World) (q8 : Rep q1 t q7) =>
        have q11 := (Transfer.Prog.models_push _ (fun ρ => World) Worlds _ t _ q7 q10 q8 :); have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => Supports ρ.1.1.2 fun w => Nat.cast (Finset.card w) ≤ ρ.1.2 ∧ ρ.2 ⊆ w) _ _ q11 :);
        have q91 := (fun (q13 : Reidx q1) (q14 : ∀ (i : ShelfModel.Sample), Supports (q2 (q13.run i)) fun w => Nat.cast (Finset.card w) ≤ q4 (q13.run i) ∧ q7 (q13.run i) ⊆ w) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q13.stage) (@Transfer.tr_std q13.stage Type World) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q6 _
        (fun i => ℝ) q15 (@Transfer.tr_std q13.stage Type ℝ) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q16 :); have q90 := (fun (q18 : ShelfModel.Sample → World → ℝ) (q19 : Rep q13.stage f q18) =>
        have q49 := (fun (q20 : Obj.El q6) (q21 : Reidx q13.stage) (q22 : ShelfModel.Sample → ℝ) (q23 : Rep q21.stage q20 q22) => have q47 := (fun (q24 : Obj.El Worlds) (q25 : Reidx q21.stage) (q26 : ShelfModel.Sample → World)
        (q27 : Rep q25.stage q24 q26) => have q28 := (@internal_abs ℝ Real.linearOrder Real.instAddGroup (ieval f q24) :); have q36 := (fun (q29 : ShelfModel.Stage) => have q34 := (fun (q30 : ShelfModel.Sample → ℝ) (q31 : Rep q29
        (ieval f q24) q30) => have q32 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (ieval f q24) _ q30 (@Transfer.Prog.models_empty q29) q31 :); have q33 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ q6 _ q32
        (@Transfer.tr_std q29 Type ℝ) :); (Transfer.doneBase q29 _ q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q29 Type ℝ) q34 :) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q25.stage) (@Transfer.tr_std q25.stage Type World) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q6 _
        (fun i => ℝ) q37 (@Transfer.tr_std q25.stage Type ℝ) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr Worlds q6) _ f _ (fun i => q18 (q21.run (q25.run i))) q38 (Rep.reidx (Rep.reidx q19 q21) q25) :);
        have q40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Worlds _ q24 _ q26 q39 q27 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Worlds q6 f q24) _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q6 _ (ieval f q24) _ (fun i => q18 (q21.run (q25.run i)) (q26 i)) (@Transfer.Prog.models_empty q25.stage) q41 :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q36) _ q42 :);
        have q44 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (|ieval f q24|) _ (fun i => |q18 (q21.run (q25.run i)) (q26 i)|) (@Transfer.Prog.models_empty q25.stage) (Transfer.rep_rewrite _ _ _ q28 _ _ q43) :);
        have q45 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q20 _ (fun i => q22 (q25.run i)) q44 (Rep.reidx q23 q25) :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q45 :) :); (@Transfer.tr_all q21.stage Worlds (fun i =>
        World) (fun w => |ieval f w| ≤ q20) (fun i w => |q18 (q21.run i) w| ≤ q22 i) (@Transfer.tr_std q21.stage Type World) q47 :) :); have q50 := (Transfer.tr_ex _ _ (fun b => ∀ (w : Obj.El Worlds), |ieval f w| ≤ b) (fun i b =>
        ∀ (w : World), |q18 i w| ≤ b) (@Transfer.tr_std q13.stage Type ℝ) q49 :); have q89 := (fun (q51 : Reidx q13.stage) (q52 : ∀ (i : ShelfModel.Sample), ∃ b, ∀ (w : World), |q18 (q51.run i) w| ≤ b) => have q74 := (fun
        (q53 : Obj.El Worlds) (q54 : Reidx q51.stage) (q55 : ShelfModel.Sample → World) (q56 : Rep q54.stage q53 q55) => have q57 := (Transfer.Prog.models_push _ (fun ρ => Finset Ticket) (fixed (Finset Ticket)) _ q53 _ q55
        (@Transfer.Prog.models_empty q54.stage) q56 :); have q58 := (Transfer.Prog.rep_read _ _ _ _ _ (@Fits._proof_1 Ticket q53) _ q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (rcard q53) _ (fun i => Nat.cast
        (Finset.card (q55 i))) (@Transfer.Prog.models_empty q54.stage) q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ width _ (fun i => q4 (q13.run (q51.run (q54.run i)))) q59 (Rep.reidx (Rep.reidx
        (Rep.reidx q5 q13) q51) q54) :); have q61 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => World) Worlds _ t _ (fun i => q7 (q13.run (q51.run (q54.run i))))
        (@Transfer.Prog.models_empty q54.stage) (Rep.reidx (Rep.reidx (Rep.reidx q8 q13) q51) q54) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => World) Worlds _ q53 _ q55 q62 q56 :); have q64 := (Transfer.Prog.tr_readProp _
        (fun ρ => ρ.1.2 ⊆ ρ.2) _ _ q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q54.stage) (@Transfer.tr_std q54.stage ℝ 0) :); have q66 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q54.stage) (@Transfer.tr_std q54.stage Type World) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q6 _ (fun i => ℝ) q66 (@Transfer.tr_std q54.stage Type ℝ) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr Worlds q6) _ f _ (fun i => q18 (q51.run (q54.run i))) q67 (Rep.reidx
        (Rep.reidx q19 q51) q54) :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Worlds _ q53 _ q55 q68 q56 :); have q70 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Worlds q6 f q53) _ q69 :);
        have q71 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (ieval f q53) _ (fun i => q18 (q51.run (q54.run i)) (q55 i)) q65 q70 :); have q72 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q71 :); (Transfer.tr_arrow
        (Good t q53) _ _ _ (Transfer.tr_and _ _ _ _ q61 q64) q72 :) :); have q75 := (Transfer.tr_all _ _ (fun w => Good t w → 0 ≤ ieval f w) (fun i w => Nat.cast (Finset.card w) ≤ q4 (q13.run (q51.run i)) ∧ q7 (q13.run
        (q51.run i)) ⊆ w → 0 ≤ q18 (q51.run i) w) (@Transfer.tr_std q51.stage Type World) q74 :); have q88 := (fun (q76 : Reidx q51.stage) (q77 : ∀ (i : ShelfModel.Sample) (w : World), Nat.cast (Finset.card w) ≤ q4 (q13.run (q51.run
        (q76.run i))) ∧ q7 (q13.run (q51.run (q76.run i))) ⊆ w → 0 ≤ q18 (q51.run (q76.run i)) w) => have q78 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q76.stage)
        (@Transfer.tr_std q76.stage ℝ 0) :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Form) (fixed Form) _ σ _ (fun i => q2 (q13.run (q51.run (q76.run i)))) (@Transfer.Prog.models_empty q76.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q13) q51) q76) :); have q80 := (Transfer.Prog.models_push _ (fun ρ => World → ℝ) Read _ f _ (fun i => q18 (q51.run (q76.run i))) q79 (Rep.reidx (Rep.reidx q19 q51) q76) :); have q81 := (Transfer.Prog.rep_read _ _ _ _ _
        (applyForm._proof_1 σ f) _ q80 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (applyForm σ f) _ (fun i => DFunLike.coe (q2 (q13.run (q51.run (q76.run i)))) (q18 (q51.run (q76.run i)))) q78 q81 :);
        have q83 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q82 :); have q86 := (fun (q84 : ShelfModel.Sample) => q0 _ _ (q14 (q51.run (q76.run q84))) (q52 (q76.run q84)) (q77 q84) :); (Transfer.doneBase q76.stage _
        (Transfer.finish _ _ q83 q86) :) :); (Transfer.dischargeProof _ _ _ h _ q75 q88 :) :); (Transfer.dischargeProof _ _ _ hf _ q50 q89 :) :); (Transfer.dischargeFixed _ _ Read _ _ q17 q90 :) :);
        (Transfer.dischargeProof _ _ _ n _ q12 q91 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type World) q92 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q94 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Form) q96 :)
      exact Transfer.doneClose _ _ q98); clear f t eval_nonneg_on ht hf h σ n e; intro σ capture t n f hf h)
  obtain ⟨b,hb⟩ := hf
  exact n.positive _ b hb h

theorem Observer.eval_mono_on (ready : full) (ht : Fits t) (hf : Bounded f) (hg : Bounded g)
    (h : ∀ w, Good t w → f w ≤ g w) : ω.eval f ≤ ω.eval g := by
  rw [← sub_nonneg,← ω.eval_sub]
  apply ω.eval_nonneg_on ready ht (hg.sub hf)
  intro w hw
  rw [Arr.sub_apply,sub_nonneg]; exact h w hw

end Oracle
end OAI.NumberTheory.RankCircuits.NSA
