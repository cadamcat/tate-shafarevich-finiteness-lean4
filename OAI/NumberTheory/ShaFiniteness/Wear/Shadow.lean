-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Wear.Clip
public import OAI.NumberTheory.ShaFiniteness.Gauge.LeakLaw

/-!
# Shadow masks at the station
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Init.Play
open Filter OAI.NumberTheory.RankCircuits NSA Growth HX OAI.NumberTheory.RankCircuits.Square

set_option synthInstance.maxSize 4096

variable (u : Play) (s : Stamp)

abbrev shade (M : u.d.R) := u.playX (lip s) (u.d.lift M)

private theorem shade_zero : u.shade s 0 = 0 := by
  simpa [shade] using u.playX_add (u.lip_live s) u.d.rat_zero u.d.rat_zero

private theorem shade_mul {M N : u.d.R} (h : M.Rat u.d.n) (k : N.Rat u.d.n) :
    u.shade s (M*N) = (u.shade s M).comp (u.shade s N) := by
  rw [shade,map_mul]; exact u.playX_mul (u.lip_live s) (u.d.rat_lift h) (u.d.rat_lift k)

variable {ι : Type}

private theorem shade_sum (f : ι → u.d.R) (h : ∀ i, (f i).Rat u.d.n) (t : Finset ι)
    {X Y} (k : ∀ i, (u.shade s (f i)).image X ≤ Y) :
    (u.shade s (∑ i ∈ t, f i)).image X ≤ Y := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, shade_zero, Hom.image_le]
    intro _ _ _; simp
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi,shade,map_add,u.playX_add (u.lip_live s) (u.d.rat_lift (h i))
      (u.d.rat_lift (Op.rat_sum fun j _ => h j)),Hom.image_le]
    intro _ x hx
    rw [Hom.mem_preimage,Hom.add_apply]
    exact Y.add_mem (Hom.mem_preimage.mp (Hom.image_le.mp (k i) hx))
      (Hom.mem_preimage.mp (Hom.image_le.mp ih hx))

private theorem shade_image_zero {X Y} : (u.shade s 0).image X ≤ Y := by
  rw [shade_zero,Hom.image_le]
  intro _ _ _; simp

variable {s} (A : Layer u.d s ι) (a : ℕˢ) (p : IPred u.d.S)

private theorem vanish (i : ι) (h : ¬ ∃ x : u.d.S, (Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → Prop)) × (delta% (delta% ρ.1).2)) (fun ρ => (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push
  ((ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → Prop)) (fun ρ => (delta% (delta% ρ.1).2)) u.d.S (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => (delta% ρ.2) → Prop) (IPred u.d.S) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
  (GermKit.U.standard Type) Transfer.Prog.empty (delta% u.d.5)) p) x)) ∧ A.block x = std i) :
    Op.mask p * Op.block A.block i = (0 : u.d.R) := by
  rw [Op.block, Op.mask_mul, ← Op.mask_false]
  congr 1
  (suffices q0 : ∀ (capture : Type) (p : capture → Prop) (capture_1 : capture → ι), (¬∃ x, p x ∧ capture_1 x = i) → (fun i_1 => p i_1 ∧ (fun x => capture_1 x = i) i_1) = fun x => False from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := u.d.S
      let q11 := IPred q4
      let q18 := Arr q4 (fixed ι)
      have q52 := @Op.block._proof_1 q4 ι A.block i
      let q53 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (fun ρ => ρ.1.2 → Prop) (fun ρ x => ρ.2 x = i) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ι) q18 (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty q4) A.block) q11 q52
      have q64 := fun (q37 : ShelfModel.Stage) => have q62 := (fun (q38 : ShelfModel.Sample → Type) (q39 : Rep q37 q4 q38) => have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ q38
        (@Transfer.Prog.models_empty q37) q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q40 (@Transfer.tr_std q37 Type Prop) :);
        have q42 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q41 :); have q61 := (fun (q43 : Reidx q37) (q44 : (i : ShelfModel.Sample) → q38 (q43.run i) → Prop) (q45 : Rep q43.stage p q44) =>
        have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q38 (q43.run i)) (@Transfer.Prog.models_empty q43.stage) (Rep.reidx q39 q43) :); have q47 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q46 (@Transfer.tr_std q43.stage Type Prop) :); have q48 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q47 :); have q60 := (fun (q49 : Reidx q43.stage)
        (q50 : (i : ShelfModel.Sample) → q38 (q43.run (q49.run i)) → Prop) (q51 : Rep q49.stage q53 q50) => have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q38 (q43.run (q49.run i)))
        (@Transfer.Prog.models_empty q49.stage) (Rep.reidx (Rep.reidx q39 q43) q49) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) q11 _ p _ (fun i => q44 (q49.run i)) q54 (Rep.reidx q45 q49) :);
        have q56 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) q11 _ q53 _ q50 q55 q51 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q54
        (@Transfer.tr_std q49.stage Type Prop) :); have q58 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q57 :); have q59 := (@Transfer.Prog.fits q49.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × (ρ.1.2 → Prop))
        (fun ρ => ρ.1.1.2 → Prop) (fun ρ i => ρ.1.2 i ∧ ρ.2 i) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => ρ.1.2 → Prop) q11 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) q11
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q4) p) q53) q11 (fun i => ⟨⟨⟨PUnit.unit, q38 (q43.run (q49.run i))⟩, q44 (q49.run i)⟩, q50 i⟩) q56 q58 :);
        (Transfer.doneBase q49.stage _ q59 :) :); (Transfer.discharge _ _ q11 _ _ q48 q60 :) :); (Transfer.discharge _ _ q11 _ _ q42 q61 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q37 (Type 1) Type) q62 :)
      have q79 := fun (q70 : ShelfModel.Stage) => have q77 := (fun (q71 : ShelfModel.Sample → Type) (q72 : Rep q70 q4 q71) => have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ q71
        (@Transfer.Prog.models_empty q70) q72 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q73 (@Transfer.tr_std q70 Type Prop) :);
        have q75 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q74 :); have q76 := (@Transfer.Prog.fits q70 ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (fun ρ x => False) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty q4) q11 (fun i => ⟨PUnit.unit, q71 i⟩) q73 q75 :); (Transfer.doneBase q70 _ q76 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q70 (Type 1) Type) q77 :)
      have q90 := fun (q1 : ShelfModel.Stage) => have q88 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q4 q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q5 (@Transfer.tr_std q1 Type Prop) :);
        have q7 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q6 :); have q87 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → q2 (q8.run i) → Prop) (q10 : Rep q8.stage p q9) => have q12 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ι) _
        (fun i => ι) q12 (@Transfer.tr_std q8.stage Type ι) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q86 := (fun (q15 : Reidx q8.stage) (q16 : (i : ShelfModel.Sample) → q2 (q8.run
        (q15.run i)) → ι) (q17 : Rep q15.stage A.block q16) => have q33 := (fun (q19 : NSA.Obj.El q4) (q20 : Reidx q15.stage) (q21 : (i : ShelfModel.Sample) → q2 (q8.run (q15.run (q20.run i)))) (q22 : Rep q20.stage q19 q21) =>
        have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ u.d.S _ (fun i => q2 (q8.run (q15.run (q20.run i)))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q15) q20) :);
        have q24 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) q11 _ p _ (fun i => q9 (q15.run (q20.run i))) q23 (Rep.reidx (Rep.reidx q10 q15) q20) :); have q25 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2) q4 _ q19 _ q21 q24 q22 :); have q26 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ρ.2) _ _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q8.run (q15.run
        (q20.run i)))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q15) q20) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ι) _ (fun i => ι) q27
        (@Transfer.tr_std q20.stage Type ι) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q18 _ A.block _ (fun i => q16 (q20.run i)) q28 (Rep.reidx q17 q20) :); have q30 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) q4 _ q19 _ q21 q29 q22 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q4 (fixed ι) A.block q19) _ q30 :); have q32 := (Transfer.tr_eq _ _ (ieval A.block q19) _ _ _ q31
        (@Transfer.tr_std q20.stage ι i) :); (Transfer.tr_and _ _ _ _ q26 q32 :) :); have q34 := (Transfer.tr_ex _ _ (fun x => Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × ρ.1.2) (fun ρ => ρ.1.2 ρ.2)
        (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => ρ.1.2) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) q11 (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty q4) p) x) ∧ ieval A.block x = std i) (fun i_1 x => q9 (q15.run i_1) x ∧ q16 i_1 x = i) (Rep.reidx (Rep.reidx q3 q8) q15) q33 :); have q84 := (fun (q35 : Reidx q15.stage)
        (q36 : ∀ (i_1 : ShelfModel.Sample), ¬∃ x, q9 (q15.run (q35.run i_1)) x ∧ q16 (q35.run i_1) x = i) => have q65 := (Transfer.Prog.rep_read _ _ _ _ _ q52 _ (@Transfer.Prog.models_push _ _ _ q18 _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q8) q15) q35)) (@Rep.reidx _ q18 _ A.block q16 q17 q35)) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q8.run (q15.run (q35.run i)))) (@Transfer.Prog.models_empty q35.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q15) q35) :); have q67 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.2 → Prop) q11 _ p _ (fun i => q9 (q15.run (q35.run i))) q66 (Rep.reidx (Rep.reidx q10 q15) q35) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) q11 _ q53 _ (fun i_1 x => q16 (q35.run i_1) x = i) q67 q65 :);
        have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q64) _ q68 :); have q80 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q79) _ q66 :); have q82 := (fun (q81 : ShelfModel.Sample) => q0 _ _ _
        (q36 q81) :); have q83 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q69 q80) q82 :); (Transfer.doneBase q35.stage _ q83 :) :); (Transfer.dischargeProof _ _ _ h _ (Transfer.tr_not _ _ q34) q84 :) :);
        (Transfer.discharge _ _ q18 _ _ q14 q86 :) :); (Transfer.discharge _ _ q11 _ _ q7 q87 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q88 :)
      exact Transfer.doneClose _ _ q90); clear p vanish h; intro capture p capture h)
  funext x
  exact propext (iff_false_intro (fun t => h ⟨_,t⟩))

variable [Fintype ι]

def shadow :=
  Finset.univ.sup fun i => (u.shade s (Op.block A.block i)).image
    (u.clip s (depth u.d (std (A.t i))))

theorem shade_dark (h : ∀ x : u.d.S, (Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → Prop)) × (delta% (delta% ρ.1).2)) (fun ρ => (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push
  ((ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → Prop)) (fun ρ => (delta% (delta% ρ.1).2)) u.d.S (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => (delta% ρ.2) → Prop) (IPred u.d.S) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
  (GermKit.U.standard Type) Transfer.Prog.empty (delta% u.d.5)) p) x)) → a ≤ A.level x) :
    (u.shade s (Op.mask p)).image (u.shadow A) ≤ u.clip s a := by
  rw [Hom.image_le, shadow]
  refine Finset.sup_le fun i _ => ?_
  rw [← Hom.image_le, ←Hom.image_comp, ←u.shade_mul s (Op.rat_mask _) (Op.rat_block ..)]
  by_cases e : ∃ x : u.d.S, (Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → Prop)) × (delta% (delta% ρ.1).2)) (fun ρ => (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push
    ((ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → Prop)) (fun ρ => (delta% (delta% ρ.1).2)) u.d.S (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => (delta% ρ.2) → Prop) (IPred u.d.S) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty (delta% u.d.5)) p) x)) ∧ A.block x = std i
  · obtain ⟨x,q,k⟩ := e
    apply (u.clip_maps _ (u.d.rat_lift ((Op.rat_mask _).mul (Op.rat_block ..)))).trans
    exact u.clip_anti s ((h x q).trans_eq (A.hit i x k))
  rw [vanish u A p i e]
  exact u.shade_image_zero _

theorem shade_light (h : ∀ x : u.d.S, (Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → Prop)) × (delta% (delta% ρ.1).2)) (fun ρ => (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push
  ((ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → Prop)) (fun ρ => (delta% (delta% ρ.1).2)) u.d.S (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => (delta% ρ.2) → Prop) (IPred u.d.S) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
  (GermKit.U.standard Type) Transfer.Prog.empty (delta% u.d.5)) p) x)) → A.level x ≤ a) :
    (u.shade s (Op.mask p)).image (u.clip s a) ≤ u.shadow A := by
  rw [←mul_one (Op.mask p),← Op.sum_block A.block]
  erw [Finset.mul_sum]
  refine u.shade_sum _ _ (fun i => (Op.rat_mask _).mul (Op.rat_block ..)) _ (fun i => ?_)
  by_cases e : ∃ x : u.d.S, (Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → Prop)) × (delta% (delta% ρ.1).2)) (fun ρ => (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push
    ((ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → Prop)) (fun ρ => (delta% (delta% ρ.1).2)) u.d.S (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => (delta% ρ.2) → Prop) (IPred u.d.S) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty (delta% u.d.5)) p) x)) ∧ A.block x = std i
  · obtain ⟨x,q,k⟩ := e
    have comm : Commute (Op.mask p) (Op.block A.block i : u.d.R) := Op.mask_commute ..
    rw [comm.eq, u.shade_mul s (Op.rat_block ..) (Op.rat_mask _), Hom.image_comp]
    unfold shadow
    refine Finset.le_sup_of_le (Finset.mem_univ i) (Hom.image_mono _ ?_)
    apply (u.clip_maps _ (u.d.rat_lift (Op.rat_mask _))).trans
    exact u.clip_anti s ((A.hit i x k).symm.trans_le (h x q))
  rw [vanish u A p i e]
  exact u.shade_image_zero _

end OAI.NumberTheory.ShaFiniteness.Init.Play
