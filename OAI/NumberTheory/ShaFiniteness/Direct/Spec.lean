-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.ShaFiniteness.FS.Spec
public import OAI.NumberTheory.ShaFiniteness.Direct.Ortho
public import OAI.NumberTheory.ShaFiniteness.Direct.Mix
public import OAI.NumberTheory.ShaFiniteness.Op.Block

/-!
# Blocks from spectator action
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.SpecAction

open OAI.NumberTheory.RankCircuits NSA Op Stage Obj OAI.NumberTheory.HeckeWeil.AR

variable {S : NSA.Obj.{0}} [HIdx S] {K G : Type} [Field K] [Group G]
  [NumberField K] {C : Stage} {V : C.Obj}
  {n : ℕˢ} {act : Op S K G → (V ⟶ₒ V)} (h : SpecAction n act)
  {ι : Type} (b : S ⟶ᵢ fixed ι)

include h

lemma ortho : Ortho (fun i => act (block b i)) where
  sq i := by rw [← h.mul (rat_block ..) (rat_block ..), block_idem]
  mul hij := by
    classical
    rw [← h.mul (rat_block ..) (rat_block ..), block_mul, if_neg hij, h.zero]

variable [Fits S n] [Fintype ι]

lemma sum_block : ∑ i, act (block b i) = 1 := by
  rw [← h.sum (fun _ _ => rat_block ..), Op.sum_block, h.one]

variable [C.Full]

def blocks : Blocks V.Cut ι :=
  (h.ortho b).blocks (h.sum_block b)

lemma blocks_block (i : ι) :
    (h.blocks b).block i = (act (block b i)).range := rfl

lemma blocks_split (U) :
    (h.blocks b).Split U ↔ ∀ i, (act (block b i)).Stable U :=
  (h.ortho b).blocks_split _ U


lemma blocks_mask (s : Set ι) :
    (h.blocks b).mask s = (act (Op.blocks b s)).range := by
  classical
  rw [← s.coe_toFinset, blocks, Ortho.blocks_mask,
    ← h.sum (fun _ _ => rat_block ..), finset_sum_block]

variable {ι' : Type} [Fintype ι']

lemma blocks_coarsen (f : ι → ι') :
    (h.blocks b).coarsen f = h.blocks ((Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → ι)) (fun ρ => (delta% (delta% ρ.1).2) → ι') (fun ρ x => f ((delta% ρ.2) x)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
      (delta% ρ.2) → ι) (Arr S (fixed ι)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) b) (Arr S (fixed ι')) (by
                                           (set_option backward.isDefEq.respectTransparency false in
                                            have q19 := fun (q1 : ShelfModel.Stage) => have q17 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                              (GermKit.U.standard Type) _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ι) _ (fun i => ι) q4
                                              (@Transfer.tr_std q1 Type ι) :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q15 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → ι)
                                              (q9 : Rep q7.stage b q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage)
                                              (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ι') _ (fun i => ι') q10 (@Transfer.tr_std q7.stage Type ι') :);
                                              have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ι) (Arr S (fixed ι)) _ b _ q8 q10 q9 :);
                                              have q14 := (@Transfer.Prog.fits q7.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (fun ρ => ρ.1.2 → ι') (fun ρ x => f (ρ.2 x)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ι)
                                              (Arr S (fixed ι)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) b) (Arr S (fixed ι')) (fun i => ⟨⟨PUnit.unit, q2 (q7.run i)⟩, q8 i⟩) q13 q12 :);
                                              (Transfer.doneBase q7.stage _ q14 :) :); (Transfer.discharge _ _ (Arr S (fixed ι)) _ _ q6 q15 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q17 :)
                                            exact Transfer.doneClose _ _ q19))) : S ⟶ᵢ fixed ι') := by
  apply Blocks.ext
  funext i
  change (h.blocks b).mask {j | f j = i} = _
  rw [blocks_mask, blocks_block]
  congr 2
  (suffices q0 : ∀ {x22 : Type}, ∀ (capture : DecidableEq x22), ∀ (x24 : x22 → ι), @Eq (Matrix x22 x22 (MonoidAlgebra K G)) (@Matrix.diagonal x22 (MonoidAlgebra K G) _ _ (fun (x25 : x22) => @ite (MonoidAlgebra K G) ((fun x =>
     x24 x ∈ {j | f j = i}) x25) (Classical.propDecidable ((fun x => x24 x ∈ {j | f j = i}) x25)) 1 0)) (@Matrix.diagonal x22 (MonoidAlgebra K G) _ _ (fun (x25 : x22) => @ite (MonoidAlgebra K G) ((fun x => (fun x => f (x24 x)) x = i) x25)
     (Classical.propDecidable ((fun x => (fun x => f (x24 x)) x = i) x25)) 1 0)) from (by
      rename_i qi1 qi2 qi3 _ _ _ _ _
      set_option backward.isDefEq.respectTransparency false in
      let q13 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ι) (Arr S (fixed ι)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) b
      have q14 := @blocks._proof_1 S ι b ({j | f j = i})
      let q15 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (fun ρ => ρ.1.2 → Prop) (fun ρ x => ρ.2 x ∈ {j | f j = i}) q13 (IPred S) q14
      have q39 := fun (q21 : ShelfModel.Stage) => have q37 := (fun (q22 : ShelfModel.Sample → Type) (q23 : Rep q21 S q22) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q22
        (@Transfer.Prog.models_empty q21) q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ι) _ (fun i => ι) q24 (@Transfer.tr_std q21 Type ι) :); have q26 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 → ρ.2) _ _ q25 :); have q35 := (fun (q27 : Reidx q21) (q28 : (i : ShelfModel.Sample) → q22 (q27.run i) → ι) (q29 : Rep q27.stage b q28) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ S _ (fun i => q22 (q27.run i)) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx q23 q27) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ι') _ (fun i =>
        ι') q30 (@Transfer.tr_std q27.stage Type ι') :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ι) (Arr S (fixed ι)) _ b _ q28 q30 q29 :);
        have q34 := (@Transfer.Prog.fits q27.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (fun ρ => ρ.1.2 → ι') (fun ρ x => f (ρ.2 x)) q13 (Arr S (fixed ι')) (fun i => ⟨⟨PUnit.unit, q22 (q27.run i)⟩, q28 i⟩) q33 q32 :);
        (Transfer.doneBase q27.stage _ q34 :) :); (Transfer.discharge _ _ (Arr S (fixed ι)) _ _ q26 q35 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q21 (Type 1) Type) q37 :)
      have q40 := Transfer.doneClose _ _ q39
      let q41 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (fun ρ => ρ.1.2 → ι') (fun ρ x => f (ρ.2 x)) q13 (Arr S (fixed ι')) q40
      have q42 := @block._proof_1 S ι' q41 i
      let q43 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι')) (fun ρ => ρ.1.2 → Prop) (fun ρ x => ρ.2 x = i) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ι') (Arr S (fixed ι'))
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) q41) (IPred S) q42
      have q58 := fun (q1 : ShelfModel.Stage) => have q56 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q54 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → DecidableEq (q2 (q4.run i))) (q6 : Rep q4.stage
        (I := DecEqObj S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q4.run i))) idxDec q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run i))
        (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ι) _ (fun i => ι) q7 (@Transfer.tr_std q4.stage Type ι) :);
        have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :); have q52 := (fun (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → q2 (q4.run (q10.run i)) → ι) (q12 : Rep q10.stage b q11) =>
        have q16 := (Transfer.Prog.rep_read _ _ _ _ _ q14 _ (@Transfer.Prog.models_push _ _ _ _ _ b _ q11 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ S _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ S _
        (Rep.reidx q3 q4) q10)) q12) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx
        (Rep.reidx q3 q4) q10) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) (DecEqObj S) _ idxDec _ (fun i => q5 (q10.run i)) q17 (Rep.reidx q6 q10) :); have q19 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 → Prop) (IPred S) _ q15 _ (fun i_1 x => q11 i_1 x ∈ {j | f j = i}) q18 q16 :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@mask._proof_1 S K G qi2 qi3 qi1 q15) _ q19 :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _ q42 _
        (@Transfer.Prog.models_push _ _ _ _ _ q41 _ _ q17 (@Transfer.Prog.rep_read _ _ _ _ q13 _ q40 _ (@Transfer.Prog.models_push _ _ _ _ _ b _ q11 q17 q12))) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop)
        (IPred S) _ q43 _ (fun i_1 x => f (q11 i_1 x) = i) q18 q44 :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (@mask._proof_1 S K G qi2 qi3 qi1 q43) _ q45 :); have q47 := (Transfer.tr_eq _ _ (Op.blocks b {j | f j = i})
        (block q41 i) _ _ q20 q46 :); have q50 := (fun (q48 : ShelfModel.Sample) => @q0 (q2 (q4.run (q10.run q48))) (q5 (q10.run q48)) (q11 q48) :); (Transfer.doneBase q10.stage _ (Transfer.finish _ _ q47 q50) :) :); (Transfer.discharge _ _
        (Arr S (fixed ι)) _ _ q9 q52 :) :); (Transfer.discharge _ _ (DecEqObj S) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ S _ q2 (@Transfer.Prog.models_empty q1) q3)) q54 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q56 :)
      exact Transfer.doneClose _ _ q58); rename_i qi1 _ _ _ qc3 _ _ _; clear S qi1 act h b qc3 blocks_coarsen; intro S capture b); rfl

variable [FlagTheory.{1}]

lemma cut_blocks_flag (s : ι → ℝ) (t : ℝ) :
    cut ((h.blocks b).flag s) t = (act (Op.blocks b {i | t ≤ s i})).range := by
  rw [Blocks.cut_flag, blocks_mask]

end OAI.NumberTheory.ShaFiniteness.SpecAction
